/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityCertificate
public import Proof.RigidityWords
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityGramData2

/-!
# Sound collection of cyclic trace coefficients

A trace polynomial is a list of exact coefficients and projection words. Normalize each word,
sort, and combine adjacent equal words. Every step preserves its interpreted trace, apart from
the common factor three clearing the singleton trace constraints. A zero collected polynomial
therefore proves the original trace identity. Neither sorting nor grouping needs to be trusted.
-/

@[expose] public section

namespace Proof.RigidityTrace

open RigidityCertificate RigidityWords

abbrev Term := Coeff × Word
abbrev Polynomial := List Term

noncomputable def value {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : ℂ := (p.map fun t => embed t.1 * τ (eval X t.2)).sum

theorem value_nil {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ) :
    value X τ [] = 0 := rfl

theorem value_cons {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (t : Term) (p : Polynomial) :
    value X τ (t :: p) = embed t.1 * τ (eval X t.2) + value X τ p := rfl

theorem value_append {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p q : Polynomial) : value X τ (p ++ q) = value X τ p + value X τ q := by
  simp [value]

theorem value_perm {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    {p q : Polynomial} (h : p.Perm q) : value X τ p = value X τ q :=
  (h.map _).sum_eq

theorem value_flatMap {A I : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (rows : I → Polynomial) (indices : List I) :
    value X τ (indices.flatMap rows) = (indices.map fun i => value X τ (rows i)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons, value_append, List.map_cons, List.sum_cons, ih]

def reduceOne (t : Term) : Polynomial :=
  match traceTerm t.2 with
  | none => []
  | some (v, n) => [((n : Coeff) * t.1, v)]

def normalizeTerms (p : Polynomial) : Polynomial := p.flatMap reduceOne

theorem reduceOne_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (t : Term) : value X τ (reduceOne t) = 3 * (embed t.1 * τ (eval X t.2)) := by
  have h := traceTerm_sound X hX τ hτ hzero hone hletter t.2
  cases ht : traceTerm t.2 with
  | none =>
    simp only [ht, evalTraceTerm] at h
    simp only [reduceOne, ht, value_nil]
    calc
      0 = embed t.1 * (3 * τ (eval X t.2)) := by rw [← h, mul_zero]
      _ = 3 * (embed t.1 * τ (eval X t.2)) := by ring
  | some v =>
    rcases v with ⟨v, n⟩
    simp only [ht, evalTraceTerm] at h
    simp only [reduceOne, ht, value_cons, value_nil, add_zero, map_mul, map_natCast]
    calc
      (n : ℂ) * embed t.1 * τ (eval X v) = embed t.1 * ((n : ℂ) * τ (eval X v)) := by ring
      _ = embed t.1 * (3 * τ (eval X t.2)) := by rw [h]
      _ = 3 * (embed t.1 * τ (eval X t.2)) := by ring

theorem normalizeTerms_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) : value X τ (normalizeTerms p) = 3 * value X τ p := by
  induction p with
  | nil => simp [normalizeTerms, value_nil]
  | cons t p ih =>
    simp only [normalizeTerms, List.flatMap_cons, value_append] at ih ⊢
    rw [reduceOne_sound X hX τ hτ hzero hone hletter, ih, value_cons, mul_add]

def mergeFront (t : Term) : Polynomial → Polynomial
  | [] => [t]
  | u :: p => if t.2 = u.2 then (t.1 + u.1, t.2) :: p else t :: u :: p

def collect (p : Polynomial) : Polynomial := p.foldr mergeFront []

theorem mergeFront_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (t : Term) (p : Polynomial) :
    value X τ (mergeFront t p) = embed t.1 * τ (eval X t.2) + value X τ p := by
  cases p with
  | nil => rfl
  | cons u p =>
    by_cases h : t.2 = u.2
    · simp only [mergeFront, h, ↓reduceIte, value_cons, map_add]
      ring
    · simp [mergeFront, h, value_cons]

theorem collect_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : value X τ (collect p) = value X τ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [collect, List.foldr_cons]
    rw [mergeFront_sound, ← collect, ih, value_cons]

/-- A computational split. The library's merge-sort body is not exposed across modules. -/
def splitTerms : Polynomial → Polynomial × Polynomial
  | [] => ([], [])
  | t :: p => let (a, b) := splitTerms p; (t :: b, a)

theorem splitTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) :
    value X τ (splitTerms p).1 + value X τ (splitTerms p).2 = value X τ p := by
  induction p with
  | nil => simp [splitTerms, value_nil]
  | cons t p ih => simp only [splitTerms, value_cons]; rw [← ih]; ring

/-- Fuel makes this executable definition structural. Every fuel value preserves the sum. -/
def mergeTerms : ℕ → Polynomial → Polynomial → Polynomial
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, t :: p, u :: q =>
      if code t.2 ≤ code u.2 then t :: mergeTerms n p (u :: q)
      else u :: mergeTerms n (t :: p) q

theorem mergeTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (n : ℕ) (p q : Polynomial) :
    value X τ (mergeTerms n p q) = value X τ p + value X τ q := by
  induction n generalizing p q with
  | zero => exact value_append X τ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms, value_nil]
    | cons t p =>
      cases q with
      | nil => simp [mergeTerms, value_nil]
      | cons u q =>
        simp only [mergeTerms]
        split_ifs
        · simp only [value_cons, ih]; ring
        · simp only [value_cons, ih]; ring

def sortTerms : ℕ → Polynomial → Polynomial
  | 0, p => p
  | _ + 1, [] => []
  | _ + 1, [t] => [t]
  | n + 1, t :: u :: p =>
      let (a, b) := splitTerms (t :: u :: p)
      let a' := sortTerms n a
      let b' := sortTerms n b
      mergeTerms (a'.length + b'.length) a' b'

theorem sortTerms_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (n : ℕ) (p : Polynomial) : value X τ (sortTerms n p) = value X τ p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons t p =>
      cases p with
      | nil => rfl
      | cons u p =>
        simp only [sortTerms]
        rw [mergeTerms_sound, ih, ih]
        exact splitTerms_sound X τ _

def gather (p : Polynomial) : Polynomial := collect (sortTerms p.length p)

theorem gather_sound {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) : value X τ (gather p) = value X τ p := by
  unfold gather
  rw [collect_sound, sortTerms_sound]

def reduce (p : Polynomial) : Polynomial := gather (normalizeTerms p)

theorem reduce_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) : value X τ (reduce p) = 3 * value X τ p := by
  rw [reduce, gather_sound]
  exact normalizeTerms_sound X hX τ hτ hzero hone hletter p

def allZero (p : Polynomial) : Bool := p.all fun t => decide (t.1 = 0)

theorem value_of_allZero {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ)
    (p : Polynomial) (h : allZero p = true) : value X τ p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [allZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [value_cons, h.1, map_zero, zero_mul, zero_add]
    exact ih h.2

/-- A kernel check of the collected integer coefficients proves a trace identity. -/
theorem identity_of_reduced_zero {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (p : Polynomial) (h : allZero (reduce p) = true) : value X τ p = 0 := by
  have hh := reduce_sound X hX τ hτ hzero hone hletter p
  rw [value_of_allZero X τ _ h] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by norm_num)

end Proof.RigidityTrace
