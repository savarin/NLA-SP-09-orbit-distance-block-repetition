/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityCertificate

/-!
# Sound word reductions for the rigidity trace certificate

Letters `0, 1` denote the first pair of orthogonal projections; `2, 3` denote the second.
Linear reduction uses only the projection multiplication rules. Cyclic selection additionally
uses the trace identity `τ(XY) = τ(YX)`. No matrix-size or rank assumption enters these lemmas.
-/

@[expose] public section

namespace Proof.RigidityWords

abbrev Letter := Fin 4
abbrev Word := List Letter

def sameFamily (x y : Letter) : Prop := x.val / 2 = y.val / 2

instance (x y : Letter) : Decidable (sameFamily x y) := inferInstanceAs (Decidable (_ = _))

def eval {A : Type*} [Monoid A] (X : Letter → A) : Word → A
  | [] => 1
  | x :: w => X x * eval X w

def evalOpt {A : Type*} [MonoidWithZero A] (X : Letter → A) : Option Word → A
  | none => 0
  | some w => eval X w

theorem eval_append {A : Type*} [Monoid A] (X : Letter → A) (u v : Word) :
    eval X (u ++ v) = eval X u * eval X v := by
  induction u with
  | nil => simp [eval]
  | cons x u ih => simp only [List.cons_append, eval, ih, mul_assoc]

/-- Add a letter to a previously reduced suffix. `none` represents the zero word. -/
def push (x : Letter) : Option Word → Option Word
  | none => none
  | some [] => some [x]
  | some (y :: w) =>
      if sameFamily x y then (if x = y then some (y :: w) else none)
      else some (x :: y :: w)

def normalize : Word → Option Word
  | [] => some []
  | x :: w => push x (normalize w)

theorem push_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (x : Letter) (w : Option Word) :
    evalOpt X (push x w) = X x * evalOpt X w := by
  cases w with
  | none => simp [push, evalOpt]
  | some w =>
    cases w with
    | nil => simp [push, evalOpt, eval]
    | cons y w =>
      by_cases hf : sameFamily x y
      · by_cases he : x = y
        · subst y
          simp only [push, hf, ↓reduceIte, evalOpt, eval]
          rw [← mul_assoc, hX x x hf, ite_eq_left rfl]
        · simp only [push, hf, he, ↓reduceIte, evalOpt, eval]
          rw [← mul_assoc, hX x y hf, ite_eq_right he, zero_mul]
      · simp [push, hf, evalOpt, eval]

/-- Linear reduction preserves the represented element, including zero words. -/
theorem normalize_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0) (w : Word) :
    evalOpt X (normalize w) = eval X w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [normalize, push_sound X hX, ih, eval]

/-- Rotate by a cut, with cuts beyond the length also giving the original word. -/
def rotate (w : Word) (k : ℕ) : Word := w.drop k ++ w.take k

theorem trace_rotate {A B : Type*} [Monoid A] (X : Letter → A) (τ : A → B)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word) (k : ℕ) :
    τ (eval X (rotate w k)) = τ (eval X w) := by
  unfold rotate
  rw [eval_append, hτ, ← eval_append, List.take_append_drop]

/-- A shortlex code used only to choose among trace-equivalent words. -/
def code (w : Word) : ℕ := w.foldl (fun a x => 4 * a + x.val) 1

def better : Option Word → Option Word → Option Word
  | none, _ => none
  | _, none => none
  | some u, some v => if code u ≤ code v then some u else some v

theorem better_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A) (τ : A → B)
    (u v : Option Word) (c : B)
    (hu : τ (evalOpt X u) = c) (hv : τ (evalOpt X v) = c) :
    τ (evalOpt X (better u v)) = c := by
  cases u with
  | none => exact hu
  | some u =>
    cases v with
    | none => exact hv
    | some v => simp only [better]; split_ifs <;> assumption

/-- Choose a linearly reduced rotation, with any zero rotation taking priority. -/
def canonical (w : Word) : Option Word :=
  (List.range (w.length + 1)).foldl
    (fun best k => better best (normalize (rotate w k))) (some w)

private theorem select_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → B) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word)
    (cuts : List ℕ) (acc : Option Word) (ha : τ (evalOpt X acc) = τ (eval X w)) :
    τ (evalOpt X (cuts.foldl
      (fun best k => better best (normalize (rotate w k))) acc)) = τ (eval X w) := by
  induction cuts generalizing acc with
  | nil => exact ha
  | cons k cuts ih =>
    apply ih
    apply better_sound X τ _ _ _ ha
    rw [normalize_sound X hX, trace_rotate X τ hτ]

/-- The canonical reduction is sound for every trace on every projection representation. -/
theorem canonical_sound {A B : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → B) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (w : Word) :
    τ (evalOpt X (canonical w)) = τ (eval X w) :=
  select_sound X hX τ hτ w _ (some w) rfl

/-- Single-letter traces are folded into the constant group. Multiplication by three
clears their common denominator without introducing rational coefficient arithmetic. -/
def traceTerm (w : Word) : Option (Word × ℕ) :=
  match canonical w with
  | none => none
  | some [_] => some ([], 1)
  | some v => some (v, 3)

def evalTraceTerm {A : Type*} [Monoid A] (X : Letter → A) (τ : A → ℂ) :
    Option (Word × ℕ) → ℂ
  | none => 0
  | some (v, n) => (n : ℂ) * τ (eval X v)

theorem traceTerm_sound {A : Type*} [MonoidWithZero A] (X : Letter → A)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (τ : A → ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hzero : τ 0 = 0) (hone : τ 1 = 1) (hletter : ∀ x, τ (X x) = 1 / 3)
    (w : Word) : evalTraceTerm X τ (traceTerm w) = 3 * τ (eval X w) := by
  have hc := canonical_sound X hX τ hτ w
  cases hw : canonical w with
  | none =>
    rw [hw] at hc
    simp only [traceTerm, hw, evalTraceTerm]
    rw [← hc]
    simp [evalOpt, hzero]
  | some v =>
    rw [hw] at hc
    cases v with
    | nil =>
      simp only [traceTerm, hw, evalTraceTerm, Nat.cast_ofNat]
      exact congrArg (3 * ·) hc
    | cons a v =>
      cases v with
      | nil =>
        simp only [evalOpt, eval, mul_one, hletter] at hc
        simp [traceTerm, hw, evalTraceTerm, eval, hone, ← hc]
      | cons b v =>
        simp only [traceTerm, hw, evalTraceTerm, Nat.cast_ofNat]
        exact congrArg (3 * ·) hc

end Proof.RigidityWords
