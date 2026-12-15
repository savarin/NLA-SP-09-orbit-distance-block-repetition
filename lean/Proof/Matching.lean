/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityBuildImports

/-!
# Matching (paper, Lemma 2.1)

Three commuting Hermitian matrices with spectra `𝒳₁, 𝒳₂, 𝒳₃` cannot sum to zero; with each list
repeated twice, they can. Simultaneous diagonalization turns the first claim into a matching
problem: the sums `x_i + y_j` that lie in `-𝒳₃` form one 12-cycle, whose two perfect matchings
each use only three distinct sums, twice each, while `𝒳₃` has six distinct entries.

A matrix with spectrum `𝒳_j` is written as `U diag(𝒳_j) Uᴴ` with `U` unitary.
-/

@[expose] public section

namespace Proof

open Matrix

/-! ### The finite matching problem -/

theorem row0_cases : ∀ j k : Fin 6, lists 0 0 + lists 1 j + lists 2 k = 0 →
    (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by decide

theorem row1_cases : ∀ j k : Fin 6, lists 0 1 + lists 1 j + lists 2 k = 0 →
    (j = 1 ∧ k = 1) ∨ (j = 2 ∧ k = 0) := by decide

theorem row2_cases : ∀ j k : Fin 6, lists 0 2 + lists 1 j + lists 2 k = 0 →
    (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 4) := by decide

theorem row3_cases : ∀ j k : Fin 6, lists 0 3 + lists 1 j + lists 2 k = 0 →
    (j = 3 ∧ k = 2) ∨ (j = 4 ∧ k = 4) := by decide

/-- **No zero-sum matching in one copy.** There are no bijections `y, z` of the six positions
with `x_i + y_{y i} + z_{z i} = 0` for every `i`; the first four rows already exclude them. -/
theorem no_zero_sum_matching (y z : Fin 6 → Fin 6) (hy : Function.Injective y)
    (hz : Function.Injective z) (h : ∀ i, lists 0 i + lists 1 (y i) + lists 2 (z i) = 0) :
    False := by
  rcases row0_cases _ _ (h 0) with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases row1_cases _ _ (h 1) with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases row2_cases _ _ (h 2) with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
  rcases row3_cases _ _ (h 3) with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
  first
    | exact absurd (hz (b0.trans b1.symm)) (by decide)
    | exact absurd (hy (a0.trans a1.symm)) (by decide)
    | exact absurd (hy (a1.trans a2.symm)) (by decide)
    | exact absurd (hy (a2.trans a3.symm)) (by decide)
    | exact absurd (hz (b2.trans b3.symm)) (by decide)

/-! ### Linear algebra: commuting with a simple diagonal, and similar diagonals -/

/-- A matrix commuting with a diagonal matrix of distinct entries is diagonal. -/
theorem eq_diagonal_of_commute {n : ℕ} (d : Fin n → ℂ) (hd : Function.Injective d)
    (M : Matrix (Fin n) (Fin n) ℂ) (h : M * diagonal d = diagonal d * M) :
    M = diagonal fun i => M i i := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hij' := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at hij'
    have hne : d i - d j ≠ 0 := sub_ne_zero.mpr fun e => hij (hd e)
    rw [diagonal_apply_ne _ hij]
    have h0 : (d i - d j) * M i j = 0 := by linear_combination -hij'
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- A diagonal matrix unitarily similar to `diagonal c` has the entries of `c`, as a multiset:
the characteristic polynomials agree. -/
theorem diag_multiset_eq {n : ℕ} (e c : Fin n → ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : Vᴴ * V = 1) (h : diagonal e = V * diagonal c * Vᴴ) :
    Finset.univ.val.map e = Finset.univ.val.map c := by
  have hp : Matrix.charpoly (diagonal e) = Matrix.charpoly (diagonal c) := by
    rw [h, charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [charpoly_diagonal, charpoly_diagonal] at hp
  have key : ∀ d : Fin n → ℂ,
      (∏ i, (Polynomial.X - Polynomial.C (d i))).roots = Finset.univ.val.map d := by
    intro d
    have hm : (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (d i)) =
        (Finset.univ.val.map d).map fun a => Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [Finset.prod_eq_multiset_prod, hm, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← key e, ← key c, hp]

/-- If the entries of `e` are those of an injective `c`, as multisets, then `e = c ∘ y` for an
injective `y`. -/
theorem exists_perm_of_multiset_eq {n : ℕ} (e c : Fin n → ℂ) (hc : Function.Injective c)
    (h : Finset.univ.val.map e = Finset.univ.val.map c) :
    ∃ y : Fin n → Fin n, Function.Injective y ∧ ∀ i, c (y i) = e i := by
  have hmem : ∀ i, ∃ j, c j = e i := by
    intro i
    have : e i ∈ Finset.univ.val.map c := h ▸ Multiset.mem_map_of_mem e (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp this
    exact ⟨j, hj⟩
  have hnd : (Finset.univ.val.map e).Nodup := h ▸ Multiset.Nodup.map hc Finset.univ.nodup
  have he : ∀ a b, e a = e b → a = b := fun a b hab =>
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnd a (Finset.mem_univ a) b
      (Finset.mem_univ b) hab
  choose y hy using hmem
  refine ⟨y, fun a b hab => he a b ?_, hy⟩
  rw [← hy a, ← hy b, hab]

theorem lists_cast_injective (j : Fin 3) : Function.Injective fun i => (lists j i : ℂ) := by
  have : Function.Injective (lists j) := by revert j; decide
  exact Int.cast_injective.comp this

/-- **Matching, one copy.** Three pairwise commuting matrices, unitarily similar to the diagonal
matrices of the lists `𝒳₁, 𝒳₂, 𝒳₃`, do not sum to zero. -/
theorem matching_single (Y : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ)
    (hY : ∀ j, ∃ U : Matrix (Fin 6) (Fin 6) ℂ, Uᴴ * U = 1 ∧
      Y j = U * diagonal (fun i => (lists j i : ℂ)) * Uᴴ)
    (hcomm : ∀ i j, Y i * Y j = Y j * Y i) :
    Y 0 + Y 1 + Y 2 ≠ 0 := by
  intro hsum
  obtain ⟨W, hW, h0⟩ := hY 0
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have conj_mul : ∀ A B : Matrix (Fin 6) (Fin 6) ℂ,
      Wᴴ * A * W * (Wᴴ * B * W) = Wᴴ * (A * B) * W := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW', Matrix.one_mul]
  set Y' : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ := fun j => Wᴴ * Y j * W with hY'
  set x : Fin 6 → ℂ := fun i => (lists 0 i : ℂ) with hx
  have hY'0 : Y' 0 = diagonal x := by
    simp only [hY', h0]
    simp only [← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hc' : ∀ i j, Y' i * Y' j = Y' j * Y' i := by
    intro i j
    simp only [hY', conj_mul, hcomm i j]
  have hsum' : Y' 0 + Y' 1 + Y' 2 = 0 := by
    have : Y' 0 + Y' 1 + Y' 2 = Wᴴ * (Y 0 + Y 1 + Y 2) * W := by
      simp only [hY', Matrix.mul_add, Matrix.add_mul]
    rw [this, hsum, Matrix.mul_zero, Matrix.zero_mul]
  -- `Y' 1` is diagonal, hence so is `Y' 2`
  set e1 : Fin 6 → ℂ := fun i => Y' 1 i i with he1
  have hd1 : Y' 1 = diagonal e1 := by
    refine eq_diagonal_of_commute x (lists_cast_injective 0) (Y' 1) ?_
    rw [← hY'0]; exact hc' 1 0
  set e2 : Fin 6 → ℂ := fun i => -(x i + e1 i) with he2
  have hd2 : Y' 2 = diagonal e2 := by
    rw [eq_neg_of_add_eq_zero_right hsum', hY'0, hd1, diagonal_add, ← diagonal_neg]
  -- both are unitarily similar to the diagonal of their list
  have hsim : ∀ j : Fin 3, ∃ V : Matrix (Fin 6) (Fin 6) ℂ, Vᴴ * V = 1 ∧
      Y' j = V * diagonal (fun i => (lists j i : ℂ)) * Vᴴ := by
    intro j
    obtain ⟨U, hU, hUj⟩ := hY j
    refine ⟨Wᴴ * U, ?_, ?_⟩
    · rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W Wᴴ, hW', Matrix.one_mul, hU]
    · simp only [hY', hUj, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  obtain ⟨V1, hV1, h1⟩ := hsim 1
  obtain ⟨V2, hV2, h2⟩ := hsim 2
  obtain ⟨y, hy, hye⟩ := exists_perm_of_multiset_eq e1 _ (lists_cast_injective 1)
    (diag_multiset_eq e1 _ V1 hV1 (hd1 ▸ h1))
  obtain ⟨z, hz, hze⟩ := exists_perm_of_multiset_eq e2 _ (lists_cast_injective 2)
    (diag_multiset_eq e2 _ V2 hV2 (hd2 ▸ h2))
  refine no_zero_sum_matching y z hy hz fun i => ?_
  have hi : (lists 2 (z i) : ℂ) = -((lists 0 i : ℂ) + (lists 1 (y i) : ℂ)) := by
    rw [hze i, hye i]
  exact_mod_cast (by linear_combination hi :
    (lists 0 i : ℂ) + (lists 1 (y i) : ℂ) + (lists 2 (z i) : ℂ) = 0)

/-- The `𝒳₂`-partner of `x_i` in each copy: copy 0 takes `y_i`, copy 1 takes `y_{i+1}`. -/
def matchY (p : Fin 2 × Fin 6) : Fin 2 × Fin 6 := (p.1, if p.1 = 0 then p.2 else p.2 + 1)

/-- The `𝒳₃`-partner of `x_i` in each copy, spread over the two copies of `𝒳₃`. -/
def matchZ (p : Fin 2 × Fin 6) : Fin 2 × Fin 6 :=
  ![![(0, 1), (1, 1), (0, 2), (1, 2), (0, 3), (1, 3)],
    ![(0, 0), (1, 0), (0, 4), (1, 4), (0, 5), (1, 5)]] p.1 p.2

/-- **Matching, two copies.** With each list repeated twice, the entries split into 12 triples
`(x, y, z)`, one entry from each list, with `x + y + z = 0`: copy 0 pairs `x_i` with `y_i`, copy 1
pairs `x_i` with `y_{i+1}`. Commuting diagonal matrices realize these triples. -/
theorem matching_double :
    ∃ σ τ : Equiv.Perm (Fin 2 × Fin 6), ∀ p : Fin 2 × Fin 6,
      lists 0 p.2 + lists 1 (σ p).2 + lists 2 (τ p).2 = 0 := by
  refine ⟨Equiv.ofBijective matchY (by decide), Equiv.ofBijective matchZ (by decide), ?_⟩
  simp only [Equiv.ofBijective_apply]
  decide

end Proof
