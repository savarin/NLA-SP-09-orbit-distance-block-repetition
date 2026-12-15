/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSchur
/-! The final trace obstruction for Hermitian limits with the three prescribed spectra. -/
@[expose] public section
namespace Proof.LowerObstruction
open Matrix LowerFamilies
open scoped ComplexOrder MatrixOrder

noncomputable def obstruction (Y : Fin 3 → LowerTangent.Small 6) : ℂ :=
  2 * (trace (Y 0 ^ 2 * Y 1 ^ 2) + trace (Y 0 ^ 2 * Y 2 ^ 2) + trace (Y 1 ^ 2 * Y 2 ^ 2)) -
    (trace (Y 0 ^ 4) + trace (Y 1 ^ 4) + trace (Y 2 ^ 4))

theorem commute_of_trace_nonpos (A B : LowerTangent.Small 6)
    (hA : Aᴴ = A) (hB : Bᴴ = B)
    (h : (2 * trace (A ^ 2 * B ^ 2) - 2 * trace (A * B * A * B)).re ≤ 0) :
    A * B = B * A := by
  rw [commutator_trace A B hA hB] at h
  have hp := (posSemidef_conjTranspose_mul_self (A * B - B * A)).trace_nonneg
  have hh := RCLike.nonneg_iff.mp hp
  have hz : trace ((A * B - B * A)ᴴ * (A * B - B * A)) = 0 :=
    Complex.ext (le_antisymm h hh.1) hh.2
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

/-- The limiting trace expression is positive on the permitted zero-sum triples. -/
theorem matching_obstruction_pos (Y : Fin 3 → LowerTangent.Small 6)
    (hY : ∀ j, Y j ∈ orbit j) (hsum : Y 0 + Y 1 + Y 2 = 0) :
    0 < (obstruction Y).re := by
  by_contra! hn
  have hy2 : Y 2 = -(Y 0 + Y 1) := by
    calc Y 2 = Y 2 - (Y 0 + Y 1 + Y 2) := by rw [hsum]; simp
         _ = _ := by abel
  have he : obstruction Y = 2 * trace (Y 0 ^ 2 * Y 1 ^ 2) -
      2 * trace (Y 0 * Y 1 * Y 0 * Y 1) := by
    simpa only [obstruction, hy2] using trace_obstruction_identity (Y 0) (Y 1)
  rw [he] at hn
  have hc := commute_of_trace_nonpos (Y 0) (Y 1)
    (orbit_hermitian 0 _ (hY 0)) (orbit_hermitian 1 _ (hY 1)) hn
  have hall : ∀ i j, Y i * Y j = Y j * Y i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hy2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, hc]
  exact matching_single Y hY hall hsum
end Proof.LowerObstruction
