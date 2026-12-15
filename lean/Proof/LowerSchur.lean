/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerAmplified
/-! Necessary matrix inequalities for the Section 6 Schur compression. -/
@[expose] public section
namespace Proof.LowerSchur
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- A residual-norm bound is a Gram-matrix order bound. -/
theorem gram_le (A : M) (ell : ℝ) (h : ‖A‖ ^ 2 ≤ ell) : Aᴴ * A ≤ (ell : ℂ) • 1 := by
  have hg := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  simp only [Matrix.star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] at hg
  have hs (r : ℝ) : (r : ℂ) • (1 : M) = r • (1 : M) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hs ell]
  exact hg.trans (by
    have hh : (‖A‖ ^ 2 : ℝ) • (1 : M) ≤ ell • (1 : M) :=
      smul_le_smul_of_nonneg_right h Matrix.PosSemidef.one.nonneg
    exact hh)

/-- Every Schur test matrix preserves a necessary Gram inequality. -/
theorem test_gram_le (A Y : M) (ell : ℝ) (h : ‖A‖ ^ 2 ≤ ell) :
    Yᴴ * (Aᴴ * A) * Y ≤ (ell : ℂ) • (Yᴴ * Y) := by
  have hh := star_left_conjugate_le_conjugate (gram_le A ell h) Y
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one] using hh
end Proof.LowerSchur
