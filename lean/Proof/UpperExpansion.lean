/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Rigidity

/-! Exponential remainder estimates for the upper-bound unitary path. -/

@[expose] public section

namespace Proof.UpperExpansion

open Matrix Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact unitary path used for the local three-dimensional witnesses. -/
theorem exp_unitary (X : Matrix ι ι ℂ) (hX : Xᴴ = -X) :
    (NormedSpace.exp X)ᴴ * NormedSpace.exp X = 1 := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have h := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (show X ∈ skewAdjoint (Matrix ι ι ℂ) from hX)
  exact (Unitary.mem_iff.mp h).1

/-- Third-order exponential error, in the matrix operator norm. -/
theorem exp_quadratic_error :
    (fun X : Matrix ι ι ℂ => NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • X ^ 2))
      =O[𝓝 0] (fun X => ‖X‖ ^ 3) := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix ι ι ℂ)).isBigO_sub_partialSum_pow 3
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    NormedSpace.expSeries_apply_eq] using h

/-- An order-two matrix path has an order-six error after its quadratic exponential jet. -/
theorem exp_quadratic_error_path (X : ℝ → Matrix ι ι ℂ)
    (hlim : Tendsto X (𝓝 0) (𝓝 0))
    (hX : X =O[𝓝 0] (fun t : ℝ => t ^ 2)) :
    (fun t => NormedSpace.exp (X t) - (1 + X t + (1 / 2 : ℂ) • X t ^ 2))
      =O[𝓝 0] (fun t : ℝ => t ^ 6) := by
  have h := exp_quadratic_error.comp_tendsto hlim
  apply h.trans
  simpa only [Function.comp_def, ← pow_mul] using hX.norm_left.pow 3

/-- Higher monomials are bounded by lower monomials near zero. -/
theorem monomial_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hkn : k ≤ n) (A : E) :
    (fun t : ℝ => t ^ n • A) =O[𝓝 0] (fun t : ℝ => t ^ k) := by
  have hlim : Tendsto (fun t : ℝ => t ^ (n - k) • A) (𝓝 0)
      (𝓝 ((0 : ℝ) ^ (n - k) • A)) := by
    exact ((continuous_id.pow (n - k)).smul continuous_const).tendsto 0
  have h := (isBigO_refl (fun t : ℝ => t ^ k) (𝓝 0)).smul (hlim.isBigO_one ℝ)
  simpa only [smul_smul, ← pow_add, Nat.add_sub_of_le hkn, smul_eq_mul, mul_one] using h

noncomputable def path (A B C : Matrix ι ι ℂ) (t : ℝ) :=
  t ^ 2 • A + t ^ 3 • B + t ^ 4 • C

theorem path_order_two (A B C : Matrix ι ι ℂ) :
    path A B C =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  exact ((monomial_order 2 2 le_rfl A).add (monomial_order 2 3 (by decide) B)).add
    (monomial_order 2 4 (by decide) C)

omit [Fintype ι] [DecidableEq ι] in
theorem path_tendsto_zero (A B C : Matrix ι ι ℂ) :
    Tendsto (path A B C) (𝓝 0) (𝓝 0) := by
  have h : Continuous (path A B C) := by unfold path; fun_prop
  simpa [path] using h.tendsto 0

theorem path_square_identity (A B C : Matrix ι ι ℂ) (t : ℝ) :
    path A B C t ^ 2 - t ^ 4 • A ^ 2 =
      t ^ 5 • (A * B + B * A) + t ^ 6 • (A * C + C * A + B ^ 2) +
      t ^ 7 • (B * C + C * B) + t ^ 8 • C ^ 2 := by
  simp only [path, pow_two, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

theorem path_square_error (A B C : Matrix ι ι ℂ) :
    (fun t => path A B C t ^ 2 - t ^ 4 • A ^ 2) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  simp_rw [path_square_identity]
  exact (((monomial_order 5 5 le_rfl (A * B + B * A)).add
    (monomial_order 5 6 (by decide) (A * C + C * A + B ^ 2))).add
    (monomial_order 5 7 (by decide) (B * C + C * B))).add
    (monomial_order 5 8 (by decide) (C ^ 2))

omit [Fintype ι] [DecidableEq ι] in
theorem half_smul (M : Matrix ι ι ℂ) : (1 / 2 : ℂ) • M = (1 / 2 : ℝ) • M := by
  simpa using IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ) M

/-- The fourth-order exponential jet along the paper's polynomial generator. -/
theorem exp_path_error (A B C : Matrix ι ι ℂ) :
    (fun t => NormedSpace.exp (path A B C t) -
      (1 + path A B (C + (1 / 2 : ℝ) • A ^ 2) t))
      =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  have h6 := exp_quadratic_error_path (path A B C) (path_tendsto_zero A B C)
    (path_order_two A B C)
  have hp : (fun t : ℝ => t ^ 6) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
    simpa only [smul_eq_mul, mul_one] using monomial_order 5 6 (by decide) (1 : ℝ)
  have hs := (path_square_error A B C).const_smul_left (1 / 2 : ℝ)
  have heq (t : ℝ) : NormedSpace.exp (path A B C t) -
      (1 + path A B (C + (1 / 2 : ℝ) • A ^ 2) t) =
      (NormedSpace.exp (path A B C t) -
        (1 + path A B C t + (1 / 2 : ℂ) • path A B C t ^ 2)) +
        (1 / 2 : ℝ) • (path A B C t ^ 2 - t ^ 4 • A ^ 2) := by
    rw [half_smul]
    unfold path
    simp only [smul_add, smul_sub, smul_smul]
    module
  simp_rw [heq]
  exact (h6.trans hp).add hs

end Proof.UpperExpansion
