/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
import Proof.LowerTransverse
open Matrix Proof Proof.LowerTangent Proof.LowerTransverseData Proof.LowerSchurGeometry
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Proof.LowerTransverseNegative

theorem altered_rank_rejected :
    inverseRows * (rankRows + Matrix.single 0 0 1) ≠ 1 := by
  intro h
  have hx := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  norm_num [inverseRows,rankRows,Matrix.mul_apply,Fin.sum_univ_three,Matrix.single_apply] at hx

/-- Without the zero weighted-trace hypothesis, an upper bound does not control the norm. -/
theorem zero_trace_cannot_be_omitted : ∃ H : Big 6,
    Hᴴ = H ∧ Em 6 * H * Em 6 = H ∧ H ≤ 0 ∧ 0 < ‖H‖ := by
  have he : Em 6 ≠ 0 := by
    intro h
    have hx := congrArg (fun M : Big 6 => M (0,0) (0,0)) h
    norm_num [Em,blockRepeat,UpperGeometry.E] at hx
  have hp : 0 ≤ Em 6 := by
    have hh := (posSemidef_conjTranspose_mul_self (Em 6)).nonneg
    rwa [Em_star,Em_square] at hh
  refine ⟨-Em 6,by simp [Em_star],by simp [Em_square],
    neg_nonpos.mpr hp,?_⟩
  simpa only [norm_neg] using norm_pos_iff.mpr he

#print axioms altered_rank_rejected
#print axioms zero_trace_cannot_be_omitted
end Proof.LowerTransverseNegative
