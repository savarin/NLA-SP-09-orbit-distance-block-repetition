/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
import Proof.LowerPreRate
open Matrix Proof Proof.LowerTangent Proof.LowerFamilies Proof.UpperGeometry Proof.LowerTransverse
open scoped Matrix.Norms.L2Operator
namespace Proof.LowerPreRateNegative

theorem changed_total_trace_rejected :
    trace (listMatrix 0 + listMatrix 1 + listMatrix 2 + Matrix.single 0 0 1) ≠ 0 := by
  norm_num [listMatrix,Matrix.trace,lists,Fin.sum_univ_succ,Matrix.single_apply]

/-- The full generator cannot be controlled by its linear variation without the energy argument. -/
theorem flat_nonzero_invisible : ∃ X : Big 6, X ≠ 0 ∧ variation 6 X = 0 := by
  let X : Big 6 := lift 6 (inputX 3) 1
  refine ⟨X,?_,?_⟩
  · intro hz
    have he : X (0,1) (0,2) = q2 / 8 := by
      norm_num [X,lift_apply,inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single_apply]
    have hh := congrArg (fun A : Big 6 => A (0,1) (0,2)) hz
    rw [he] at hh
    have h2 : q2 ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
    exact (div_ne_zero h2 (by norm_num)) hh
  · exact flat_zero 6 1 (by simp)

#print axioms changed_total_trace_rejected
#print axioms flat_nonzero_invisible
end Proof.LowerPreRateNegative
