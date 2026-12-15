/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
import Proof.LowerBridge
open Matrix Proof Proof.LowerTangent Proof.LowerBridge Proof.UpperGeometry
open scoped Matrix.Norms.L2Operator
namespace Proof.LowerBridgeNegative

theorem deleted_cubic_rejected :
    polynomial 0 1 1 ≠
      (etaCoeff 0 * (bCoeff 0 : ℂ)) • (1 : Small 6) +
        ((eCoeff 0 : ℂ) / (dCoeff 0 : ℂ)) • (1 : Small 6) := by
  intro h
  have he : polynomial 0 1 1 -
      ((etaCoeff 0 * (bCoeff 0 : ℂ)) • (1 : Small 6) +
        ((eCoeff 0 : ℂ) / (dCoeff 0 : ℂ)) • (1 : Small 6)) =
      (182 / 153 : ℂ) • (1 : Small 6) := by
    simp only [polynomial,one_pow,dCoeff,Matrix.cons_val_zero]
    norm_num
  rw [h,sub_self] at he
  have hx := congrArg (fun M : Small 6 => M 0 0) he
  norm_num at hx

theorem reference_sign_rejected : blockRepeat 6 refA + blockRepeat 6 C ≠
    blockRepeat 6 refA - blockRepeat 6 C := by
  intro h
  have hx := congrArg (fun M : Big 6 => (M (0,0) (0,0)).re) h
  norm_num [blockRepeat,LowerStationarity.C_eq_hint,LowerStationarity.CHint,
    refA,centre,iSqrt3] at hx

#print axioms deleted_cubic_rejected
#print axioms reference_sign_rejected
end Proof.LowerBridgeNegative
