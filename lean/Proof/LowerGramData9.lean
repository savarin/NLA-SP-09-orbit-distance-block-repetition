/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData8
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def hhTable : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(57615 / 896 : ℂ),  ((-10557 / 224 : ℂ) + (-22287 / 448 : ℂ) * iSqrt3),  ((345 / 28 : ℂ) +
      (-26105 / 896 : ℂ) * iSqrt3),  ((1173 / 2912 : ℂ) + (3243 / 5824 : ℂ) * iSqrt3);
      ((-10557 / 224 : ℂ) + (22287 / 448 : ℂ) * iSqrt3),  (204861 / 1120 : ℂ),  ((33603 / 448 :
      ℂ) + (11615 / 224 : ℂ) * iSqrt3),  (-23529 / 14560 : ℂ);
      ((345 / 28 : ℂ) + (26105 / 896 : ℂ) * iSqrt3),  ((33603 / 448 : ℂ) + (-11615 / 224 : ℂ) *
      iSqrt3),  (80845 / 896 : ℂ),  ((-2967 / 5824 : ℂ) + (1035 / 2912 : ℂ) * iSqrt3);
      ((1173 / 2912 : ℂ) + (-3243 / 5824 : ℂ) * iSqrt3),  (-23529 / 14560 : ℂ),  ((-2967 / 5824
      : ℂ) + (-1035 / 2912 : ℂ) * iSqrt3),  (483 / 27040 : ℂ)]

set_option maxHeartbeats 0 in
-- Exact scalar traces of staged products, checked under the shared resource guard.
set_option maxRecDepth 10000 in
theorem hh_eq (i j : Fin 4) :
    trace (weightedH i * inputHHint j) = hhTable i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hhTable,weightedH,inputHHint,
      q2,q5,iSqrt3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
