/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData6
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def mmTable : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(52091 / 128 : ℂ),  ((-1807 / 224 : ℂ) + (12597 / 448 : ℂ) * iSqrt3),  ((-3237 / 224 : ℂ) +
      (14755 / 896 : ℂ) * iSqrt3),  ((101 / 224 : ℂ) + (-141 / 448 : ℂ) * iSqrt3);
      ((-1807 / 224 : ℂ) + (-12597 / 448 : ℂ) * iSqrt3),  (8333 / 32 : ℂ),  ((19539 / 64 : ℂ) +
      (-6565 / 224 : ℂ) * iSqrt3),  (-823 / 224 : ℂ);
      ((-3237 / 224 : ℂ) + (-14755 / 896 : ℂ) * iSqrt3),  ((19539 / 64 : ℂ) + (6565 / 224 : ℂ) *
      iSqrt3),  (482287 / 896 : ℂ),  ((-1809 / 448 : ℂ) + (-45 / 224 : ℂ) * iSqrt3);
      ((101 / 224 : ℂ) + (141 / 448 : ℂ) * iSqrt3),  (-823 / 224 : ℂ),  ((-1809 / 448 : ℂ) + (45
      / 224 : ℂ) * iSqrt3),  (167 / 2912 : ℂ)]

set_option maxHeartbeats 0 in
-- Exact scalar traces of staged products, checked under the shared resource guard.
set_option maxRecDepth 10000 in
theorem mm_eq (i j : Fin 4) :
    trace (weightedM i * inputM j) = mmTable i j := by
  rw [inputM_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [mmTable,weightedM,inputMHint,
      q2,q5,iSqrt3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
