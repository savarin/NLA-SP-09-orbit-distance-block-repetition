/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData4
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def ZN : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0,
      0,
      0;
      0,
      0,
      0;
      0,
      0,
      0],
    !![0,
      0,
      0;
      0,
      0,
      0;
      0,
      0,
      0],
    !![((-225 / 448 : ℂ) + (-333 / 448 : ℂ) * iSqrt3),
      ((((-225 / 448 : ℂ) + (-333 / 448 : ℂ) * iSqrt3) * q5) * q2),
      (((-225 / 448 : ℂ) + (-333 / 448 : ℂ) * iSqrt3) * q5);
      ((((117 / 448 : ℂ) + (405 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((585 / 224 : ℂ) + (2025 / 224 : ℂ) * iSqrt3),
      (((585 / 448 : ℂ) + (2025 / 448 : ℂ) * iSqrt3) * q2);
      (((-27 / 64 : ℂ) + (9 / 64 : ℂ) * iSqrt3) * q5),
      (((-135 / 64 : ℂ) + (45 / 64 : ℂ) * iSqrt3) * q2),
      ((-135 / 64 : ℂ) + (45 / 64 : ℂ) * iSqrt3)],
    !![0,
      0,
      0;
      0,
      0,
      0;
      0,
      0,
      0]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem ZN_eq (i : Fin 4) : rhoDStarHint * inputN i = ZN i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [ZN, rhoDStarHint, inputN, etaCoeff, refR_eq, RigidityCertificate.MatrixUnits.unit,
      Matrix.single,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
