/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData3
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def ZX : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-45 / 224 : ℂ) + (15 / 32 : ℂ) * iSqrt3),
      0,
      (((153 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5);
      ((((-135 / 448 : ℂ) + (-75 / 448 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-675 / 448 : ℂ) + (405 / 448 : ℂ) * iSqrt3) * q2);
      0,
      0,
      ((45 / 224 : ℂ) + (-15 / 32 : ℂ) * iSqrt3)],
    !![((423 / 112 : ℂ) + (-285 / 112 : ℂ) * iSqrt3),
      ((((459 / 280 : ℂ) + (-27 / 56 : ℂ) * iSqrt3) * q5) * q2),
      (((-153 / 140 : ℂ) + (9 / 28 : ℂ) * iSqrt3) * q5);
      ((((-243 / 112 : ℂ) + (177 / 112 : ℂ) * iSqrt3) * q2) * q5),
      ((-405 / 112 : ℂ) + (243 / 112 : ℂ) * iSqrt3),
      (((135 / 112 : ℂ) + (-81 / 112 : ℂ) * iSqrt3) * q2);
      (((-81 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5),
      (((27 / 112 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q2),
      ((-9 / 56 : ℂ) + (3 / 8 : ℂ) * iSqrt3)],
    !![((675 / 224 : ℂ) + (-405 / 224 : ℂ) * iSqrt3),
      ((((153 / 112 : ℂ) + (-45 / 112 : ℂ) * iSqrt3) * q5) * q2),
      0;
      ((((-225 / 112 : ℂ) + (135 / 112 : ℂ) * iSqrt3) * q2) * q5),
      ((-675 / 224 : ℂ) + (405 / 224 : ℂ) * iSqrt3),
      0;
      (((-135 / 224 : ℂ) + (-75 / 224 : ℂ) * iSqrt3) * q5),
      (((45 / 224 : ℂ) + (-15 / 32 : ℂ) * iSqrt3) * q2),
      0],
    !![((-423 / 5824 : ℂ) + (285 / 5824 : ℂ) * iSqrt3),
      ((((-963 / 29120 : ℂ) + (75 / 5824 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 4160 : ℂ) + (45 / 5824 : ℂ) * iSqrt3) * q5);
      ((((243 / 5824 : ℂ) + (-177 / 5824 : ℂ) * iSqrt3) * q2) * q5),
      ((135 / 2912 : ℂ) + (-159 / 2912 : ℂ) * iSqrt3),
      (((45 / 832 : ℂ) + (-27 / 832 : ℂ) * iSqrt3) * q2);
      (((81 / 5824 : ℂ) + (45 / 5824 : ℂ) * iSqrt3) * q5),
      (((-27 / 5824 : ℂ) + (9 / 832 : ℂ) * iSqrt3) * q2),
      ((153 / 5824 : ℂ) + (33 / 5824 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem ZX_eq (i : Fin 4) : rhoDStarHint * inputX i = ZX i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [ZX,rhoDStarHint,inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
