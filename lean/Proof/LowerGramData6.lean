/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData5
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def ZC : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((1035 / 896 : ℂ) + (435 / 896 : ℂ) * iSqrt3),
      ((((45 / 128 : ℂ) + (-183 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((-297 / 896 : ℂ) + (-261 / 896 : ℂ) * iSqrt3) * q5);
      ((((-45 / 896 : ℂ) + (-345 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((-45 / 64 : ℂ) + (375 / 448 : ℂ) * iSqrt3),
      (((495 / 896 : ℂ) + (495 / 896 : ℂ) * iSqrt3) * q2);
      (((45 / 128 : ℂ) + (-45 / 896 : ℂ) * iSqrt3) * q5),
      (((-45 / 896 : ℂ) + (-135 / 896 : ℂ) * iSqrt3) * q2),
      ((-405 / 896 : ℂ) + (15 / 896 : ℂ) * iSqrt3)],
    !![((-927 / 448 : ℂ) + (-255 / 448 : ℂ) * iSqrt3),
      ((((-63 / 320 : ℂ) + (-1443 / 2240 : ℂ) * iSqrt3) * q5) * q2),
      (((3429 / 2240 : ℂ) + (-153 / 320 : ℂ) * iSqrt3) * q5);
      ((((477 / 448 : ℂ) + (-159 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((477 / 224 : ℂ) + (687 / 224 : ℂ) * iSqrt3),
      (((-1251 / 448 : ℂ) + (477 / 448 : ℂ) * iSqrt3) * q2);
      (((9 / 448 : ℂ) + (9 / 448 : ℂ) * iSqrt3) * q5),
      (((-333 / 448 : ℂ) + (9 / 448 : ℂ) * iSqrt3) * q2),
      ((-27 / 448 : ℂ) + (-303 / 448 : ℂ) * iSqrt3)],
    !![((-855 / 896 : ℂ) + (-135 / 896 : ℂ) * iSqrt3),
      ((((9 / 128 : ℂ) + (-603 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((135 / 128 : ℂ) + (-531 / 896 : ℂ) * iSqrt3) * q5);
      ((((765 / 896 : ℂ) + (-495 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((585 / 448 : ℂ) + (1395 / 448 : ℂ) * iSqrt3),
      (((-1755 / 896 : ℂ) + (1125 / 896 : ℂ) * iSqrt3) * q2);
      (((225 / 896 : ℂ) + (-15 / 896 : ℂ) * iSqrt3) * q5),
      (((-585 / 896 : ℂ) + (-75 / 896 : ℂ) * iSqrt3) * q2),
      ((-45 / 128 : ℂ) + (-495 / 896 : ℂ) * iSqrt3)],
    !![((153 / 5824 : ℂ) + (15 / 832 : ℂ) * iSqrt3),
      ((((99 / 29120 : ℂ) + (717 / 29120 : ℂ) * iSqrt3) * q5) * q2),
      (((-531 / 29120 : ℂ) + (369 / 29120 : ℂ) * iSqrt3) * q5);
      ((((-9 / 832 : ℂ) + (3 / 832 : ℂ) * iSqrt3) * q2) * q5),
      ((-9 / 416 : ℂ) + (-393 / 2912 : ℂ) * iSqrt3),
      (((9 / 5824 : ℂ) + (-9 / 832 : ℂ) * iSqrt3) * q2);
      (((9 / 5824 : ℂ) + (9 / 5824 : ℂ) * iSqrt3) * q5),
      (((207 / 5824 : ℂ) + (9 / 5824 : ℂ) * iSqrt3) * q2),
      ((-27 / 5824 : ℂ) + (57 / 5824 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem ZC_eq (i : Fin 4) : rhoDStarHint * commHint i = ZC i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [ZC,rhoDStarHint,commHint,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
