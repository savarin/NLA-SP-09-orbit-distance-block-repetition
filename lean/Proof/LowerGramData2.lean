/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData1
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def rhoH : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((705 / 896 : ℂ) + (95 / 128 : ℂ) * iSqrt3),
      ((((-129 / 896 : ℂ) + (137 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((-447 / 896 : ℂ) + (-939 / 896 : ℂ) * iSqrt3) * q5);
      ((((-285 / 896 : ℂ) + (-185 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((135 / 448 : ℂ) + (-235 / 448 : ℂ) * iSqrt3),
      (((165 / 128 : ℂ) + (1395 / 896 : ℂ) * iSqrt3) * q2);
      (((165 / 896 : ℂ) + (5 / 896 : ℂ) * iSqrt3) * q5),
      (((75 / 896 : ℂ) + (85 / 896 : ℂ) * iSqrt3) * q2),
      ((-975 / 896 : ℂ) + (-195 / 896 : ℂ) * iSqrt3)],
    !![((-969 / 448 : ℂ) + (5 / 64 : ℂ) * iSqrt3),
      ((((-537 / 2240 : ℂ) + (-467 / 2240 : ℂ) * iSqrt3) * q5) * q2),
      (((5919 / 2240 : ℂ) + (759 / 2240 : ℂ) * iSqrt3) * q5);
      ((((465 / 448 : ℂ) + (-47 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((303 / 224 : ℂ) + (209 / 224 : ℂ) * iSqrt3),
      (((-2931 / 448 : ℂ) + (-183 / 448 : ℂ) * iSqrt3) * q2);
      (((-3 / 64 : ℂ) + (79 / 448 : ℂ) * iSqrt3) * q5),
      (((-129 / 448 : ℂ) + (29 / 448 : ℂ) * iSqrt3) * q2),
      ((363 / 448 : ℂ) + (-453 / 448 : ℂ) * iSqrt3)],
    !![((-685 / 896 : ℂ) + (375 / 896 : ℂ) * iSqrt3),
      ((((-181 / 896 : ℂ) + (-31 / 896 : ℂ) * iSqrt3) * q5) * q2),
      (((1047 / 896 : ℂ) + (-313 / 896 : ℂ) * iSqrt3) * q5);
      ((((325 / 896 : ℂ) + (-355 / 896 : ℂ) * iSqrt3) * q2) * q5),
      ((695 / 448 : ℂ) + (-15 / 448 : ℂ) * iSqrt3),
      (((-3015 / 896 : ℂ) + (1805 / 896 : ℂ) * iSqrt3) * q2);
      (((135 / 896 : ℂ) + (5 / 128 : ℂ) * iSqrt3) * q5),
      (((15 / 896 : ℂ) + (85 / 896 : ℂ) * iSqrt3) * q2),
      ((-705 / 896 : ℂ) + (-345 / 896 : ℂ) * iSqrt3)],
    !![((141 / 5824 : ℂ) + (-15 / 5824 : ℂ) * iSqrt3),
      ((((93 / 29120 : ℂ) + (9 / 4160 : ℂ) * iSqrt3) * q5) * q2),
      (((-891 / 29120 : ℂ) + (-51 / 29120 : ℂ) * iSqrt3) * q5);
      ((((-45 / 5824 : ℂ) + (3 / 5824 : ℂ) * iSqrt3) * q2) * q5),
      ((-27 / 2912 : ℂ) + (-3 / 416 : ℂ) * iSqrt3),
      (((279 / 5824 : ℂ) + (27 / 5824 : ℂ) * iSqrt3) * q2);
      (((9 / 5824 : ℂ) + (-11 / 5824 : ℂ) * iSqrt3) * q5),
      (((3 / 832 : ℂ) + (-1 / 5824 : ℂ) * iSqrt3) * q2),
      ((-87 / 5824 : ℂ) + (57 / 5824 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem rhoH_eq (i : Fin 4) : rho * h (inputM i) = rhoH i := by
  rw [inputH_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [rhoH,rho,vProjection,E,refR_eq,inputHHint,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
