/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData0
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def weightedM : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-2055 / 448 : ℂ) + (-1353 / 224 : ℂ) * iSqrt3),
      ((((75 / 224 : ℂ) + (27 / 448 : ℂ) * iSqrt3) * q5) * q2),
      (((-13 / 448 : ℂ) + (13 / 56 : ℂ) * iSqrt3) * q5);
      ((((477 / 224 : ℂ) + (725 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((-15 / 14 : ℂ) + (-25 / 224 : ℂ) * iSqrt3),
      (((-65 / 224 : ℂ) + (-195 / 448 : ℂ) * iSqrt3) * q2);
      (((-583 / 448 : ℂ) + (-37 / 224 : ℂ) * iSqrt3) * q5),
      (((5 / 28 : ℂ) + (-5 / 64 : ℂ) * iSqrt3) * q2),
      ((75 / 448 : ℂ) + (5 / 112 : ℂ) * iSqrt3)],
    !![((-243 / 224 : ℂ) + (95 / 112 : ℂ) * iSqrt3),
      ((((543 / 560 : ℂ) + (1067 / 1120 : ℂ) * iSqrt3) * q5) * q2),
      (((1331 / 1120 : ℂ) + (-1 / 70 : ℂ) * iSqrt3) * q5);
      ((((81 / 112 : ℂ) + (-27 / 224 : ℂ) * iSqrt3) * q2) * q5),
      ((-207 / 28 : ℂ) + (-577 / 112 : ℂ) * iSqrt3),
      (((-253 / 112 : ℂ) + (93 / 224 : ℂ) * iSqrt3) * q2);
      (((25 / 224 : ℂ) + (25 / 112 : ℂ) * iSqrt3) * q5),
      (((5 / 4 : ℂ) + (-103 / 224 : ℂ) * iSqrt3) * q2),
      ((51 / 224 : ℂ) + (-5 / 14 : ℂ) * iSqrt3)],
    !![((-115 / 448 : ℂ) + (197 / 224 : ℂ) * iSqrt3),
      ((((7 / 8 : ℂ) + (381 / 448 : ℂ) * iSqrt3) * q5) * q2),
      (((615 / 448 : ℂ) + (67 / 112 : ℂ) * iSqrt3) * q5);
      ((((47 / 224 : ℂ) + (-215 / 448 : ℂ) * iSqrt3) * q2) * q5),
      ((-935 / 112 : ℂ) + (-1595 / 224 : ℂ) * iSqrt3),
      (((-165 / 32 : ℂ) + (-1175 / 448 : ℂ) * iSqrt3) * q2);
      (((117 / 448 : ℂ) + (13 / 224 : ℂ) * iSqrt3) * q5),
      (((45 / 32 : ℂ) + (-365 / 448 : ℂ) * iSqrt3) * q2),
      ((495 / 448 : ℂ) + (-55 / 56 : ℂ) * iSqrt3)],
    !![((27 / 2912 : ℂ) + (-25 / 1456 : ℂ) * iSqrt3),
      ((((-51 / 3640 : ℂ) + (-213 / 14560 : ℂ) * iSqrt3) * q5) * q2),
      (((-37 / 2080 : ℂ) + (-19 / 3640 : ℂ) * iSqrt3) * q5);
      ((((-9 / 1456 : ℂ) + (3 / 2912 : ℂ) * iSqrt3) * q2) * q5),
      ((81 / 728 : ℂ) + (103 / 1456 : ℂ) * iSqrt3),
      (((17 / 1456 : ℂ) + (3 / 2912 : ℂ) * iSqrt3) * q2);
      (((-5 / 2912 : ℂ) + (-5 / 1456 : ℂ) * iSqrt3) * q5),
      (((-25 / 1456 : ℂ) + (17 / 2912 : ℂ) * iSqrt3) * q2),
      (-3 / 224 : ℂ)]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem weightedM_eq (i : Fin 4) : rho * (inputM i)ᴴ = weightedM i := by
  rw [inputM_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [weightedM,rho,vProjection,E,refR_eq,inputMHint,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
