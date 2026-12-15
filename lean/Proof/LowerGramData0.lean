/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCompactInputs
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def commHint : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((15 / 4 : ℂ) + (5 / 8 : ℂ) * iSqrt3),
      ((((15 / 16 : ℂ) + (-1 / 4 : ℂ) * iSqrt3) * q5) * q2),
      (((1 / 4 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5);
      ((((15 / 16 : ℂ) + (-1 / 4 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-5 / 16 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2);
      (((1 / 4 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5),
      (((-5 / 16 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2),
      ((-15 / 4 : ℂ) + (-5 / 8 : ℂ) * iSqrt3)],
    !![((-3 / 2 : ℂ) + (-7 / 2 : ℂ) * iSqrt3),
      ((((21 / 20 : ℂ) + (-19 / 40 : ℂ) * iSqrt3) * q5) * q2),
      (((41 / 20 : ℂ) + (-1 / 5 : ℂ) * iSqrt3) * q5);
      ((((21 / 20 : ℂ) + (-19 / 40 : ℂ) * iSqrt3) * q2) * q5),
      ((-3 / 2 : ℂ) + 3 * iSqrt3),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2);
      (((41 / 20 : ℂ) + (-1 / 5 : ℂ) * iSqrt3) * q5),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2),
      (3 + (1 / 2 : ℂ) * iSqrt3)],
    !![((5 / 4 : ℂ) + (-5 / 2 : ℂ) * iSqrt3),
      ((((3 / 2 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q5) * q2),
      (((15 / 8 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5);
      ((((3 / 2 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q2) * q5),
      ((-5 / 4 : ℂ) + (5 / 2 : ℂ) * iSqrt3),
      (((-15 / 8 : ℂ) + (-5 / 16 : ℂ) * iSqrt3) * q2);
      (((15 / 8 : ℂ) + (-1 / 2 : ℂ) * iSqrt3) * q5),
      (((-15 / 8 : ℂ) + (-5 / 16 : ℂ) * iSqrt3) * q2),
      0],
    !![((3 / 104 : ℂ) + (7 / 104 : ℂ) * iSqrt3),
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q5) * q2),
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5);
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q2) * q5),
      ((9 / 52 : ℂ) + (-5 / 52 : ℂ) * iSqrt3),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2);
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2),
      ((-21 / 104 : ℂ) + (3 / 104 : ℂ) * iSqrt3)]]

set_option maxHeartbeats 0 in
-- Exact fixed products under the unchanged shared time and memory guard.
set_option maxRecDepth 10000 in
theorem commHint_eq (i : Fin 4) : inputX i * C - C * inputX i = commHint i := by
  rw [C_eq_hint]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [commHint,inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single,CHint,
      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
