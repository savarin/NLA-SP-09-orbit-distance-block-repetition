/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerWeighted
/-! Exact checked inputs for the transverse linear inverse. -/
@[expose] public section
namespace Proof.LowerTransverseData
open Matrix UpperGeometry LowerTangent LowerStationarity
noncomputable def basis : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![rot 0 1,rot 0 2,(iSqrt3 * q2 * q5 / 8) •
    (RigidityCertificate.MatrixUnits.unit 0 1 + RigidityCertificate.MatrixUnits.unit 1 0)]
noncomputable def weights : Fin 3 → ℂ := ![1,q2 * q5 / 5,q5 / 5]

-- BEGIN project-computed transverse hints
noncomputable def commHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((5 / 104 : ℂ) + (-5 / 52 : ℂ) * iSqrt3),
      ((((3 / 52 : ℂ) + (-9 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((15 / 208 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((3 / 52 : ℂ) + (-9 / 416 : ℂ) * iSqrt3) * q2) * q5),
      ((-5 / 104 : ℂ) + (5 / 52 : ℂ) * iSqrt3),
      (((-15 / 208 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2);
      (((15 / 208 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5),
      (((-15 / 208 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      0],
    !![((15 / 104 : ℂ) + (5 / 208 : ℂ) * iSqrt3),
      ((((15 / 416 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q5) * q2),
      (((1 / 104 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((15 / 416 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-5 / 416 : ℂ) + (5 / 208 : ℂ) * iSqrt3) * q2);
      (((1 / 104 : ℂ) + (-1 / 52 : ℂ) * iSqrt3) * q5),
      (((-5 / 416 : ℂ) + (5 / 208 : ℂ) * iSqrt3) * q2),
      ((-15 / 104 : ℂ) + (-5 / 208 : ℂ) * iSqrt3)],
    !![0,
      ((((27 / 416 : ℂ) + (3 / 52 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 52 : ℂ) + (15 / 208 : ℂ) * iSqrt3) * q5);
      ((((-27 / 416 : ℂ) + (-3 / 52 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((-15 / 416 : ℂ) + (15 / 208 : ℂ) * iSqrt3) * q2);
      (((-3 / 52 : ℂ) + (-15 / 208 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-15 / 208 : ℂ) * iSqrt3) * q2),
      0]]

noncomputable def hHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(5 / 52 : ℂ),
      ((((3 / 32 : ℂ) + (3 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 26 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q5);
      ((((3 / 32 : ℂ) + (-3 / 416 : ℂ) * iSqrt3) * q2) * q5),
      (5 / 26 : ℂ),
      (((-45 / 416 : ℂ) + (5 / 416 : ℂ) * iSqrt3) * q2);
      (((3 / 26 : ℂ) + (1 / 104 : ℂ) * iSqrt3) * q5),
      (((-45 / 416 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      0],
    !![(45 / 104 : ℂ),
      ((((27 / 416 : ℂ) + (3 / 416 : ℂ) * iSqrt3) * q5) * q2),
      (((-1 / 52 : ℂ) * iSqrt3) * q5);
      ((((27 / 416 : ℂ) + (-3 / 416 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 416 : ℂ) + (5 / 416 : ℂ) * iSqrt3) * q2);
      (((1 / 52 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-5 / 416 : ℂ) * iSqrt3) * q2),
      (-15 / 104 : ℂ)],
    !![0,
      ((((-9 / 416 : ℂ) + (3 / 32 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 104 : ℂ) + (3 / 26 : ℂ) * iSqrt3) * q5);
      ((((-9 / 416 : ℂ) + (-3 / 32 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 416 : ℂ) + (45 / 416 : ℂ) * iSqrt3) * q2);
      (((3 / 104 : ℂ) + (-3 / 26 : ℂ) * iSqrt3) * q5),
      (((15 / 416 : ℂ) + (-45 / 416 : ℂ) * iSqrt3) * q2),
      0]]

noncomputable def linearHint : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(10395 / 55016 : ℂ),
      ((((8289 / 110032 : ℂ) + (423 / 110032 : ℂ) * iSqrt3) * q5) * q2),
      (((2637 / 55016 : ℂ) + (-27 / 6877 : ℂ) * iSqrt3) * q5);
      ((((8289 / 110032 : ℂ) + (-423 / 110032 : ℂ) * iSqrt3) * q2) * q5),
      (675 / 6877 : ℂ),
      (((7785 / 110032 : ℂ) + (45 / 110032 : ℂ) * iSqrt3) * q2);
      (((2637 / 55016 : ℂ) + (27 / 6877 : ℂ) * iSqrt3) * q5),
      (((7785 / 110032 : ℂ) + (-45 / 110032 : ℂ) * iSqrt3) * q2),
      (2835 / 55016 : ℂ)],
    !![(16605 / 55016 : ℂ),
      ((((3213 / 55016 : ℂ) + (-99 / 55016 : ℂ) * iSqrt3) * q5) * q2),
      (((1629 / 27508 : ℂ) + (-9 / 55016 : ℂ) * iSqrt3) * q5);
      ((((3213 / 55016 : ℂ) + (99 / 55016 : ℂ) * iSqrt3) * q2) * q5),
      (-405 / 27508 : ℂ),
      (((45 / 1058 : ℂ) + (135 / 13754 : ℂ) * iSqrt3) * q2);
      (((1629 / 27508 : ℂ) + (9 / 55016 : ℂ) * iSqrt3) * q5),
      (((45 / 1058 : ℂ) + (-135 / 13754 : ℂ) * iSqrt3) * q2),
      (2835 / 55016 : ℂ)],
    !![(135 / 2392 : ℂ),
      ((((-27 / 1196 : ℂ) + (189 / 2392 : ℂ) * iSqrt3) * q5) * q2),
      (((81 / 2392 : ℂ) + (27 / 1196 : ℂ) * iSqrt3) * q5);
      ((((-27 / 1196 : ℂ) + (-189 / 2392 : ℂ) * iSqrt3) * q2) * q5),
      (-135 / 1196 : ℂ),
      (((-135 / 2392 : ℂ) * iSqrt3) * q2);
      (((81 / 2392 : ℂ) + (-27 / 1196 : ℂ) * iSqrt3) * q5),
      (((135 / 2392 : ℂ) * iSqrt3) * q2),
      (135 / 2392 : ℂ)]]

noncomputable def rankRows : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(10395 / 55016 : ℂ), (16605 / 55016 : ℂ), (135 / 2392 : ℂ);
      (8289 / 55016 : ℂ), (3213 / 27508 : ℂ), (-27 / 598 : ℂ);
      (2637 / 55016 : ℂ), (1629 / 27508 : ℂ), (81 / 2392 : ℂ)]

noncomputable def inverseRows : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-1717456 / 195075 : ℂ), (356408 / 39015 : ℂ), (349232 / 13005 : ℂ);
      (1882504 / 195075 : ℂ), (-38272 / 7803 : ℂ), (-98072 / 4335 : ℂ);
      (-19136 / 4335 : ℂ), (-169832 / 39015 : ℂ), (404248 / 13005 : ℂ)]

-- END project-computed transverse hints

set_option maxHeartbeats 0 in
-- Fixed exact 3-by-3 arithmetic; the unchanged shared resource guard remains in force.
set_option maxRecDepth 10000 in
theorem comm_eq (i : Fin 3) : basis i * C - C * basis i = commHint i := by
  rw [C_eq_hint]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [basis,commHint,CHint,rot,roots,RigidityCertificate.MatrixUnits.unit,
      Matrix.single,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.vecMul,dotProduct,
      Matrix.vecHead,Matrix.vecTail] <;> upper_roots

set_option maxHeartbeats 0 in
-- Each intermediate product is checked separately to keep definitional equality small.
set_option maxRecDepth 10000 in
theorem h_eq (i : Fin 3) : h (commHint i) = hHint i := by
  simp only [h,D,refD_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [commHint,hHint,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply] <;> upper_roots

set_option maxHeartbeats 0 in
-- The compressed products are checked against project-generated hints, not trusted as input.
set_option maxRecDepth 10000 in
theorem linear_eq (i : Fin 3) : UpperGeometry.linear (basis i) = linearHint i := by
  simp only [UpperGeometry.linear,comm_eq,h_eq]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,hHint,linearHint,q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three] <;> upper_roots

theorem rank_inverse : inverseRows * rankRows = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [rankRows,inverseRows,Matrix.mul_apply,Fin.sum_univ_three]

set_option maxHeartbeats 0 in
-- Weighted first-row samples reproduce the exact rank table in the paper.
set_option maxRecDepth 10000 in
theorem sampled_row (a i : Fin 3) :
    weights a * ((linearHint i 0 a).re : ℂ) = rankRows a i := by
  fin_cases a <;> fin_cases i <;>
    norm_num [weights,linearHint,rankRows,q2,q5,iSqrt3] <;> upper_roots
end Proof.LowerTransverseData
