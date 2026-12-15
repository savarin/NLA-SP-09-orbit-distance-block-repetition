/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperNorm

/-! Checked tangent inputs for the upper-bound exponential path. -/

@[expose] public section

namespace Proof.UpperGeometry

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def roots : Fin 3 → ℂ := ![q5, q2, 1]

/-- The real skew-Hermitian directions, conjugated out of weighted coordinates. -/
noncomputable def rot (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (roots i * roots j / 8) •
    (RigidityCertificate.MatrixUnits.unit i j - RigidityCertificate.MatrixUnits.unit j i)

noncomputable def inputX : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![(26 : ℂ) • rot 0 2, (156 / 5 : ℂ) • rot 0 1 - (104 / 5 : ℂ) • rot 0 2,
    (26 : ℂ) • rot 0 1, (-3 / 5 : ℂ) • rot 0 1 + (2 / 5 : ℂ) • rot 0 2 + rot 1 2]

noncomputable def inputL : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![etaCoeff 0 • RigidityCertificate.MatrixUnits.unit 0 0,
    etaCoeff 1 • RigidityCertificate.MatrixUnits.unit 1 1, 0, 0]

noncomputable def inputN : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![0, 0, etaCoeff 2 • (refRᴴ * RigidityCertificate.MatrixUnits.unit 0 0 * refR), 0]

noncomputable def inputM (i : Fin 4) := inputL i + inputN i + (inputX i * C - C * inputX i)

theorem rot_star (i j : Fin 3) : (rot i j)ᴴ = -rot i j := by
  have hs (k : Fin 3) : star (roots k) = roots k := by
    fin_cases k <;> simp [roots, q2, q5]
  simp only [rot, conjTranspose_smul, conjTranspose_sub,
    RigidityCertificate.MatrixUnits.unit_star, star_div₀, star_mul, hs, star_ofNat]
  module

theorem inputX_star (i : Fin 4) : (inputX i)ᴴ = -inputX i := by
  fin_cases i <;> simp [inputX, rot_star] <;> module

-- BEGIN project-computed upper input hints
noncomputable def inputMHint : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![((-45 / 4 : ℂ) + (141 / 8 : ℂ) * iSqrt3),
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
      ((-21 / 2 : ℂ) + 8 * iSqrt3),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2);
      (((41 / 20 : ℂ) + (-1 / 5 : ℂ) * iSqrt3) * q5),
      ((-2 + (-7 / 8 : ℂ) * iSqrt3) * q2),
      (3 + (1 / 2 : ℂ) * iSqrt3)],
    !![((5 / 16 : ℂ) + (-23 / 16 : ℂ) * iSqrt3),
      ((((9 / 16 : ℂ) + (1 / 2 : ℂ) * iSqrt3) * q5) * q2),
      (((15 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5);
      ((((9 / 16 : ℂ) + (1 / 2 : ℂ) * iSqrt3) * q2) * q5),
      ((-85 / 8 : ℂ) + (105 / 8 : ℂ) * iSqrt3),
      (((-105 / 16 : ℂ) + 5 * iSqrt3) * q2);
      (((15 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5),
      (((-105 / 16 : ℂ) + 5 * iSqrt3) * q2),
      ((-75 / 16 : ℂ) + (85 / 16 : ℂ) * iSqrt3)],
    !![((3 / 104 : ℂ) + (7 / 104 : ℂ) * iSqrt3),
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q5) * q2),
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5);
      ((((-3 / 520 : ℂ) + (3 / 260 : ℂ) * iSqrt3) * q2) * q5),
      ((9 / 52 : ℂ) + (-5 / 52 : ℂ) * iSqrt3),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2);
      (((-23 / 520 : ℂ) + (7 / 520 : ℂ) * iSqrt3) * q5),
      (((-1 / 104 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q2),
      ((-21 / 104 : ℂ) + (3 / 104 : ℂ) * iSqrt3)]]

noncomputable def inputHHint : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(15 / 4 : ℂ),
      ((((-9 / 16 : ℂ) + (7 / 16 : ℂ) * iSqrt3) * q5) * q2),
      (((-3 / 4 : ℂ) + (-11 / 4 : ℂ) * iSqrt3) * q5);
      ((((-9 / 16 : ℂ) + (-7 / 16 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((15 / 16 : ℂ) + (5 / 16 : ℂ) * iSqrt3) * q2);
      (((-3 / 4 : ℂ) + (11 / 4 : ℂ) * iSqrt3) * q5),
      (((15 / 16 : ℂ) + (-5 / 16 : ℂ) * iSqrt3) * q2),
      (-15 / 4 : ℂ)],
    !![-6,
      ((((33 / 40 : ℂ) + (-7 / 40 : ℂ) * iSqrt3) * q5) * q2),
      (((18 / 5 : ℂ) + (1 / 10 : ℂ) * iSqrt3) * q5);
      ((((33 / 40 : ℂ) + (7 / 40 : ℂ) * iSqrt3) * q2) * q5),
      3,
      (((-63 / 8 : ℂ) + (-5 / 8 : ℂ) * iSqrt3) * q2);
      (((18 / 5 : ℂ) + (-1 / 10 : ℂ) * iSqrt3) * q5),
      (((-63 / 8 : ℂ) + (5 / 8 : ℂ) * iSqrt3) * q2),
      3],
    !![(-5 / 4 : ℂ),
      ((((9 / 16 : ℂ) + (9 / 16 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 4 : ℂ) + (3 / 4 : ℂ) * iSqrt3) * q5);
      ((((9 / 16 : ℂ) + (-9 / 16 : ℂ) * iSqrt3) * q2) * q5),
      5,
      (((-75 / 16 : ℂ) + (55 / 16 : ℂ) * iSqrt3) * q2);
      (((3 / 4 : ℂ) + (-3 / 4 : ℂ) * iSqrt3) * q5),
      (((-75 / 16 : ℂ) + (-55 / 16 : ℂ) * iSqrt3) * q2),
      (-15 / 4 : ℂ)],
    !![(3 / 26 : ℂ),
      ((((3 / 520 : ℂ) + (3 / 520 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 130 : ℂ) + (1 / 130 : ℂ) * iSqrt3) * q5);
      ((((3 / 520 : ℂ) + (-3 / 520 : ℂ) * iSqrt3) * q2) * q5),
      0,
      (((3 / 104 : ℂ) + (1 / 104 : ℂ) * iSqrt3) * q2);
      (((-9 / 130 : ℂ) + (-1 / 130 : ℂ) * iSqrt3) * q5),
      (((3 / 104 : ℂ) + (-1 / 104 : ℂ) * iSqrt3) * q2),
      (-3 / 26 : ℂ)]]

-- END project-computed upper input hints

set_option maxHeartbeats 0 in
-- Fixed 3-by-3 field arithmetic is checked in finite cases; the shared time/memory guard remains.
set_option maxRecDepth 10000 in
theorem inputM_eq (i : Fin 4) : inputM i = inputMHint i := by
  simp only [inputM, C, D, refD_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputMHint, inputX, inputL, inputN, rot, roots,
      RigidityCertificate.MatrixUnits.unit, Matrix.single, refR_eq,
      refA, centre, etaCoeff, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots

set_option maxHeartbeats 0 in
-- Fixed 3-by-3 field arithmetic is checked in finite cases; the shared time/memory guard remains.
set_option maxRecDepth 10000 in
theorem inputH_eq (i : Fin 4) : h (inputM i) = inputHHint i := by
  rw [inputM_eq]
  simp only [h, D, refD_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputMHint, inputHHint, q2, q5, iSqrt3, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct,
      Matrix.of_apply] <;> upper_roots

set_option maxHeartbeats 0 in
-- Fixed 3-by-3 field arithmetic is checked in finite cases; the shared time/memory guard remains.
set_option maxRecDepth 10000 in
/-- Each of the four inputs cancels the compressed linear Gram coefficient. -/
theorem input_linear_zero (i : Fin 4) : E * h (inputM i) * E = 0 := by
  rw [inputH_eq]
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [inputHHint, E, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots

end Proof.UpperGeometry
