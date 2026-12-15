/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerRate
/-! The positive flat-direction coefficient of the paper's second variation. -/
@[expose] public section
namespace Proof.LowerSecondVariation
open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator
noncomputable def flatJ := (1 / 2 : ℂ) •
  (inputX 3 * inputM 3 - inputM 3 * inputX 3)
-- BEGIN project-computed lower flat hints
noncomputable def flatXHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,
      (((-3 / 40 : ℂ) * q5) * q2),
      ((1 / 20 : ℂ) * q5);
      (((3 / 40 : ℂ) * q2) * q5),
      0,
      ((1 / 8 : ℂ) * q2);
      ((-1 / 20 : ℂ) * q5),
      ((-1 / 8 : ℂ) * q2),
      0]

noncomputable def flatJHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((-7 / 1040 : ℂ) + (-11 / 2080 : ℂ) * iSqrt3),
      ((((-7 / 832 : ℂ) + (31 / 4160 : ℂ) * iSqrt3) * q5) * q2),
      (((-9 / 2080 : ℂ) + (-1 / 260 : ℂ) * iSqrt3) * q5);
      ((((-7 / 832 : ℂ) + (31 / 4160 : ℂ) * iSqrt3) * q2) * q5),
      ((-7 / 1040 : ℂ) + (7 / 520 : ℂ) * iSqrt3),
      (((-129 / 4160 : ℂ) + (37 / 4160 : ℂ) * iSqrt3) * q2);
      (((-9 / 2080 : ℂ) + (-1 / 260 : ℂ) * iSqrt3) * q5),
      (((-129 / 4160 : ℂ) + (37 / 4160 : ℂ) * iSqrt3) * q2),
      ((7 / 520 : ℂ) + (-17 / 2080 : ℂ) * iSqrt3)]

noncomputable def flatH2Hint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-23 / 1040 : ℂ),
      ((((-7 / 1040 : ℂ) + (1 / 520 : ℂ) * iSqrt3) * q5) * q2),
      (((-3 / 260 : ℂ) + (-1 / 208 : ℂ) * iSqrt3) * q5);
      ((((-7 / 1040 : ℂ) + (-1 / 520 : ℂ) * iSqrt3) * q2) * q5),
      (7 / 260 : ℂ),
      (((-9 / 520 : ℂ) + (11 / 1040 : ℂ) * iSqrt3) * q2);
      (((-3 / 260 : ℂ) + (1 / 208 : ℂ) * iSqrt3) * q5),
      (((-9 / 520 : ℂ) + (-11 / 1040 : ℂ) * iSqrt3) * q2),
      (-1 / 1040 : ℂ)]

noncomputable def flatSHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-259 / 110032 : ℂ),
      ((((-4189 / 550160 : ℂ) + (35 / 13754 : ℂ) * iSqrt3) * q5) * q2),
      (((-291 / 34385 : ℂ) + (-445 / 110032 : ℂ) * iSqrt3) * q5);
      ((((-4189 / 550160 : ℂ) + (-35 / 13754 : ℂ) * iSqrt3) * q2) * q5),
      (1919 / 68770 : ℂ),
      (((-4851 / 275080 : ℂ) + (5459 / 550160 : ℂ) * iSqrt3) * q2);
      (((-291 / 34385 : ℂ) + (445 / 110032 : ℂ) * iSqrt3) * q5),
      (((-4851 / 275080 : ℂ) + (-5459 / 550160 : ℂ) * iSqrt3) * q2),
      (1031 / 550160 : ℂ)]

noncomputable def flatQHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(-677 / 55016 : ℂ),
      ((((-9059 / 1100320 : ℂ) + (-73 / 220064 : ℂ) * iSqrt3) * q5) * q2),
      (((-2157 / 550160 : ℂ) + (73 / 110032 : ℂ) * iSqrt3) * q5);
      ((((-9059 / 1100320 : ℂ) + (73 / 220064 : ℂ) * iSqrt3) * q2) * q5),
      (3683 / 275080 : ℂ),
      (((-5409 / 1100320 : ℂ) + (-365 / 220064 : ℂ) * iSqrt3) * q2);
      (((-2157 / 550160 : ℂ) + (-73 / 110032 : ℂ) * iSqrt3) * q5),
      (((-5409 / 1100320 : ℂ) + (365 / 220064 : ℂ) * iSqrt3) * q2),
      (-112 / 34385 : ℂ)]

-- END project-computed lower flat hints
theorem flatX_eq : inputX 3 = flatXHint := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatXHint, inputX, rot, roots, q2, q5,
      RigidityCertificate.MatrixUnits.unit, Matrix.single,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply] <;> ring

set_option maxHeartbeats 2000000 in
-- Exact 3-by-3 arithmetic; exponential and matrix norm estimates are separate.
theorem flatJ_eq : flatJ = flatJHint := by
  rw [flatJ, inputM_eq, flatX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatJHint, inputMHint, flatXHint, q2, q5, iSqrt3,
      RigidityCertificate.MatrixUnits.unit, Matrix.single, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots
noncomputable def flatH2 : Matrix (Fin 3) (Fin 3) ℂ :=
  (inputM 3)ᴴ * inputM 3 + h flatJ
set_option maxHeartbeats 0 in
-- Fixed small-matrix coefficient arithmetic is staged to keep memory bounded.
set_option maxRecDepth 10000 in
theorem flatH2_eq : flatH2 = flatH2Hint := by
  simp only [flatH2, h, D, refD_eq, flatJ_eq, inputM_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatH2Hint, flatJHint, inputMHint, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots

noncomputable def flatS : Matrix (Fin 3) (Fin 3) ℂ :=
  flatH2 + (13 / 23 : ℂ) • (h (inputM 3) * F * h (inputM 3))
set_option maxHeartbeats 0 in
-- Fixed small-matrix coefficient arithmetic is staged to keep memory bounded.
set_option maxRecDepth 10000 in
theorem flatS_eq : flatS = flatSHint := by
  simp only [flatS, flatH2_eq, inputH_eq, F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatSHint, flatH2Hint, inputHHint, E, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply] <;> upper_roots

noncomputable def flatQ : Matrix (Fin 3) (Fin 3) ℂ := E * flatS * E
set_option maxHeartbeats 0 in
-- Fixed small-matrix coefficient arithmetic is staged to keep memory bounded.
set_option maxRecDepth 10000 in
theorem flatQ_eq : flatQ = flatQHint := by
  rw [flatQ, flatS_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatQHint, flatSHint, E, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct,
      Matrix.of_apply] <;> upper_roots

set_option maxHeartbeats 0 in
-- Fixed scalar trace of the exact quadratic form, with no numerical approximation.
set_option maxRecDepth 10000 in
theorem flat_trace : trace (rho * flatQ) = (1 / 52 : ℂ) := by
  rw [flatQ_eq]
  simp only [rho, vProjection, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, trace_sub, trace_smul]
  norm_num [flatQHint, E, rho, vProjection, refR_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Fin.sum_univ_three, q2, q5, iSqrt3, Matrix.vecMul,
    dotProduct, Matrix.of_apply]
  upper_roots
end Proof.LowerSecondVariation
