/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCompression
/-! The weighted linear trace vanishes for every skew perturbation, at every multiplicity. -/
@[expose] public section
namespace Proof.LowerStationarity
open Matrix UpperGeometry LowerTangent
open scoped Matrix.Norms.L2Operator
-- BEGIN project-computed stationary hint
noncomputable def rhoDStarHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((153 / 364 : ℂ) + (-45 / 364 : ℂ) * iSqrt3),
      ((((-135 / 1456 : ℂ) + (81 / 1456 : ℂ) * iSqrt3) * q5) * q2),
      (((9 / 728 : ℂ) + (-3 / 104 : ℂ) * iSqrt3) * q5);
      ((((-135 / 1456 : ℂ) + (81 / 1456 : ℂ) * iSqrt3) * q2) * q5),
      ((225 / 364 : ℂ) + (-135 / 364 : ℂ) * iSqrt3),
      (((135 / 1456 : ℂ) + (75 / 1456 : ℂ) * iSqrt3) * q2);
      (((9 / 728 : ℂ) + (-3 / 104 : ℂ) * iSqrt3) * q5),
      (((135 / 1456 : ℂ) + (75 / 1456 : ℂ) * iSqrt3) * q2),
      0]

noncomputable def CHint : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((3 / 13 : ℂ) + (15 / 52 : ℂ) * iSqrt3),
      ((((1 / 52 : ℂ) + (-1 / 26 : ℂ) * iSqrt3) * q5) * q2),
      (((3 / 26 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q5);
      ((((1 / 52 : ℂ) + (-1 / 26 : ℂ) * iSqrt3) * q2) * q5),
      ((9 / 13 : ℂ) + (3 / 26 : ℂ) * iSqrt3),
      (((15 / 52 : ℂ) + (-1 / 13 : ℂ) * iSqrt3) * q2);
      (((3 / 26 : ℂ) + (1 / 52 : ℂ) * iSqrt3) * q5),
      (((15 / 52 : ℂ) + (-1 / 13 : ℂ) * iSqrt3) * q2),
      ((4 / 13 : ℂ) + (7 / 52 : ℂ) * iSqrt3)]
-- END project-computed stationary hint

set_option maxHeartbeats 0 in
-- Exact fixed 3-by-3 arithmetic; the shared time/memory guard remains in force.
set_option maxRecDepth 10000 in
theorem rhoDStar_eq : rho * Dᴴ = rhoDStarHint := by
  simp only [rho, vProjection, D, refD_eq, Matrix.smul_mul, Matrix.sub_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rhoDStarHint, E, refR_eq, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply] <;> upper_roots

theorem C_eq_hint : C = CHint := by
  simp only [C, D, refD_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CHint, refA, centre, q2, q5, iSqrt3, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply] <;> ring

noncomputable def gradient : Matrix (Fin 3) (Fin 3) ℂ :=
  C * rho * Dᴴ - rho * Dᴴ * C - D * rho * Cᴴ + Cᴴ * D * rho

set_option maxHeartbeats 0 in
-- Exact fixed 3-by-3 arithmetic, using a separately checked product hint.
set_option maxRecDepth 10000 in
theorem gradient_zero : gradient = 0 := by
  have hr : D * rho = rhoDStarHintᴴ := by
    rw [← rhoDStar_eq, conjTranspose_mul, conjTranspose_conjTranspose, rho_star]
  change C * rho * Dᴴ - rho * Dᴴ * C - D * rho * Cᴴ + Cᴴ * D * rho = 0
  rw [Matrix.mul_assoc C rho Dᴴ, rhoDStar_eq, hr,
    Matrix.mul_assoc Cᴴ D rho, hr, C_eq_hint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rhoDStarHint, CHint, q2, q5, iSqrt3,
      Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
      Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots
theorem trace_gradient {I : Type*} [Fintype I]
    (ρ D C X : Matrix I I ℂ) (hX : Xᴴ = -X) :
    trace (ρ * (Dᴴ * (X * C - C * X) + (X * C - C * X)ᴴ * D)) =
      trace ((C * ρ * Dᴴ - ρ * Dᴴ * C - D * ρ * Cᴴ + Cᴴ * D * ρ) * X) := by
  classical
  have hrot (A B C D : Matrix I I ℂ) : trace (A * B * C * D) = trace (B * C * D * A) := by
    rw [show A * B * C * D = A * (B * C * D) by simp only [Matrix.mul_assoc], trace_mul_comm]
  have h₁ := hrot C ρ Dᴴ X
  have h₃ := hrot D ρ Cᴴ X
  have h₄ := (hrot Cᴴ D ρ X).trans (hrot D ρ X Cᴴ)
  simp only [conjTranspose_sub, conjTranspose_mul, hX, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, trace_add, trace_sub,
    trace_neg, ← Matrix.mul_assoc]
  rw [← h₁, ← h₃, ← h₄]
  ring

theorem amplified_gradient_zero (m : ℕ) :
    blockRepeat m C * blockRepeat m rho * (blockRepeat m D)ᴴ -
      blockRepeat m rho * (blockRepeat m D)ᴴ * blockRepeat m C -
      blockRepeat m D * blockRepeat m rho * (blockRepeat m C)ᴴ +
      (blockRepeat m C)ᴴ * blockRepeat m D * blockRepeat m rho = 0 := by
  have he := congrArg (blockRepeat m) gradient_zero
  have hz : blockRepeat m (0 : Matrix (Fin 3) (Fin 3) ℂ) = 0 :=
    (RigidityCertificate.MatrixUnits.repeated m).map_zero
  simpa only [gradient, blockRepeat_add, blockRepeat_sub, blockRepeat_mul,
    blockRepeat_conjTranspose, hz] using he

theorem linear_trace_zero (m : ℕ) (X : Big m) (hX : Xᴴ = -X) :
    trace (blockRepeat m rho * LowerSchurGeometry.linear m
      (X * blockRepeat m C - blockRepeat m C * X)) = 0 := by
  have he := trace_gradient (blockRepeat m rho) (blockRepeat m D) (blockRepeat m C) X hX
  rw [amplified_gradient_zero, Matrix.zero_mul, trace_zero] at he
  exact he
end Proof.LowerStationarity
