/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerFamilies
/-! The flat quadratic coefficient with arbitrary Hermitian matrix multiplicity. -/
@[expose] public section
namespace Proof.LowerAmplified
open Matrix LowerTangent UpperGeometry LowerSecondVariation
open scoped Matrix.Norms.L2Operator

open scoped Kronecker in
theorem lift_mul (m : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (H K : Small m) :
    lift m A H * lift m B K = lift m (A * B) (H * K) := by
  simp only [lift_eq_kronecker, mul_kronecker_mul]
open scoped Kronecker in
theorem lift_star (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    (lift m A H)ᴴ = lift m Aᴴ Hᴴ := by
  simp only [lift_eq_kronecker, conjTranspose_kronecker]
open scoped Kronecker in
theorem lift_one (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    lift m A 1 = blockRepeat m A := by
  simp only [lift_eq_kronecker, blockRepeat_eq_kronecker]
theorem lift_add (m : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    lift m (A + B) H = lift m A H + lift m B H := by
  ext p q
  simp only [lift_apply, Matrix.add_apply, add_mul]
theorem lift_sub (m : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    lift m (A - B) H = lift m A H - lift m B H := by
  ext p q
  simp only [lift_apply, Matrix.sub_apply, sub_mul]
theorem lift_smul (m : ℕ) (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    lift m (c • A) H = c • lift m A H := by
  ext p q
  simp only [lift_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

noncomputable def hBig (m : ℕ) (M : Big m) : Big m :=
  (blockRepeat m D)ᴴ * M + Mᴴ * blockRepeat m D
noncomputable def quadratic (m : ℕ) (X M : Big m) : Big m :=
  let J := (1 / 2 : ℂ) • (X * M - M * X)
  blockRepeat m E * (Mᴴ * M + hBig m J +
    (13 / 23 : ℂ) • (hBig m M * blockRepeat m F * hBig m M)) * blockRepeat m E

theorem hBig_lift (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) (hH : Hᴴ = H) :
    hBig m (lift m A H) = lift m (h A) H := by
  simp only [hBig, ← lift_one, lift_star, conjTranspose_one, hH, lift_mul,
    Matrix.one_mul, Matrix.mul_one, ← lift_add, h]

theorem pureM_eq (m : ℕ) (T : Small m) :
    lift m (inputX 3) T * blockRepeat m C - blockRepeat m C * lift m (inputX 3) T =
      lift m (inputM 3) T := by
  simp only [← lift_one, lift_mul, Matrix.mul_one, Matrix.one_mul, ← lift_sub]
  congr 1
  simp [inputM, inputL, inputN]

theorem pure_quadratic_eq (m : ℕ) (T : Small m) (hT : Tᴴ = T) :
    quadratic m (lift m (inputX 3) T) (lift m (inputM 3) T) = lift m flatQ (T ^ 2) := by
  have ht : (T ^ 2)ᴴ = T ^ 2 := by simp only [conjTranspose_pow, hT]
  have hj : (1 / 2 : ℂ) •
      (lift m (inputX 3) T * lift m (inputM 3) T -
        lift m (inputM 3) T * lift m (inputX 3) T) = lift m flatJ (T ^ 2) := by
    simp only [lift_mul, ← lift_sub, ← lift_smul, ← pow_two, flatJ]
  dsimp only [quadratic]
  rw [hj, hBig_lift m flatJ (T ^ 2) ht, hBig_lift m (inputM 3) T hT]
  simp only [lift_star, hT, ← lift_one, lift_mul, Matrix.one_mul, Matrix.mul_one, ← pow_two,
    ← lift_add, ← lift_smul, flatQ, flatS, flatH2]

theorem pure_flat_trace (m : ℕ) (T : Small m) (hT : Tᴴ = T) :
    trace (blockRepeat m rho * quadratic m (lift m (inputX 3) T) (lift m (inputM 3) T)) =
      (1 / 52 : ℂ) * trace (T ^ 2) := by
  rw [pure_quadratic_eq m T hT, ← lift_one, lift_mul, Matrix.one_mul,
    lift_eq_kronecker, trace_kronecker, flat_trace]
  ring
end Proof.LowerAmplified
