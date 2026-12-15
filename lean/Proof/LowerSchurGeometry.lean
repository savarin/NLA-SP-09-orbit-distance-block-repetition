/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerTaylor
/-! Exact Schur test identities on the repeated reference face. -/
@[expose] public section
namespace Proof.LowerSchurGeometry
open Matrix UpperGeometry LowerTangent
open scoped Matrix.Norms.L2Operator
noncomputable def Em (m : ℕ) := blockRepeat m E
noncomputable def Fm (m : ℕ) := blockRepeat m F
noncomputable def Dm (m : ℕ) := blockRepeat m D
noncomputable def H₀ (m : ℕ) := (Dm m)ᴴ * Dm m
noncomputable def linear (m : ℕ) (M : Big m) := (Dm m)ᴴ * M + Mᴴ * Dm m
noncomputable def correction (m : ℕ) (M : Big m) :=
  (13 / 23 : ℂ) • (Fm m * linear m M * Em m)
noncomputable def quadratic (m : ℕ) (M J : Big m) :=
  Em m * (Mᴴ * M + linear m J +
    (13 / 23 : ℂ) • (linear m M * Fm m * linear m M)) * Em m

theorem Em_star (m : ℕ) : (Em m)ᴴ = Em m := by
  rw [Em, blockRepeat_conjTranspose, E_star]
theorem Fm_star (m : ℕ) : (Fm m)ᴴ = Fm m := by
  simp only [Fm, blockRepeat_conjTranspose, F, conjTranspose_sub, conjTranspose_one, E_star]
theorem Em_square (m : ℕ) : Em m * Em m = Em m := by
  rw [Em, blockRepeat_mul, E_idempotent]
theorem Em_Fm (m : ℕ) : Em m * Fm m = 0 := by
  simp only [Em, Fm, blockRepeat_mul, F, Matrix.mul_sub, Matrix.mul_one, E_idempotent,
    sub_self]
  exact (RigidityCertificate.MatrixUnits.repeated m).map_zero
theorem Fm_Em (m : ℕ) : Fm m * Em m = 0 := by
  simp only [Em, Fm, blockRepeat_mul, F, Matrix.sub_mul, Matrix.one_mul, E_idempotent,
    sub_self]
  exact (RigidityCertificate.MatrixUnits.repeated m).map_zero
theorem Fm_square (m : ℕ) : Fm m * Fm m = Fm m := by
  have hf : F * F = F := by unfold F; noncomm_ring [E_idempotent]
  rw [Fm, blockRepeat_mul, hf]
theorem H₀_eq (m : ℕ) : H₀ m = (27 / 13 : ℂ) • Em m + (4 / 13 : ℂ) • Fm m := by
  simp only [H₀, Dm, blockRepeat_conjTranspose, blockRepeat_mul, reference_gram,
    blockRepeat_add, blockRepeat_smul, Em, Fm]
theorem H₀_Em (m : ℕ) : H₀ m * Em m = (27 / 13 : ℂ) • Em m := by
  simp only [H₀_eq, Matrix.add_mul, Matrix.smul_mul, Em_square, Fm_Em, smul_zero, add_zero]
theorem Em_H₀ (m : ℕ) : Em m * H₀ m = (27 / 13 : ℂ) • Em m := by
  simp only [H₀_eq, Matrix.mul_add, Matrix.mul_smul, Em_square, Em_Fm, smul_zero, add_zero]
theorem H₀_Fm (m : ℕ) : H₀ m * Fm m = (4 / 13 : ℂ) • Fm m := by
  simp only [H₀_eq, Matrix.add_mul, Matrix.smul_mul, Em_Fm, Fm_square, smul_zero, zero_add]
theorem linear_star (m : ℕ) (M : Big m) : (linear m M)ᴴ = linear m M := by
  simp only [linear, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, add_comm]
theorem correction_star (m : ℕ) (M : Big m) :
    (correction m M)ᴴ = (13 / 23 : ℂ) • (Em m * linear m M * Fm m) := by
  simp only [correction, conjTranspose_smul, conjTranspose_mul, Em_star, Fm_star,
    linear_star, star_div₀, star_ofNat, Matrix.mul_assoc]
theorem Em_correction (m : ℕ) (M : Big m) : Em m * correction m M = 0 := by
  simp only [correction, Matrix.mul_smul, ← Matrix.mul_assoc, Em_Fm, Matrix.zero_mul, smul_zero]
theorem correction_Em (m : ℕ) (M : Big m) : correction m M * Em m = correction m M := by
  simp only [correction, Matrix.smul_mul, Matrix.mul_assoc, Em_square]
theorem H₀_correction (m : ℕ) (M : Big m) :
    H₀ m * correction m M = (4 / 13 : ℂ) • correction m M := by
  simp only [correction, Matrix.mul_smul, ← Matrix.mul_assoc, H₀_Fm,
    Matrix.smul_mul, smul_smul]
  module

theorem correction_star_Em (m : ℕ) (M : Big m) : (correction m M)ᴴ * Em m = 0 := by
  have he := congrArg (fun A : Big m => Aᴴ) (Em_correction m M)
  simpa only [conjTranspose_mul, Em_star, conjTranspose_zero] using he

theorem constant_identity (m : ℕ) : Em m * H₀ m * Em m = (27 / 13 : ℂ) • Em m := by
  rw [Em_H₀, Matrix.smul_mul, Em_square]

theorem first_identity (m : ℕ) (M : Big m) :
    (Em m * H₀ m) * correction m M +
      (Em m * linear m M + (correction m M)ᴴ * H₀ m) * Em m =
        Em m * linear m M * Em m := by
  rw [Em_H₀, Matrix.smul_mul, Em_correction, smul_zero, Matrix.add_mul,
    zero_add, Matrix.mul_assoc (correction m M)ᴴ, H₀_Em, Matrix.mul_smul,
    correction_star_Em, smul_zero, add_zero]

theorem test_norm_identity (m : ℕ) (M : Big m) :
    (Em m + correction m M)ᴴ * (Em m + correction m M) =
      Em m + (correction m M)ᴴ * correction m M := by
  simp only [conjTranspose_add, Em_star, Matrix.add_mul, Matrix.mul_add,
    Em_square, Em_correction, correction_star_Em, add_zero, zero_add]

/-- The quadratic coefficient left after subtracting the reference test-vector norm. -/
theorem quadratic_identity (m : ℕ) (M J : Big m) :
    (Em m * linear m M + (correction m M)ᴴ * H₀ m) * correction m M +
      (Em m * (Mᴴ * M + linear m J) + (correction m M)ᴴ * linear m M) * Em m -
      (27 / 13 : ℂ) • ((correction m M)ᴴ * correction m M) = quadratic m M J := by
  have hcross : (correction m M)ᴴ * linear m M * Em m =
      (13 / 23 : ℂ) • (Em m * linear m M * Fm m * linear m M * Em m) := by
    simp only [correction_star, Matrix.smul_mul, Matrix.mul_assoc]
  have hcross' : Em m * linear m M * correction m M =
      (13 / 23 : ℂ) • (Em m * linear m M * Fm m * linear m M * Em m) := by
    simp only [correction, Matrix.mul_smul, Matrix.mul_assoc]
  have hsquare : (correction m M)ᴴ * correction m M =
      (169 / 529 : ℂ) • (Em m * linear m M * Fm m * linear m M * Em m) := by
    rw [correction_star]
    simp only [correction, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Fm m) (Fm m), Fm_square]
    norm_num
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, H₀_correction,
    Matrix.mul_smul, hcross, hcross', hsquare,
    smul_smul, quadratic]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]
  module
end Proof.LowerSchurGeometry
