/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerStationarity
/-! The partial trace over the fixed three-dimensional factor. -/
@[expose] public section
namespace Proof.LowerPartialTrace
open Matrix LowerTangent
noncomputable def overThree (m : ℕ) (M : Big m) : Small m := fun i j => ∑ a : Fin 3, M (i,a) (j,a)

theorem left_apply (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Big m)
    (i j : Fin m) (a b : Fin 3) :
    (blockRepeat m A * B) (i,a) (j,b) = ∑ c : Fin 3, A a c * B (i,c) (j,b) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockRepeat, ite_mul, Finset.sum_ite_irrel]

theorem right_apply (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Big m)
    (i j : Fin m) (a b : Fin 3) :
    (B * blockRepeat m A) (i,a) (j,b) = ∑ c : Fin 3, B (i,a) (j,c) * A c b := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockRepeat, mul_ite, Finset.sum_ite_irrel]

theorem cyclic_constant (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Big m) :
    overThree m (blockRepeat m A * B) = overThree m (B * blockRepeat m A) := by
  ext i j
  simp only [overThree, left_apply, right_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_comm _ _

theorem partial_add (m : ℕ) (A B : Big m) :
    overThree m (A + B) = overThree m A + overThree m B := by
  ext i j
  simp [overThree, Finset.sum_add_distrib]
theorem partial_sub (m : ℕ) (A B : Big m) :
    overThree m (A - B) = overThree m A - overThree m B := by
  ext i j
  simp [overThree, Finset.sum_sub_distrib]
theorem partial_neg (m : ℕ) (A : Big m) : overThree m (-A) = -overThree m A := by
  ext i j
  simp [overThree]

theorem cyclic4_constant (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (B C D : Big m) :
    overThree m (blockRepeat m A * B * C * D) = overThree m (B * C * D * blockRepeat m A) := by
  rw [show blockRepeat m A * B * C * D = blockRepeat m A * (B * C * D) by
    simp only [Matrix.mul_assoc]]
  exact cyclic_constant m A _

open UpperGeometry LowerSchurGeometry LowerStationarity in
/-- The matrix-valued weighted first variation vanishes, before taking the ordinary trace. -/
theorem linear_partial_zero (m : ℕ) (X : Big m) (hX : Xᴴ = -X) :
    overThree m (blockRepeat m rho * LowerSchurGeometry.linear m
      (X * blockRepeat m C - blockRepeat m C * X)) = 0 := by
  have h₁ := cyclic4_constant m C (blockRepeat m rho) (blockRepeat m D)ᴴ X
  have h₃ := cyclic4_constant m D (blockRepeat m rho) (blockRepeat m C)ᴴ X
  have h₄a := cyclic4_constant m Cᴴ (blockRepeat m D) (blockRepeat m rho) X
  have h₄b := cyclic4_constant m D (blockRepeat m rho) X (blockRepeat m C)ᴴ
  simp only [blockRepeat_conjTranspose] at h₁ h₃ h₄a h₄b
  have h₄ := h₄a.trans h₄b
  have he : overThree m (blockRepeat m rho * LowerSchurGeometry.linear m
      (X * blockRepeat m C - blockRepeat m C * X)) =
      overThree m ((blockRepeat m C * blockRepeat m rho * (blockRepeat m D)ᴴ -
        blockRepeat m rho * (blockRepeat m D)ᴴ * blockRepeat m C -
        blockRepeat m D * blockRepeat m rho * (blockRepeat m C)ᴴ +
        (blockRepeat m C)ᴴ * blockRepeat m D * blockRepeat m rho) * X) := by
    simp only [LowerSchurGeometry.linear, Dm, conjTranspose_sub, conjTranspose_mul,
      hX, blockRepeat_conjTranspose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, partial_add, partial_sub,
      partial_neg, ← Matrix.mul_assoc]
    rw [← h₁, ← h₃, ← h₄]
    abel
  rw [he, amplified_gradient_zero, Matrix.zero_mul]
  ext i j
  simp [overThree]

open UpperGeometry in
theorem E_rho : E * rho = rho := by
  simp only [rho, Matrix.mul_smul, Matrix.mul_sub, E_idempotent, E_vProjection]

open UpperGeometry in
theorem rho_E : rho * E = rho := by
  have he := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => Aᴴ) E_rho
  simpa only [conjTranspose_mul, rho_star, E_star] using he

open UpperGeometry LowerSchurGeometry in
theorem Em_rho (m : ℕ) : Em m * blockRepeat m rho = blockRepeat m rho := by
  rw [Em, blockRepeat_mul, E_rho]
open UpperGeometry LowerSchurGeometry in
theorem rho_Em (m : ℕ) : blockRepeat m rho * Em m = blockRepeat m rho := by
  rw [Em, blockRepeat_mul, rho_E]

open UpperGeometry LowerSchurGeometry in
/-- The paper's partial trace kills the compressed linear map on every skew input. -/
theorem compressed_linear_zero (m : ℕ) (X : Big m) (hX : Xᴴ = -X) :
    overThree m (blockRepeat m rho * (Em m * LowerSchurGeometry.linear m
      (X * blockRepeat m C - blockRepeat m C * X) * Em m)) = 0 := by
  let H := LowerSchurGeometry.linear m (X * blockRepeat m C - blockRepeat m C * X)
  have he : overThree m (blockRepeat m rho * (Em m * H * Em m)) =
      overThree m (blockRepeat m rho * H) := by
    calc overThree m (blockRepeat m rho * (Em m * H * Em m)) =
           overThree m ((blockRepeat m rho * Em m * H) * Em m) := by
             simp only [Matrix.mul_assoc]
         _ = overThree m (Em m * (blockRepeat m rho * Em m * H)) :=
           (cyclic_constant m E _).symm
         _ = overThree m (blockRepeat m rho * H) := by
           simp only [← Matrix.mul_assoc, Em_rho, rho_Em]
  rw [he]
  exact linear_partial_zero m X hX
end Proof.LowerPartialTrace
