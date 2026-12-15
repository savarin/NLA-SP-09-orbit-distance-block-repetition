/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerNormalization
/-! Exact leading input cancellation and explicit transverse correction coordinates. -/
@[expose] public section
namespace Proof.LowerLeadingInputs
open Matrix LowerTangent LowerAmplified LowerFamilyJets LowerSchurFamily LowerSchurGeometry
open UpperGeometry
open scoped Matrix.Norms.L2Operator

noncomputable def Z (Y : Fin 3 → Small 6) (j : Fin 3) : Small 6 :=
  (bCoeff j : ℝ) • (Y j) ^ 2
noncomputable def leading (Y : Fin 3 → Small 6) : Big 6 :=
  ∑ j : Fin 3, lift 6 (inputX j.castSucc) (Z Y j)
noncomputable def coordinate1 (Y : Fin 3 → Small 6) : Small 6 :=
  (156 / 5 : ℂ) • Z Y 1 + (26 : ℂ) • Z Y 2
noncomputable def coordinate2 (Y : Fin 3 → Small 6) : Small 6 :=
  (26 : ℂ) • Z Y 0 - (104 / 5 : ℂ) • Z Y 1

theorem Z_star (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) (j : Fin 3) :
    (Z Y j)ᴴ = Z Y j := by
  simp only [Z,conjTranspose_smul,star_trivial,conjTranspose_pow,hh]

theorem coordinate1_star (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    (coordinate1 Y)ᴴ = coordinate1 Y := by
  simp [coordinate1,conjTranspose_smul,conjTranspose_add,Z_star Y hh]
theorem coordinate2_star (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    (coordinate2 Y)ᴴ = coordinate2 Y := by
  simp [coordinate2,conjTranspose_smul,conjTranspose_sub,Z_star Y hh]

theorem comm_lift (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small 6) :
    commutator (lift 6 A H) = lift 6 (A * C - C * A) H := by
  change lift 6 A H * blockRepeat 6 C - blockRepeat 6 C * lift 6 A H = _
  simp only [← lift_one,lift_mul,Matrix.one_mul,Matrix.mul_one,← lift_sub]

theorem total_lift (i : Fin 4) (H : Small 6) :
    lift 6 (inputL i) H + lift 6 (inputN i) H + commutator (lift 6 (inputX i) H) =
      lift 6 (inputM i) H := by
  rw [comm_lift,← lift_add,← lift_add]
  rfl

theorem input_cancel (i : Fin 4) (H : Small 6) (hh : Hᴴ = H) :
    compressedLinear (lift 6 (inputL i) H + lift 6 (inputN i) H) +
      LowerTransverse.variation 6 (lift 6 (inputX i) H) = 0 := by
  have hz : compressedLinear (lift 6 (inputL i) H + lift 6 (inputN i) H +
      commutator (lift 6 (inputX i) H)) = 0 := by
    rw [total_lift]
    change Em 6 * hBig 6 (lift 6 (inputM i) H) * Em 6 = 0
    rw [hBig_lift 6 _ H hh]
    simp only [Em,← lift_one,lift_mul,Matrix.one_mul,Matrix.mul_one]
    rw [input_linear_zero i]
    ext p q
    simp
  rw [map_add] at hz
  exact hz

theorem L_leading (Y : Fin 3 → Small 6) :
    Lk 0 Y = ∑ j : Fin 3, lift 6 (inputL j.castSucc) (Z Y j) := by
  unfold Lk
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> ext p q <;>
    norm_num [Z,coeff,Lpos,inputL,lift_apply,Matrix.smul_apply,Complex.real_smul] <;> ring

theorem N_leading (Y : Fin 3 → Small 6) :
    Nk 0 Y = ∑ j : Fin 3, lift 6 (inputN j.castSucc) (Z Y j) := by
  unfold Nk
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> ext p q <;>
    norm_num [Z,coeff,Npos,inputN,lift_apply,Matrix.smul_apply,Complex.real_smul,refR_star]
  ring

theorem leading_cancel (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    compressedLinear (Lk 0 Y + Nk 0 Y) + LowerTransverse.variation 6 (leading Y) = 0 := by
  rw [L_leading,N_leading,← Finset.sum_add_distrib,leading,map_sum,map_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  exact input_cancel j.castSucc (Z Y j) (Z_star Y hh j)

theorem leading_expression (Y : Fin 3 → Small 6) :
    leading Y = lift 6 (rot 0 1) (coordinate1 Y) + lift 6 (rot 0 2) (coordinate2 Y) := by
  rw [leading,Fin.sum_univ_three]
  change lift 6 ((26 : ℂ) • rot 0 2) (Z Y 0) +
      lift 6 ((156 / 5 : ℂ) • rot 0 1 - (104 / 5 : ℂ) • rot 0 2) (Z Y 1) +
        lift 6 ((26 : ℂ) • rot 0 1) (Z Y 2) = _
  simp only [coordinate1,coordinate2,map_add,map_sub,lift_scalar_right,lift_smul,lift_sub]
  module
end Proof.LowerLeadingInputs
