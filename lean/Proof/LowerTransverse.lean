/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerTransverseData
/-! A bounded explicit inverse on the lifted transverse slice. -/
@[expose] public section
namespace Proof.LowerTransverse
open Matrix LowerTangent LowerAmplified LowerTransverseData UpperGeometry LowerSchurGeometry
open scoped Matrix.Norms.L2Operator

noncomputable def variation (m : ℕ) : Big m →L[ℝ] Big m where
  toFun X := Em m * LowerSchurGeometry.linear m
    (X * blockRepeat m C - blockRepeat m C * X) * Em m
  map_add' A B := by
    simp only [LowerSchurGeometry.linear,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.sub_mul,conjTranspose_add,conjTranspose_sub]
    abel
  map_smul' r A := by
    simp [LowerSchurGeometry.linear,smul_sub,
      smul_add,conjTranspose_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul]
  cont := by unfold LowerSchurGeometry.linear; fun_prop

noncomputable def transverse (m : ℕ) (H : Fin 3 → Small m) : Big m :=
  ∑ i : Fin 3, lift m (basis i) (H i)
noncomputable def sample (m : ℕ) (a : Fin 3) : Big m →L[ℝ] Small m :=
  weights a • ((realPart m).comp (block m 0 a))
noncomputable def recover (m : ℕ) (i : Fin 3) : Big m →L[ℝ] Small m :=
  ∑ a : Fin 3, inverseRows i a • sample m a
noncomputable def reconstruct (m : ℕ) : Big m →L[ℝ] Big m :=
  ∑ i : Fin 3, (lift m (basis i)).comp (recover m i)

theorem variation_lift (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m)
    (hH : Hᴴ = H) : variation m (lift m A H) = lift m (UpperGeometry.linear A) H := by
  have hc : lift m A H * blockRepeat m C - blockRepeat m C * lift m A H =
      lift m (A * C - C * A) H := by
    simp only [← lift_one,lift_mul,Matrix.one_mul,Matrix.mul_one,← lift_sub]
  change Em m * hBig m (lift m A H * blockRepeat m C - blockRepeat m C * lift m A H) * Em m = _
  rw [hc,hBig_lift m _ H hH]
  simp only [Em,← lift_one,lift_mul,Matrix.one_mul,Matrix.mul_one,UpperGeometry.linear]

theorem realPart_smul (m : ℕ) (c : ℂ) (H : Small m) (hH : Hᴴ = H) :
    realPart m (c • H) = (c.re : ℂ) • H := by
  have hc : (1 / 2 : ℂ) * (c + star c) = (c.re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [realPart_apply,conjTranspose_smul,hH,← add_smul,smul_smul,hc]

theorem sample_lift (m : ℕ) (a : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (H : Small m) (hH : Hᴴ = H) :
    sample m a (lift m A H) = (weights a * (A 0 a).re) • H := by
  have hb : block m 0 a (lift m A H) = A 0 a • H := by ext i j; rfl
  simp only [sample,_root_.smul_apply,ContinuousLinearMap.comp_apply,hb,
    realPart_smul m _ H hH,smul_smul]

theorem sample_variation (m : ℕ) (H : Fin 3 → Small m) (hH : ∀ i, (H i)ᴴ = H i)
    (a : Fin 3) : sample m a (variation m (transverse m H)) =
      ∑ i : Fin 3, rankRows a i • H i := by
  simp only [transverse,map_sum,variation_lift m _ _ (hH _),linear_eq,
    sample_lift m a _ _ (hH _),sampled_row]

theorem recover_variation (m : ℕ) (H : Fin 3 → Small m) (hH : ∀ i, (H i)ᴴ = H i)
    (i : Fin 3) : recover m i (variation m (transverse m H)) = H i := by
  simp only [recover,_root_.smul_apply,_root_.add_apply,
    sample_variation m H hH,Fin.sum_univ_three]
  fin_cases i <;> norm_num [rankRows,inverseRows,smul_add,smul_smul] <;> module

theorem reconstructed (m : ℕ) (H : Fin 3 → Small m) (hH : ∀ i, (H i)ᴴ = H i) :
    reconstruct m (variation m (transverse m H)) = transverse m H := by
  calc reconstruct m (variation m (transverse m H)) =
      ∑ i : Fin 3, lift m (basis i) (recover m i (variation m (transverse m H))) := by
        simp only [reconstruct,_root_.sum_apply,ContinuousLinearMap.comp_apply]
       _ = ∑ i : Fin 3, lift m (basis i) (H i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [recover_variation m H hH]
       _ = transverse m H := rfl

theorem norm_transverse (m : ℕ) (H : Fin 3 → Small m) (hH : ∀ i, (H i)ᴴ = H i) :
    ‖transverse m H‖ ≤ ‖reconstruct m‖ * ‖variation m (transverse m H)‖ := by
  calc ‖transverse m H‖ = ‖reconstruct m (variation m (transverse m H))‖ :=
         congrArg norm (reconstructed m H hH).symm
       _ ≤ _ := ContinuousLinearMap.le_opNorm _ _

theorem flat_zero (m : ℕ) (T : Small m) (hT : Tᴴ = T) :
    variation m (lift m (inputX 3) T) = 0 := by
  have hz : UpperGeometry.linear (inputX 3) = 0 := by
    simpa [UpperGeometry.linear,inputM,inputL,inputN] using input_linear_zero 3
  rw [variation_lift m _ _ hT,hz]
  ext p q
  simp

theorem basis_scaled : basis 2 = (Real.sqrt 3 : ℂ) • imagRot := by
  ext a b
  simp [basis,imagRot,iSqrt3,Matrix.smul_apply]
  ring

noncomputable def sliceCoefficients (m : ℕ) (H : Fin 4 → Small m) : Fin 3 → Small m :=
  ![H 1,H 2,(Real.sqrt 3)⁻¹ • H 3]

theorem imaginary_rescale (m : ℕ) (H : Small m) :
    lift m (basis 2) ((Real.sqrt 3)⁻¹ • H) = lift m imagRot H := by
  have hn : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  ext p q
  simp only [lift_apply,basis_scaled,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  field_simp [hn]

theorem slice_coefficients_star (m : ℕ) (H : Fin 4 → Small m)
    (hH : ∀ i, (H i)ᴴ = H i) (i : Fin 3) :
    (sliceCoefficients m H i)ᴴ = sliceCoefficients m H i := by
  fin_cases i <;> simp [sliceCoefficients,conjTranspose_smul,hH]

theorem generator_eq (m : ℕ) (H : Fin 4 → Small m) :
    LowerGauge.generator m H = lift m (inputX 3) (H 0) + transverse m (sliceCoefficients m H) := by
  simp only [transverse,Fin.sum_univ_three]
  change lift m (inputX 3) (H 0) +
      (lift m (rot 0 1) (H 1) + lift m (rot 0 2) (H 2) + lift m imagRot (H 3)) =
      lift m (inputX 3) (H 0) +
        (lift m (rot 0 1) (H 1) + lift m (rot 0 2) (H 2) +
          lift m (basis 2) ((Real.sqrt 3)⁻¹ • H 3))
  rw [imaginary_rescale]

theorem slice_variation (m : ℕ) (H : Fin 4 → Small m) (hH : ∀ i, (H i)ᴴ = H i) :
    variation m (LowerGauge.generator m H) =
      variation m (transverse m (sliceCoefficients m H)) := by
  rw [generator_eq,map_add,flat_zero m _ (hH 0),zero_add]

theorem slice_norm_bound (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ H : Fin 4 → Small m,
    (∀ i, (H i)ᴴ = H i) →
    ‖transverse m (sliceCoefficients m H)‖ ≤ K * ‖variation m (LowerGauge.generator m H)‖ := by
  refine ⟨‖reconstruct m‖ + 1,by positivity,?_⟩
  intro H hH
  rw [slice_variation m H hH]
  have hn := norm_transverse m (sliceCoefficients m H) (slice_coefficients_star m H hH)
  nlinarith [norm_nonneg (variation m (transverse m (sliceCoefficients m H)))]
end Proof.LowerTransverse
