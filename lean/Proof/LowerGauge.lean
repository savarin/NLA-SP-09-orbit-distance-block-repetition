/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSliceIFT
/-! The paper's gauge-fixed exponential slice at the repeated reflection. -/
@[expose] public section
namespace Proof.LowerGauge
open Matrix Filter LowerTangent UpperGeometry
open scoped Topology Matrix.Norms.L2Operator

theorem repeatedR_star (m : ℕ) : (blockRepeat m refR)ᴴ = blockRepeat m refR := by
  rw [blockRepeat_conjTranspose, refR_star]
theorem repeatedR_square (m : ℕ) : blockRepeat m refR * blockRepeat m refR = 1 := by
  have hr : refR * refR = 1 := by simpa only [refR_star] using refR_unitary
  rw [blockRepeat_mul, hr, blockRepeat_one]
theorem repeatedR_unitary (m : ℕ) : (blockRepeat m refR)ᴴ * blockRepeat m refR = 1 := by
  rw [repeatedR_star, repeatedR_square]

theorem right_exp_reflection (m : ℕ) (Z : Big m) :
    NormedSpace.exp (outerRight m Z) * blockRepeat m refR =
    blockRepeat m refR * NormedSpace.exp (rawRight m Z) := by
  let : NormedAlgebra ℚ (Big m) := .restrictScalars ℚ ℂ _
  have hs : SemiconjBy (blockRepeat m refR) (rawRight m Z) (outerRight m Z) := by
    change _ = _
    rw [outerRight_eq, Matrix.mul_assoc (blockRepeat m refR * rawRight m Z),
      repeatedR_square, Matrix.mul_one]
  exact hs.exp_right.eq.symm

noncomputable def coefficients (m : ℕ) : Fin 4 → (Big m →L[ℝ] Small m) :=
  ![flatCoefficient m, transverse01 m, transverse02 m, transverseI m]
noncomputable def generator (m : ℕ) (H : Fin 4 → Small m) : Big m :=
  lift m (inputX 3) (H 0) +
    (lift m (rot 0 1) (H 1) + lift m (rot 0 2) (H 2) + lift m imagRot (H 3))

theorem middle_eq_generator (m : ℕ) (Z : Big m) :
    middle m Z = generator m (fun i => coefficients m i Z) := rfl

theorem coefficients_star (m : ℕ) (Z : Big m) (i : Fin 4) :
    (coefficients m i Z)ᴴ = coefficients m i Z := by
  fin_cases i
  · exact flatCoefficient_star m Z
  · exact transverse01_star m Z
  · exact transverse02_star m Z
  · exact transverseI_star m Z

/-- The local slice at R, with all four Hermitian parameters tending to zero, at no assumed rate. -/
theorem slice_at_reflection (m : ℕ) (U : ℕ → Big m)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hlim : Tendsto U atTop (𝓝 (blockRepeat m refR))) :
    ∃ (V W : ℕ → Big m) (H : Fin 4 → ℕ → Small m),
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧
      (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ n, (V n)ᴴ * V n = 1 ∧ (W n)ᴴ * W n = 1 ∧
        BlockDiagonal m (V n) ∧ BlockDiagonal m (W n)) ∧
      ∀ᶠ n in atTop, U n = V n * NormedSpace.exp (generator m (fun i => H i n)) *
        blockRepeat m refR * W n := by
  have hq (n : ℕ) : (U n * blockRepeat m refR)ᴴ * (U n * blockRepeat m refR) = 1 :=
    LowerSliceIFT.unitary_mul _ _ (hU n) (repeatedR_unitary m)
  have hl : Tendsto (fun n => U n * blockRepeat m refR) atTop (𝓝 1) := by
    simpa only [repeatedR_square] using hlim.mul_const (blockRepeat m refR)
  obtain ⟨Z, hz, hf⟩ := LowerSliceIFT.factor_coordinates (outerLeft m) (middle m) (outerRight m)
    (decomposition m) (outerLeft_star m) (fun X _ => middle_star m X)
    (fun X _ => outerRight_star m X) (fun n => U n * blockRepeat m refR) hq hl
  let Y : ℕ → Big m := fun n => LowerSliceIFT.skewProject (Z n)
  have hy : Tendsto Y atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using
      LowerSliceIFT.skewProject.continuous.continuousAt.tendsto.comp hz
  refine ⟨fun n => NormedSpace.exp (outerLeft m (Y n)),
    fun n => NormedSpace.exp (rawRight m (Y n)), fun i n => coefficients m i (Y n), ?_,
    (fun i n => coefficients_star m (Y n) i), ?_, ?_⟩
  · intro i
    simpa only [map_zero, Function.comp_def] using
      (coefficients m i).continuous.continuousAt.tendsto.comp hy
  · intro n
    exact ⟨UpperExpansion.exp_unitary _ (outerLeft_star m (Y n) (LowerSliceIFT.skewProject_skew _)),
      UpperExpansion.exp_unitary _ (rawRight_star m (Y n)),
      exp_blocks m _ (outerLeft_blocks m (Y n)), exp_blocks m _ (rawRight_blocks m (Y n))⟩
  · filter_upwards [hf] with n hn
    have he := congrArg (fun A : Big m => A * blockRepeat m refR) hn
    simp only [Matrix.mul_assoc, repeatedR_square, Matrix.mul_one,
      right_exp_reflection, middle_eq_generator] at he
    simpa only [Y, Matrix.mul_assoc] using he

theorem blockDiagonal_mul (m : ℕ) (A B : Big m) (hA : BlockDiagonal m A)
    (hB : BlockDiagonal m B) : BlockDiagonal m (A * B) := by
  intro p q hpq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hpr : p.2 = r.2
  · have hrq : r.2 ≠ q.2 := fun h => hpq (hpr.trans h)
    rw [hB r q hrq, mul_zero]
  · rw [hA p r hpr, zero_mul]

/-- Translate the slice by fixed block-diagonal optimizer factors. -/
theorem slice_at_optimizer (m : ℕ) (U : ℕ → Big m) (V₀ W₀ : Big m)
    (hV₀ : V₀ᴴ * V₀ = 1) (hW₀ : W₀ᴴ * W₀ = 1)
    (hbV : BlockDiagonal m V₀) (hbW : BlockDiagonal m W₀)
    (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hlim : Tendsto U atTop (𝓝 (V₀ * blockRepeat m refR * W₀))) :
    ∃ (V W : ℕ → Big m) (H : Fin 4 → ℕ → Small m),
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧
      (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ n, (V n)ᴴ * V n = 1 ∧ (W n)ᴴ * W n = 1 ∧
        BlockDiagonal m (V n) ∧ BlockDiagonal m (W n)) ∧
      ∀ᶠ n in atTop, U n = V n * NormedSpace.exp (generator m (fun i => H i n)) *
        blockRepeat m refR * W n := by
  have hv := RigidityProjections.unitary_other_side V₀ hV₀
  have hw := RigidityProjections.unitary_other_side W₀ hW₀
  let Q : ℕ → Big m := fun n => V₀ᴴ * U n * W₀ᴴ
  have hq (n : ℕ) : (Q n)ᴴ * Q n = 1 :=
    LowerSliceIFT.unitary_mul _ _ (LowerSliceIFT.unitary_mul _ _
      (by simpa only [conjTranspose_conjTranspose] using hv) (hU n))
      (by simpa only [conjTranspose_conjTranspose] using hw)
  have hl : Tendsto Q atTop (𝓝 (blockRepeat m refR)) := by
    have hh := (hlim.const_mul V₀ᴴ).mul_const W₀ᴴ
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ V₀, hV₀, Matrix.one_mul,
      hw, Matrix.mul_one, Function.comp_def, Q] using hh
  obtain ⟨V, W, H, ht, hh, hu, he⟩ := slice_at_reflection m Q hq hl
  refine ⟨fun n => V₀ * V n, fun n => W n * W₀, H, ht, hh, ?_, ?_⟩
  · intro n
    exact ⟨LowerSliceIFT.unitary_mul _ _ hV₀ (hu n).1,
      LowerSliceIFT.unitary_mul _ _ (hu n).2.1 hW₀,
      blockDiagonal_mul m _ _ hbV (hu n).2.2.1,
      blockDiagonal_mul m _ _ (hu n).2.2.2 hbW⟩
  · filter_upwards [he] with n hn
    calc U n = V₀ * Q n * W₀ := by
           simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ V₀ᴴ, hv,
             Matrix.one_mul, hW₀, Matrix.mul_one]
         _ = _ := by rw [hn]; simp only [Matrix.mul_assoc]


theorem generator_skew (m : ℕ) (H : Fin 4 → Small m) (hH : ∀ i, (H i)ᴴ = H i) :
    (generator m H)ᴴ = -generator m H :=
  skew_add _ _ (lift_skew m _ _ (inputX_star 3) (hH 0))
    (skew_add _ _ (skew_add _ _ (lift_skew m _ _ (rot_star 0 1) (hH 1))
      (lift_skew m _ _ (rot_star 0 2) (hH 2))) (lift_skew m _ _ imagRot_star (hH 3)))

theorem generator_continuous (m : ℕ) : Continuous (generator m) := by
  unfold generator
  fun_prop

theorem generator_tendsto_zero (m : ℕ) (H : Fin 4 → ℕ → Small m)
    (hH : ∀ i, Tendsto (H i) atTop (𝓝 0)) :
    Tendsto (fun n => generator m (fun i => H i n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n i => H i n) atTop (𝓝 (fun _ : Fin 4 => (0 : Small m))) :=
    tendsto_pi_nhds.mpr hH
  simpa only [generator, map_zero, add_zero, Function.comp_def] using
    (generator_continuous m).continuousAt.tendsto.comp ht

end Proof.LowerGauge
