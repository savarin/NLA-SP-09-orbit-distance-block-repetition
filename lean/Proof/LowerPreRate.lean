/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSchurFamily
/-! Transverse estimates inferred from the actual competitors, before a quadratic rate. -/
@[expose] public section
namespace Proof.LowerPreRate
open Matrix Filter Asymptotics LowerTangent LowerTransverse LowerSchurFamily LowerPhi LowerWeighted
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable def S (H : Fin 4 → Small 6) : Big 6 :=
  LowerTransverse.transverse 6 (sliceCoefficients 6 H)

theorem variation_domination : ∃ K : ℝ, 0 < K ∧ ∀ (X A : Big 6),
    Xᴴ = -X → variation 6 X ≤ A → ‖variation 6 X‖ ≤ K * ‖A‖ := by
  obtain ⟨K,hk,hbound⟩ := one_sided
  refine ⟨K,hk,?_⟩
  intro X A hx hb
  have hd : (A - variation 6 X)ᴴ = A - variation 6 X :=
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hb)).isHermitian.eq
  have ha : IsSelfAdjoint A := by
    change Aᴴ = A
    have hh := congrArg (fun B : Big 6 => B + variation 6 X) hd
    simpa only [conjTranspose_sub,variation_star,sub_add_cancel] using hh
  exact hbound (variation 6 X) ‖A‖ (variation_star X) (variation_supported X)
    (psi_variation_zero X hx) (norm_nonneg _)
    (hb.trans (IsSelfAdjoint.le_algebraMap_norm_self A ha))

variable {α : Type*}
theorem S_tendsto (l : Filter α) (H : Fin 4 → α → Small 6)
    (ht : Tendsto (H 0) l (𝓝 0))
    (hx : Tendsto (fun a => LowerGauge.generator 6 (fun i => H i a)) l (𝓝 0)) :
    Tendsto (fun a => S (fun i => H i a)) l (𝓝 0) := by
  have hf : Tendsto (fun a => lift 6 (UpperGeometry.inputX 3) (H 0 a)) l (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using
      (lift 6 (UpperGeometry.inputX 3)).continuous.continuousAt.tendsto.comp ht
  have he (a : α) : S (fun i => H i a) = LowerGauge.generator 6 (fun i => H i a) -
      lift 6 (UpperGeometry.inputX 3) (H 0 a) := by
    rw [generator_eq]
    unfold S
    abel
  simp_rw [he]
  simpa only [sub_zero] using hx.sub hf

theorem transverse_coarse (l : Filter α) (C₀ : ℝ) (t : α → ℝ)
    (ht : Tendsto t l (𝓝 0)) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j) (H : Fin 4 → α → Small 6)
    (hh : ∀ i a, (H i a)ᴴ = H i a)
    (hx : Tendsto (fun a => LowerGauge.generator 6 (fun i => H i a)) l (𝓝 0))
    (hb : ∀ᶠ a in l, ‖LowerBridge.residual (t a) (fun j => Y j a)
      (LowerGauge.generator 6 (fun i => H i a))‖ ^ 2 ≤ 27 / 13 + C₀ * t a ^ 5) :
    (fun a => S (fun i => H i a)) =O[l]
      (fun a => coarse (t a) (LowerGauge.generator 6 (fun i => H i a))) := by
  obtain ⟨K,hk,hvar⟩ := variation_domination
  obtain ⟨L,hl,htrans⟩ := slice_norm_bound 6
  have hdom : (fun a => S (fun i => H i a)) =O[l]
      (fun a => upper C₀ (t a) (fun j => Y j a) (LowerGauge.generator 6 (fun i => H i a))) := by
    refine isBigO_iff.mpr ⟨L * K,?_⟩
    filter_upwards [hb] with a ha
    have hsk := LowerGauge.generator_skew 6 (fun i => H i a) (fun i => hh i a)
    calc ‖S (fun i => H i a)‖ ≤ L * ‖variation 6 (LowerGauge.generator 6 (fun i => H i a))‖ :=
           htrans _ (fun i => hh i a)
         _ ≤ L * (K * ‖upper C₀ (t a) (fun j => Y j a)
             (LowerGauge.generator 6 (fun i => H i a))‖) :=
           mul_le_mul_of_nonneg_left (hvar _ _ hsk (necessary _ _ _ _ ha)) hl.le
         _ = _ := by ring
  exact hdom.trans (upper_order l C₀ t ht Y hy _ hx)

theorem generator_norm_order (l : Filter α) (H : Fin 4 → α → Small 6) :
    (fun a => LowerGauge.generator 6 (fun i => H i a)) =O[l]
      (fun a => ‖H 0 a‖ + ‖S (fun i => H i a)‖) := by
  let c : ℝ := ‖lift 6 (UpperGeometry.inputX 3)‖
  refine isBigO_iff.mpr ⟨c + 1,Eventually.of_forall ?_⟩
  intro a
  simp only [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have he : LowerGauge.generator 6 (fun i => H i a) =
      lift 6 (UpperGeometry.inputX 3) (H 0 a) + S (fun i => H i a) := generator_eq 6 _
  rw [he]
  calc ‖lift 6 (UpperGeometry.inputX 3) (H 0 a) + S (fun i => H i a)‖ ≤
      ‖lift 6 (UpperGeometry.inputX 3) (H 0 a)‖ + ‖S (fun i => H i a)‖ := norm_add_le _ _
       _ ≤ c * ‖H 0 a‖ + ‖S (fun i => H i a)‖ :=
         add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
       _ ≤ _ := by
         have hc : 0 ≤ c := norm_nonneg _
         nlinarith [norm_nonneg (H 0 a),norm_nonneg (S (fun i => H i a)),
           mul_nonneg hc (norm_nonneg (S (fun i => H i a)))]

theorem sum_square_dom (l : Filter α) (f g : α → ℝ) :
    (fun a => (f a + g a) ^ 2) =O[l] (fun a => f a ^ 2 + g a ^ 2) := by
  refine isBigO_iff.mpr ⟨2,Eventually.of_forall ?_⟩
  intro a
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith [sq_nonneg (f a - g a)]

theorem transverse_order (l : Filter α) (C₀ : ℝ) (t : α → ℝ)
    (ht : Tendsto t l (𝓝 0)) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j) (H : Fin 4 → α → Small 6)
    (hh : ∀ i a, (H i a)ᴴ = H i a) (hT : Tendsto (H 0) l (𝓝 0))
    (hx : Tendsto (fun a => LowerGauge.generator 6 (fun i => H i a)) l (𝓝 0))
    (hb : ∀ᶠ a in l, ‖LowerBridge.residual (t a) (fun j => Y j a)
      (LowerGauge.generator 6 (fun i => H i a))‖ ^ 2 ≤ 27 / 13 + C₀ * t a ^ 5) :
    (fun a => S (fun i => H i a)) =O[l] (fun a => t a ^ 2 + ‖H 0 a‖ ^ 2) := by
  let r : α → ℝ := fun a => ‖H 0 a‖
  let s : α → ℝ := fun a => ‖S (fun i => H i a)‖
  let g : α → ℝ := fun a => t a ^ 2 + r a ^ 2 + s a ^ 2
  have hg (a : α) : 0 ≤ g a := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hx2 : (fun a => ‖LowerGauge.generator 6 (fun i => H i a)‖ ^ 2) =O[l]
      (fun a => r a ^ 2 + s a ^ 2) :=
    ((generator_norm_order l H).norm_left.pow 2).trans (sum_square_dom l r s)
  have ht2 : (fun a => t a ^ 2) =O[l] g := by
    refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
    intro a
    simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (t a)),abs_of_nonneg (hg a)]
    dsimp only [g]
    nlinarith [sq_nonneg (r a),sq_nonneg (s a)]
  have hrs : (fun a => r a ^ 2 + s a ^ 2) =O[l] g := by
    refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
    intro a
    simp only [one_mul,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (sq_nonneg (r a)) (sq_nonneg (s a))),abs_of_nonneg (hg a)]
    dsimp only [g]
    nlinarith [sq_nonneg (t a)]
  have hc := transverse_coarse l C₀ t ht Y hy H hh hx hb
  have hsg : (fun a => S (fun i => H i a)) =O[l] g := hc.trans (ht2.add (hx2.trans hrs))
  obtain ⟨D,hD⟩ := isBigO_iff.mp hsg
  apply LowerRate.absorb_linear l (fun a => S (fun i => H i a))
    (fun a => t a ^ 2 + ‖H 0 a‖ ^ 2) D (S_tendsto l H hT hx)
    (Eventually.of_forall (fun a => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  filter_upwards [hD] with a ha
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hg a),g,r,s] using ha
end Proof.LowerPreRate
