/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGauge
/-! The actual compact countersequence in the paper's gauge-fixed coordinates. -/
@[expose] public section
namespace Proof.LowerSequence
open Matrix Filter LowerTangent
open scoped Topology Matrix.Norms.L2Operator
abbrev Mat := LowerLimit.Mat

/-- Every convergent near-optimal competitor sequence admits the paper's local slice. -/
theorem optimizer_slice (U : ℕ → Mat) (U₀ : Mat)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hlim : Tendsto U atTop (𝓝 U₀))
    (hU₀ : U₀ᴴ * U₀ = 1) (hopt : ‖pairA 0 - U₀ᴴ * pairB 0 * U₀‖ ^ 2 ≤ 27 / 13) :
    ∃ (V W : ℕ → Big 6) (H : Fin 4 → ℕ → Small 6),
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧
      (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ n, (V n)ᴴ * V n = 1 ∧ (W n)ᴴ * W n = 1 ∧
        BlockDiagonal 6 (V n) ∧ BlockDiagonal 6 (W n)) ∧
      ∀ᶠ n in atTop,
        LowerCompactness.referencePermutation * U n * LowerCompactness.referencePermutationᴴ =
          V n * NormedSpace.exp (LowerGauge.generator 6 (fun i => H i n)) *
            blockRepeat 6 refR * W n := by
  obtain ⟨V₀, W₀, hv, hw, hbv, hbw, hf⟩ := LowerCompactness.limit_factorization U₀ hU₀ hopt
  have ht : Tendsto (fun n => LowerCompactness.referencePermutation * U n *
      LowerCompactness.referencePermutationᴴ) atTop
      (𝓝 (V₀ * blockRepeat 6 refR * W₀)) := by
    rw [← hf]
    have hc : Continuous (fun A : Mat => LowerCompactness.referencePermutation * A *
        LowerCompactness.referencePermutationᴴ) := by
      simp only [LowerCompactness.referencePermutation, UpperAssembly.permutation_conjugation]
      fun_prop
    exact hc.continuousAt.tendsto.comp hlim
  exact LowerGauge.slice_at_optimizer 6 _ V₀ W₀ hv hw hbv hbw
    (fun n => LowerCompactness.reference_unitary (U n) (hU n)) ht

/-- Use the adjoint competitor so the residual agrees with paper equation (4.1). -/
theorem optimizer_adjoint_slice (U : ℕ → Mat) (U₀ : Mat)
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hlim : Tendsto U atTop (𝓝 U₀))
    (hU₀ : U₀ᴴ * U₀ = 1) (hopt : ‖pairA 0 - U₀ᴴ * pairB 0 * U₀‖ ^ 2 ≤ 27 / 13) :
    ∃ (V W : ℕ → Big 6) (H : Fin 4 → ℕ → Small 6),
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧
      (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ n, (V n)ᴴ * V n = 1 ∧ (W n)ᴴ * W n = 1 ∧
        BlockDiagonal 6 (V n) ∧ BlockDiagonal 6 (W n)) ∧
      ∀ᶠ n in atTop,
        (LowerCompactness.referencePermutation * U n * LowerCompactness.referencePermutationᴴ)ᴴ =
          V n * NormedSpace.exp (LowerGauge.generator 6 (fun i => H i n)) *
            blockRepeat 6 refR * W n := by
  obtain ⟨V₀, W₀, hv, hw, hbv, hbw, hf⟩ := LowerCompactness.limit_factorization U₀ hU₀ hopt
  have hc : Continuous (fun A : Mat => LowerCompactness.referencePermutation * A *
      LowerCompactness.referencePermutationᴴ) := by
    simp only [LowerCompactness.referencePermutation, UpperAssembly.permutation_conjugation]
    fun_prop
  have ht := (hc.continuousAt.tendsto.comp hlim).star
  rw [hf] at ht
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, LowerGauge.repeatedR_star,
    Matrix.mul_assoc] at ht
  have hbs (A : Big 6) (ha : BlockDiagonal 6 A) : BlockDiagonal 6 Aᴴ := by
    intro p q hpq
    simp only [conjTranspose_apply, ha q p (Ne.symm hpq), star_zero]
  apply LowerGauge.slice_at_optimizer 6 _ W₀ᴴ V₀ᴴ
    (by simpa only [conjTranspose_conjTranspose] using
      RigidityProjections.unitary_other_side W₀ hw)
    (by simpa only [conjTranspose_conjTranspose] using
      RigidityProjections.unitary_other_side V₀ hv)
    (hbs W₀ hbw) (hbs V₀ hbv) ?_ ?_
  · intro n
    have hu := RigidityProjections.unitary_other_side _
      (LowerCompactness.reference_unitary (U n) (hU n))
    simpa only [conjTranspose_conjTranspose] using hu
  · simpa only [Matrix.mul_assoc, Function.comp_def] using ht

/-- Failure of the bound supplies small, gauge-fixed coordinates at no imposed rate. -/
theorem countersequence_in_slice (C : ℝ)
    (h : ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      27 / 13 + C * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2) :
    ∃ (t : ℕ → ℝ) (U : ℕ → Mat) (U₀ : Mat)
      (V W : ℕ → Big 6) (H : Fin 4 → ℕ → Small 6),
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, (U n)ᴴ * U n = 1) ∧ Tendsto U atTop (𝓝 U₀) ∧
      (∀ n, ‖pairA (t n) - (U n)ᴴ * pairB (t n) * U n‖ ^ 2 ≤ 27 / 13 + C * t n ^ 5) ∧
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧
      (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ n, (V n)ᴴ * V n = 1 ∧ (W n)ᴴ * W n = 1 ∧
        BlockDiagonal 6 (V n) ∧ BlockDiagonal 6 (W n)) ∧
      Tendsto (fun n => LowerGauge.generator 6 (fun i => H i n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (LowerCompactness.referencePermutation * U n * LowerCompactness.referencePermutationᴴ)ᴴ =
          V n * NormedSpace.exp (LowerGauge.generator 6 (fun i => H i n)) *
            blockRepeat 6 refR * W n := by
  obtain ⟨t, U, U₀, hp, ht, hu, hl, _, hb, hu₀, ho⟩ := LowerCompactness.countersequence C h
  obtain ⟨V, W, H, hh, hs, hvw, hf⟩ := optimizer_adjoint_slice U U₀ hu hl hu₀ ho
  exact ⟨t, U, U₀, V, W, H, hp, ht, hu, hl, hb, hh, hs, hvw,
    LowerGauge.generator_tendsto_zero 6 H hh, hf⟩
end Proof.LowerSequence
