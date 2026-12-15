/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerLimit
/-! Compactness reduction for paper Section 6, with attained competitors retained. -/

@[expose] public section
namespace Proof.LowerCompactness
open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
abbrev Mat := LowerLimit.Mat

theorem pairA_continuous : Continuous pairA := by
  unfold pairA diagA entryA fPert
  fun_prop

theorem pairB_continuous : Continuous pairB := by
  unfold pairB diagB entryB fPert
  fun_prop

/-- Failure of the eventual lower bound gives a convergent sequence of actual minimizers. -/
theorem countersequence (C : ℝ)
    (h : ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      27 / 13 + C * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2) :
    ∃ (t : ℕ → ℝ) (U : ℕ → Mat) (U₀ : Mat),
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, (U n)ᴴ * U n = 1) ∧ Tendsto U atTop (𝓝 U₀) ∧
      (∀ n, ‖pairA (t n) - (U n)ᴴ * pairB (t n) * U n‖ =
        orbitDist (pairA (t n)) (pairB (t n))) ∧
      (∀ n, ‖pairA (t n) - (U n)ᴴ * pairB (t n) * U n‖ ^ 2 ≤ 27 / 13 + C * t n ^ 5) ∧
      U₀ᴴ * U₀ = 1 ∧ ‖pairA 0 - U₀ᴴ * pairB 0 * U₀‖ ^ 2 ≤ 27 / 13 := by
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      t > 0 ∧ orbitDist (pairA t) (pairB t) ^ 2 ≤ 27 / 13 + C * t ^ 5 := by
    have hn : ∃ᶠ t in 𝓝[>] (0 : ℝ),
        orbitDist (pairA t) (pairB t) ^ 2 ≤ 27 / 13 + C * t ^ 5 := by
      simpa only [Filter.Frequently, not_le] using h
    exact hn.and_eventually self_mem_nhdsWithin |>.mono fun _ ht => ⟨ht.2, ht.1⟩
  obtain ⟨t, ht, htb⟩ := exists_seq_forall_of_frequently hf
  choose U hU hmin using fun n => orbitDist_attained (pairA (t n)) (pairB (t n))
  obtain ⟨U₀, hU₀, φ, hφ, hlim⟩ := isCompact_unitaries.tendsto_subseq hU
  have ht0 : Tendsto (t ∘ φ) atTop (𝓝 (0 : ℝ)) :=
    (ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have hb : ∀ n, ‖pairA (t (φ n)) - (U (φ n))ᴴ * pairB (t (φ n)) * U (φ n)‖ ^ 2 ≤
      27 / 13 + C * t (φ n) ^ 5 := by
    intro n
    rw [hmin]
    exact (htb _).2
  refine ⟨t ∘ φ, U ∘ φ, U₀, (fun n => (htb _).1), ht0,
    (fun n => hU _), hlim, (fun n => hmin _), hb, ?_⟩
  exact LowerLimit.near_optimizer_limit pairA pairB C (t ∘ φ) (U ∘ φ) U₀
    pairA_continuous.continuousAt pairB_continuous.continuousAt ht0
    (fun n => hU _) hlim (Eventually.of_forall hb)

noncomputable def referenceEquiv : (Fin 6 × Fin 3) ≃ Fin 18 :=
  (Equiv.prodComm (Fin 6) (Fin 3)).trans finProdFinEquiv

noncomputable def referencePermutation : Matrix (Fin 6 × Fin 3) (Fin 18) ℂ :=
  UpperAssembly.permutation referenceEquiv

theorem pairA_zero_reindex :
    referencePermutation * pairA 0 * referencePermutationᴴ = blockRepeat 6 refA := by
  rw [referencePermutation, UpperAssembly.permutation_conjugation]
  have hz (a : Fin 3) : (![0, 0, 0] : Fin 3 → ℂ) a = 0 := by fin_cases a <;> rfl
  ext p q
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2
  · have hpq : p = q := Prod.ext h₁ h₂
    subst q
    simpa [Matrix.submatrix_apply, pairA, diagA, entryA, fPert, referenceEquiv,
      refA, blockRepeat] using hz p.2
  · have hpq : p ≠ q := fun h => h₂ (congrArg Prod.snd h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairA, Matrix.diagonal_apply, he, refA, blockRepeat, h₁, h₂]
  · have hpq : p ≠ q := fun h => h₁ (congrArg Prod.fst h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairA, Matrix.diagonal_apply, he, refA, blockRepeat, h₁]
  · have hpq : p ≠ q := fun h => h₁ (congrArg Prod.fst h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairA, Matrix.diagonal_apply, he, refA, blockRepeat, h₁]

theorem pairB_zero_reindex :
    referencePermutation * pairB 0 * referencePermutationᴴ = blockRepeat 6 (-refA) := by
  rw [referencePermutation, UpperAssembly.permutation_conjugation]
  have hz (a : Fin 3) : (![0, 0, 0] : Fin 3 → ℂ) a = 0 := by fin_cases a <;> rfl
  ext p q
  by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2
  · have hpq : p = q := Prod.ext h₁ h₂
    subst q
    simpa [Matrix.submatrix_apply, pairB, diagB, entryB, fPert, referenceEquiv,
      refA, blockRepeat] using hz p.2
  · have hpq : p ≠ q := fun h => h₂ (congrArg Prod.snd h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairB, Matrix.diagonal_apply, he, refA, blockRepeat, h₁, h₂]
  · have hpq : p ≠ q := fun h => h₁ (congrArg Prod.fst h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairB, Matrix.diagonal_apply, he, refA, blockRepeat, h₁]
  · have hpq : p ≠ q := fun h => h₁ (congrArg Prod.fst h)
    have he : referenceEquiv p ≠ referenceEquiv q := referenceEquiv.injective.ne hpq
    simp [Matrix.submatrix_apply, pairB, Matrix.diagonal_apply, he, refA, blockRepeat, h₁]


theorem norm_conjugate_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (P : Matrix I J ℂ) (hP : Pᴴ * P = 1)
    (A : Matrix J J ℂ) : ‖P * A * Pᴴ‖ ≤ ‖A‖ := by
  have hp : ‖P‖ ≤ 1 := norm_le_one_of_unitary P hP
  have hs : ‖Pᴴ‖ ≤ 1 := by simpa only [l2_opNorm_conjTranspose] using hp
  calc ‖P * A * Pᴴ‖ ≤ ‖P * A‖ * ‖Pᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖P‖ * ‖A‖ * ‖Pᴴ‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

theorem reference_unitary (U : Mat) (hU : Uᴴ * U = 1) :
    (referencePermutation * U * referencePermutationᴴ)ᴴ *
      (referencePermutation * U * referencePermutationᴴ) = 1 := by
  have hP := UpperAssembly.permutation_left referenceEquiv
  have hQ := UpperAssembly.permutation_right referenceEquiv
  change referencePermutationᴴ * referencePermutation = 1 at hP
  change referencePermutation * referencePermutationᴴ = 1 at hQ
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc referencePermutationᴴ referencePermutation, hP, Matrix.one_mul,
    ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, hQ]

theorem reference_residual (U : Mat) :
    blockRepeat 6 refA - (referencePermutation * U * referencePermutationᴴ)ᴴ *
      blockRepeat 6 (-refA) * (referencePermutation * U * referencePermutationᴴ) =
    referencePermutation * (pairA 0 - Uᴴ * pairB 0 * U) * referencePermutationᴴ := by
  have hP := UpperAssembly.permutation_left referenceEquiv
  change referencePermutationᴴ * referencePermutation = 1 at hP
  rw [← pairA_zero_reindex, ← pairB_zero_reindex]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.sub_mul]
  rw [← Matrix.mul_assoc referencePermutationᴴ referencePermutation, hP, Matrix.one_mul]
  rw [← Matrix.mul_assoc referencePermutationᴴ referencePermutation, hP, Matrix.one_mul]

theorem limit_factorization (U₀ : Mat) (hU : U₀ᴴ * U₀ = 1)
    (hopt : ‖pairA 0 - U₀ᴴ * pairB 0 * U₀‖ ^ 2 ≤ 27 / 13) :
    ∃ V W : Matrix (Fin 6 × Fin 3) (Fin 6 × Fin 3) ℂ,
      Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      (∀ p q : Fin 6 × Fin 3, p.2 ≠ q.2 → V p q = 0) ∧
      (∀ p q : Fin 6 × Fin 3, p.2 ≠ q.2 → W p q = 0) ∧
      referencePermutation * U₀ * referencePermutationᴴ = V * blockRepeat 6 refR * W := by
  apply rigidity_optimizers 6 _ (reference_unitary U₀ hU)
  rw [reference_residual]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_conjugate_le referencePermutation
    (UpperAssembly.permutation_left referenceEquiv) _) 2).trans hopt

end Proof.LowerCompactness
