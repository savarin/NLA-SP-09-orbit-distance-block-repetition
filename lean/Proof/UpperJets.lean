/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperInputs

/-! Algebra and norm bounds for fourth-order matrix jets with no linear term. -/

@[expose] public section

namespace Proof.UpperJets

open Matrix Filter Asymptotics UpperExpansion
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def jet (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ) (t : ℝ) := A₀ + path A₂ A₃ A₄ t

omit [Fintype ι] [DecidableEq ι] in
theorem jet_tendsto (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ) :
    Tendsto (jet A₀ A₂ A₃ A₄) (𝓝 0) (𝓝 A₀) := by
  have h : Continuous (jet A₀ A₂ A₃ A₄) := by unfold jet path; fun_prop
  simpa [jet, path] using h.tendsto 0

omit [DecidableEq ι] in
theorem jet_mul_identity (A₀ A₂ A₃ A₄ B₀ B₂ B₃ B₄ : Matrix ι ι ℂ) (t : ℝ) :
    jet A₀ A₂ A₃ A₄ t * jet B₀ B₂ B₃ B₄ t -
      jet (A₀ * B₀) (A₀ * B₂ + A₂ * B₀) (A₀ * B₃ + A₃ * B₀)
        (A₀ * B₄ + A₂ * B₂ + A₄ * B₀) t =
      t ^ 5 • (A₂ * B₃ + A₃ * B₂) + t ^ 6 • (A₂ * B₄ + A₃ * B₃ + A₄ * B₂) +
      t ^ 7 • (A₃ * B₄ + A₄ * B₃) + t ^ 8 • (A₄ * B₄) := by
  simp only [jet, path, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

theorem jet_mul_error (A₀ A₂ A₃ A₄ B₀ B₂ B₃ B₄ : Matrix ι ι ℂ) :
    (fun t => jet A₀ A₂ A₃ A₄ t * jet B₀ B₂ B₃ B₄ t -
      jet (A₀ * B₀) (A₀ * B₂ + A₂ * B₀) (A₀ * B₃ + A₃ * B₀)
        (A₀ * B₄ + A₂ * B₂ + A₄ * B₀) t) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  simp_rw [jet_mul_identity]
  exact (((monomial_order 5 5 le_rfl (A₂ * B₃ + A₃ * B₂)).add
    (monomial_order 5 6 (by decide) (A₂ * B₄ + A₃ * B₃ + A₄ * B₂))).add
    (monomial_order 5 7 (by decide) (A₃ * B₄ + A₄ * B₃))).add
    (monomial_order 5 8 (by decide) (A₄ * B₄))

/-- Multiplication of approximate jets, with a bounded right factor. -/
theorem mul_error (f g : ℝ → Matrix ι ι ℂ)
    (A₀ A₂ A₃ A₄ B₀ B₂ B₃ B₄ : Matrix ι ι ℂ)
    (hf : (fun t => f t - jet A₀ A₂ A₃ A₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5))
    (hg : (fun t => g t - jet B₀ B₂ B₃ B₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5))
    (hgb : g =O[𝓝 0] (fun _ : ℝ => (1 : ℝ))) :
    (fun t => f t * g t -
      jet (A₀ * B₀) (A₀ * B₂ + A₂ * B₀) (A₀ * B₃ + A₃ * B₀)
        (A₀ * B₄ + A₂ * B₂ + A₄ * B₀) t) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  have hfb := (jet_tendsto A₀ A₂ A₃ A₄).isBigO_one ℝ
  have h1 : (fun t => (f t - jet A₀ A₂ A₃ A₄ t) * g t)
      =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
    simpa only [mul_one] using hf.mul hgb
  have h2 : (fun t => jet A₀ A₂ A₃ A₄ t * (g t - jet B₀ B₂ B₃ B₄ t))
      =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
    simpa only [one_mul] using hfb.mul hg
  have h3 := jet_mul_error A₀ A₂ A₃ A₄ B₀ B₂ B₃ B₄
  have he (t : ℝ) : f t * g t -
      jet (A₀ * B₀) (A₀ * B₂ + A₂ * B₀) (A₀ * B₃ + A₃ * B₀)
        (A₀ * B₄ + A₂ * B₂ + A₄ * B₀) t =
      ((f t - jet A₀ A₂ A₃ A₄ t) * g t +
        jet A₀ A₂ A₃ A₄ t * (g t - jet B₀ B₂ B₃ B₄ t)) +
        (jet A₀ A₂ A₃ A₄ t * jet B₀ B₂ B₃ B₄ t -
          jet (A₀ * B₀) (A₀ * B₂ + A₂ * B₀) (A₀ * B₃ + A₃ * B₀)
            (A₀ * B₄ + A₂ * B₂ + A₄ * B₀) t) := by noncomm_ring
  simp_rw [he]
  exact (h1.add h2).add h3

theorem jet_self_error (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ) :
    (fun t => jet A₀ A₂ A₃ A₄ t - jet A₀ A₂ A₃ A₄ t)
      =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  refine isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [] with t
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem jet_add (A₀ A₂ A₃ A₄ B₀ B₂ B₃ B₄ : Matrix ι ι ℂ) (t : ℝ) :
    jet A₀ A₂ A₃ A₄ t + jet B₀ B₂ B₃ B₄ t =
      jet (A₀ + B₀) (A₂ + B₂) (A₃ + B₃) (A₄ + B₄) t := by
  simp only [jet, path, smul_add]
  module

omit [Fintype ι] [DecidableEq ι] in
theorem jet_star (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ) (t : ℝ) :
    (jet A₀ A₂ A₃ A₄ t)ᴴ = jet A₀ᴴ A₂ᴴ A₃ᴴ A₄ᴴ t := by
  simp [jet, path]

theorem error_star (f : ℝ → Matrix ι ι ℂ) (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ)
    (hf : (fun t => f t - jet A₀ A₂ A₃ A₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5)) :
    (fun t => (f t)ᴴ - jet A₀ᴴ A₂ᴴ A₃ᴴ A₄ᴴ t) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  refine isBigO_iff.mpr ⟨C, hC.mono ?_⟩
  intro t ht
  rw [← jet_star, ← conjTranspose_sub, l2_opNorm_conjTranspose]
  exact ht

theorem bounded_of_error (f : ℝ → Matrix ι ι ℂ) (A₀ A₂ A₃ A₄ : Matrix ι ι ℂ)
    (hf : (fun t => f t - jet A₀ A₂ A₃ A₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5)) :
    f =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := by
  have hp : Tendsto (fun t : ℝ => t ^ 5) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 5).tendsto (0 : ℝ)
  have hb := hf.trans_tendsto_nhds ℝ hp
  have hj := (jet_tendsto A₀ A₂ A₃ A₄).isBigO_one ℝ
  simpa only [sub_add_cancel] using hb.add hj

/-- Coefficient cancellation produces the local upper bound from an approximate residual jet. -/
theorem upper_of_gram_coefficients (M : ℝ → Matrix ι ι ℂ)
    (D₀ D₂ D₃ D₄ N₀ N₂ N₃ N₄ : Matrix ι ι ℂ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hM : (fun t => M t - jet D₀ D₂ D₃ D₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5))
    (h0 : D₀ᴴ * D₀ + N₀ᴴ * N₀ = (γ : ℂ) • 1)
    (h2 : (D₀ᴴ * D₂ + D₂ᴴ * D₀) + (N₀ᴴ * N₂ + N₂ᴴ * N₀) = 0)
    (h3 : (D₀ᴴ * D₃ + D₃ᴴ * D₀) + (N₀ᴴ * N₃ + N₃ᴴ * N₀) = 0)
    (h4 : (D₀ᴴ * D₄ + D₂ᴴ * D₂ + D₄ᴴ * D₀) +
      (N₀ᴴ * N₄ + N₂ᴴ * N₂ + N₄ᴴ * N₀) = 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖M t‖ ^ 2 ≤ γ + C * t ^ 5 := by
  apply UpperNorm.eventual_upper_of_gram_error M (jet N₀ N₂ N₃ N₄) γ hγ
  have hm := mul_error (fun t => (M t)ᴴ) M D₀ᴴ D₂ᴴ D₃ᴴ D₄ᴴ D₀ D₂ D₃ D₄
    (error_star M D₀ D₂ D₃ D₄ hM) hM (bounded_of_error M D₀ D₂ D₃ D₄ hM)
  have hn := jet_mul_error N₀ᴴ N₂ᴴ N₃ᴴ N₄ᴴ N₀ N₂ N₃ N₄
  have hs := hm.add hn
  have he (t : ℝ) :
      jet (D₀ᴴ * D₀) (D₀ᴴ * D₂ + D₂ᴴ * D₀) (D₀ᴴ * D₃ + D₃ᴴ * D₀)
        (D₀ᴴ * D₄ + D₂ᴴ * D₂ + D₄ᴴ * D₀) t +
      jet (N₀ᴴ * N₀) (N₀ᴴ * N₂ + N₂ᴴ * N₀) (N₀ᴴ * N₃ + N₃ᴴ * N₀)
        (N₀ᴴ * N₄ + N₂ᴴ * N₂ + N₄ᴴ * N₀) t = (γ : ℂ) • 1 := by
    rw [jet_add, h0, h2, h3, h4]
    simp [jet, path]
  have he' (t : ℝ) :
      (M t)ᴴ * M t -
        jet (D₀ᴴ * D₀) (D₀ᴴ * D₂ + D₂ᴴ * D₀) (D₀ᴴ * D₃ + D₃ᴴ * D₀)
          (D₀ᴴ * D₄ + D₂ᴴ * D₂ + D₄ᴴ * D₀) t +
      (jet N₀ᴴ N₂ᴴ N₃ᴴ N₄ᴴ t * jet N₀ N₂ N₃ N₄ t -
        jet (N₀ᴴ * N₀) (N₀ᴴ * N₂ + N₂ᴴ * N₀) (N₀ᴴ * N₃ + N₃ᴴ * N₀)
          (N₀ᴴ * N₄ + N₂ᴴ * N₂ + N₄ᴴ * N₀) t) =
      (M t)ᴴ * M t + (jet N₀ N₂ N₃ N₄ t)ᴴ * jet N₀ N₂ N₃ N₄ t - (γ : ℂ) • 1 := by
    rw [sub_add_sub_comm, he, jet_star]
  simpa only [he'] using hs

omit [DecidableEq ι] in
theorem scaled_gram (c : ℝ) (hc : 0 ≤ c) (A B : Matrix ι ι ℂ) :
    (Real.sqrt c • A)ᴴ * (Real.sqrt c • B) = c • (Aᴴ * B) := by
  simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← pow_two, Real.sq_sqrt hc]

/-- The same Gram criterion with the fixed positive coefficient of the reference deficit. -/
theorem upper_of_weighted_gram_coefficients (M : ℝ → Matrix ι ι ℂ)
    (D₀ D₂ D₃ D₄ N₀ N₂ N₃ N₄ : Matrix ι ι ℂ) (γ c : ℝ) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hM : (fun t => M t - jet D₀ D₂ D₃ D₄ t) =O[𝓝 0] (fun t : ℝ => t ^ 5))
    (h0 : D₀ᴴ * D₀ + c • (N₀ᴴ * N₀) = (γ : ℂ) • 1)
    (h2 : (D₀ᴴ * D₂ + D₂ᴴ * D₀) + c • (N₀ᴴ * N₂ + N₂ᴴ * N₀) = 0)
    (h3 : (D₀ᴴ * D₃ + D₃ᴴ * D₀) + c • (N₀ᴴ * N₃ + N₃ᴴ * N₀) = 0)
    (h4 : (D₀ᴴ * D₄ + D₂ᴴ * D₂ + D₄ᴴ * D₀) +
      c • (N₀ᴴ * N₄ + N₂ᴴ * N₂ + N₄ᴴ * N₀) = 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖M t‖ ^ 2 ≤ γ + C * t ^ 5 := by
  apply upper_of_gram_coefficients M D₀ D₂ D₃ D₄
    (Real.sqrt c • N₀) (Real.sqrt c • N₂) (Real.sqrt c • N₃) (Real.sqrt c • N₄) γ hγ hM
  · simpa only [scaled_gram c hc] using h0
  · simpa only [scaled_gram c hc, ← smul_add] using h2
  · simpa only [scaled_gram c hc, ← smul_add] using h3
  · simpa only [scaled_gram c hc, ← smul_add] using h4

end Proof.UpperJets
