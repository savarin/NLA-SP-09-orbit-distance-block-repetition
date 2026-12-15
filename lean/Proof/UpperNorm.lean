/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperGeometry

/-! A Gram remainder controls the squared operator norm, including on an empty index set. -/

@[expose] public section

namespace Proof.UpperNorm

open Matrix Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_sq_le_gram_error (M N : Matrix ι ι ℂ) (γ : ℝ) (hγ : 0 ≤ γ) :
    ‖M‖ ^ 2 ≤ γ + ‖Mᴴ * M + Nᴴ * N - (γ : ℂ) • 1‖ := by
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := norm_le_one_of_unitary 1 (by simp)
  have hM := (posSemidef_conjTranspose_mul_self M).nonneg
  have hN := (posSemidef_conjTranspose_mul_self N).nonneg
  calc
    ‖M‖ ^ 2 = ‖Mᴴ * M‖ := by
      simpa only [pow_two] using (l2_opNorm_conjTranspose_mul_self M).symm
    _ ≤ ‖Mᴴ * M + Nᴴ * N‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (le_add_of_nonneg_right hN) hM
    _ = ‖(γ : ℂ) • 1 + (Mᴴ * M + Nᴴ * N - (γ : ℂ) • 1)‖ := by
      congr 1
      module
    _ ≤ ‖(γ : ℂ) • (1 : Matrix ι ι ℂ)‖ + ‖Mᴴ * M + Nᴴ * N - (γ : ℂ) • 1‖ :=
      norm_add_le _ _
    _ ≤ γ + ‖Mᴴ * M + Nᴴ * N - (γ : ℂ) • 1‖ := by
      rw [norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
      nlinarith

/-- The order-five Gram remainder gives the paper's local squared-norm upper bound. -/
theorem eventual_upper_of_gram_error (M N : ℝ → Matrix ι ι ℂ) (γ : ℝ) (hγ : 0 ≤ γ)
    (herr : (fun t => (M t)ᴴ * M t + (N t)ᴴ * N t - (γ : ℂ) • 1)
      =O[𝓝 0] (fun t : ℝ => t ^ 5)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖M t‖ ^ 2 ≤ γ + C * t ^ 5 := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp herr
  refine ⟨C, ?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hpos
  have hb : ‖(M t)ᴴ * M t + (N t)ᴴ * N t - (γ : ℂ) • 1‖ ≤ C * t ^ 5 := by
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos hpos] using ht
  exact (norm_sq_le_gram_error (M t) (N t) γ hγ).trans (add_le_add le_rfl hb)

end Proof.UpperNorm
