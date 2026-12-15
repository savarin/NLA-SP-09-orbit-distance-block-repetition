/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperWitness

/-! Taylor expansion of the paper's conjugated residual, in operator norm. -/

@[expose] public section

namespace Proof.UpperResidual

open Matrix Filter Asymptotics UpperExpansion UpperJets
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def residual (A₀ C₀ L₂ L₃ L₄ N₂ N₃ N₄ X₂ X₃ X₄ : Matrix ι ι ℂ) (t : ℝ) :=
  jet A₀ L₂ L₃ L₄ t + NormedSpace.exp (path X₂ X₃ X₄ t) *
    jet C₀ N₂ N₃ N₄ t * NormedSpace.exp (-path X₂ X₃ X₄ t)

/-- The fourth-order residual expansion, with the actual exponential remainder. -/
theorem residual_error (A₀ C₀ L₂ L₃ L₄ N₂ N₃ N₄ X₂ X₃ X₄ : Matrix ι ι ℂ) :
    (fun t => residual A₀ C₀ L₂ L₃ L₄ N₂ N₃ N₄ X₂ X₃ X₄ t -
      jet (A₀ + C₀) (L₂ + N₂ + (X₂ * C₀ - C₀ * X₂))
        (L₃ + N₃ + (X₃ * C₀ - C₀ * X₃))
        (L₄ + N₄ + (X₄ * C₀ - C₀ * X₄) + (X₂ * N₂ - N₂ * X₂) +
          (1 / 2 : ℝ) • (X₂ * (X₂ * C₀ - C₀ * X₂) -
            (X₂ * C₀ - C₀ * X₂) * X₂)) t)
      =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  have hplus := exp_path_error X₂ X₃ X₄
  have hminus := exp_path_error (-X₂) (-X₃) (-X₄)
  have hneg (t : ℝ) : path (-X₂) (-X₃) (-X₄) t = -path X₂ X₃ X₄ t := by
    simp only [path, smul_neg]
    module
  simp only [hneg, neg_sq] at hminus
  have hfirst := mul_error (fun t => NormedSpace.exp (path X₂ X₃ X₄ t))
    (jet C₀ N₂ N₃ N₄) 1 X₂ X₃ (X₄ + (1 / 2 : ℝ) • X₂ ^ 2) C₀ N₂ N₃ N₄
    hplus (jet_self_error C₀ N₂ N₃ N₄) ((jet_tendsto C₀ N₂ N₃ N₄).isBigO_one ℝ)
  simp only [Matrix.one_mul] at hfirst
  have hmb := bounded_of_error (fun t => NormedSpace.exp (-path X₂ X₃ X₄ t))
    1 (-X₂) (-X₃) (-X₄ + (1 / 2 : ℝ) • X₂ ^ 2) hminus
  have hfull := mul_error
    (fun t => NormedSpace.exp (path X₂ X₃ X₄ t) * jet C₀ N₂ N₃ N₄ t)
    (fun t => NormedSpace.exp (-path X₂ X₃ X₄ t))
    C₀ (N₂ + X₂ * C₀) (N₃ + X₃ * C₀)
    (N₄ + X₂ * N₂ + (X₄ + (1 / 2 : ℝ) • X₂ ^ 2) * C₀)
    1 (-X₂) (-X₃) (-X₄ + (1 / 2 : ℝ) • X₂ ^ 2) hfirst hminus hmb
  have he2 : C₀ * -X₂ + (N₂ + X₂ * C₀) = N₂ + (X₂ * C₀ - C₀ * X₂) := by
    noncomm_ring
  have he3 : C₀ * -X₃ + (N₃ + X₃ * C₀) = N₃ + (X₃ * C₀ - C₀ * X₃) := by
    noncomm_ring
  have he4 : C₀ * (-X₄ + (1 / 2 : ℝ) • X₂ ^ 2) + (N₂ + X₂ * C₀) * -X₂ +
      (N₄ + X₂ * N₂ + (X₄ + (1 / 2 : ℝ) • X₂ ^ 2) * C₀) =
      N₄ + (X₄ * C₀ - C₀ * X₄) + (X₂ * N₂ - N₂ * X₂) +
        (1 / 2 : ℝ) • (X₂ * (X₂ * C₀ - C₀ * X₂) -
          (X₂ * C₀ - C₀ * X₂) * X₂) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, pow_two, Matrix.mul_assoc]
    module
  simp only [Matrix.mul_one, he2, he3, he4] at hfull
  have he (t : ℝ) : residual A₀ C₀ L₂ L₃ L₄ N₂ N₃ N₄ X₂ X₃ X₄ t -
      jet (A₀ + C₀) (L₂ + N₂ + (X₂ * C₀ - C₀ * X₂))
        (L₃ + N₃ + (X₃ * C₀ - C₀ * X₃))
        (L₄ + N₄ + (X₄ * C₀ - C₀ * X₄) + (X₂ * N₂ - N₂ * X₂) +
          (1 / 2 : ℝ) • (X₂ * (X₂ * C₀ - C₀ * X₂) -
            (X₂ * C₀ - C₀ * X₂) * X₂)) t =
      NormedSpace.exp (path X₂ X₃ X₄ t) * jet C₀ N₂ N₃ N₄ t *
        NormedSpace.exp (-path X₂ X₃ X₄ t) -
      jet C₀ (N₂ + (X₂ * C₀ - C₀ * X₂)) (N₃ + (X₃ * C₀ - C₀ * X₃))
        (N₄ + (X₄ * C₀ - C₀ * X₄) + (X₂ * N₂ - N₂ * X₂) +
          (1 / 2 : ℝ) • (X₂ * (X₂ * C₀ - C₀ * X₂) -
            (X₂ * C₀ - C₀ * X₂) * X₂)) t := by
    simp only [residual, jet, path, smul_add]
    module
  simp_rw [he]
  exact hfull

end Proof.UpperResidual
