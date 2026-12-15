/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerNormalizedInputs
/-! The sharp order-five right side of the actual scalar necessary inequality. -/
@[expose] public section
namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerSchurFamily LowerFamilyJets LowerWeighted LowerPhi
open scoped Topology Matrix.Norms.L2Operator
variable {C₀ : ℝ}

theorem rhs_fifth (s : Competitor C₀) : s.rhs =O[atTop] (fun n => s.t n ^ 5) := by
  have hb := test_gram_bounded atTop s.t s.t_zero s.Y s.Y_orbit s.X s.X_zero
  have hl : (fun n => (C₀ * s.t n ^ 5) •
      ((test (s.t n) (fun j => s.Y j n) (s.X n))ᴴ *
        test (s.t n) (fun j => s.Y j n) (s.X n))) =O[atTop] (fun n => s.t n ^ 5) := by
    simpa only [smul_eq_mul,mul_one] using
      ((isBigO_refl (fun n => s.t n ^ 5) atTop).const_mul_left C₀).smul hb
  have hi : (fun _ : ℕ => (1 : Big 6)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Big 6)) atTop (𝓝 1)).isBigO_one ℝ
  have he := s.error_sixth.trans (power_dominated atTop s.t s.t_zero 6 5 (by decide))
  have hr : (fun n => algebraMap ℝ (Big 6)
      ‖error (s.t n) (fun j => s.Y j n) (s.X n)‖) =O[atTop] (fun n => s.t n ^ 5) := by
    simpa only [Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_one] using he.norm_left.smul hi
  have hh := hl.add hr
  have heq : s.rhs = (fun n => (C₀ * s.t n ^ 5) •
      ((test (s.t n) (fun j => s.Y j n) (s.X n))ᴴ *
        test (s.t n) (fun j => s.Y j n) (s.X n)) + algebraMap ℝ (Big 6)
          ‖error (s.t n) (fun j => s.Y j n) (s.X n)‖) := by
    funext n
    exact congrArg (fun a => a + _) (real_smul_big _ _)
  rw [heq]
  exact hh

theorem scalar_necessary (s : Competitor C₀) : ∀ᶠ n in atTop,
    psi (quad (s.t n) (fun j => s.Y j n) (s.X n)) +
      s.t n ^ 4 * (trace (fourth (fun j => s.Y j n))).re ≤ psi (s.rhs n) := by
  filter_upwards [s.bound] with n hn
  have hh := psi_mono (necessary C₀ (s.t n) (fun j => s.Y j n) (s.X n) hn)
  rw [psi_variation_zero (s.X n) (s.X_skew n)] at hh
  change 0 ≤ psiMap (s.rhs n - compressedLinear (s.L n + s.N n) -
    quad (s.t n) (fun j => s.Y j n) (s.X n)) at hh
  rw [map_sub psiMap,map_sub psiMap] at hh
  have hf := psi_family (s.t n) (fun j => s.Y j n) (fun j => s.Y_orbit j n)
  change psiMap (compressedLinear (s.L n + s.N n)) = _ at hf
  rw [hf] at hh
  change 0 ≤ psi (s.rhs n) - s.t n ^ 4 * (trace (fourth (fun j => s.Y j n))).re -
    psi (quad (s.t n) (fun j => s.Y j n) (s.X n)) at hh
  linarith
end Proof.LowerCompetitors.Competitor
