/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSequence
/-! Absorption estimates used to derive, rather than assume, the flat-direction rate. -/
@[expose] public section
namespace Proof.LowerRate
open Filter Asymptotics
open scoped Topology
variable {α E : Type*} [NormedAddCommGroup E]

theorem absorb_linear (l : Filter α) (S : α → E) (f : α → ℝ) (C : ℝ)
    (hS : Tendsto S l (𝓝 0))
    (hf : ∀ᶠ a in l, 0 ≤ f a)
    (hb : ∀ᶠ a in l, ‖S a‖ ≤ C * (f a + ‖S a‖ ^ 2)) : S =O[l] f := by
  have hs : Tendsto (fun a => C * ‖S a‖) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hS.norm
  refine isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [hb, hf, hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with a ha hfa hsa
  have hh := mul_le_mul_of_nonneg_right hsa.le (norm_nonneg (S a))
  have he : ‖S a‖ ≤ (2 * C) * f a := by nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hfa] using he

/-- The scalar energy estimate and convergence imply the quadratic rate. -/
theorem absorb_flat (l : Filter α) (T : α → E) (t : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hT : Tendsto T l (𝓝 0))
    (hb : ∀ᶠ a in l, ‖T a‖ ^ 2 ≤ C * (t a ^ 4 + t a ^ 2 * ‖T a‖ + ‖T a‖ ^ 3)) :
    T =O[l] (fun a => t a ^ 2) := by
  have hs : Tendsto (fun a => C * ‖T a‖) l (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hT.norm
  refine isBigO_iff.mpr ⟨2 * (C + 1), ?_⟩
  filter_upwards [hb, hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
    with a ha hsa
  have hc := mul_le_mul_of_nonneg_right hsa.le (sq_nonneg ‖T a‖)
  have hy := sq_nonneg (‖T a‖ / 2 - C * t a ^ 2)
  have he : ‖T a‖ ^ 2 ≤ 2 * (C + C ^ 2) * (t a ^ 2) ^ 2 := by nlinarith
  have hk : 2 * (C + C ^ 2) ≤ (2 * (C + 1)) ^ 2 := by nlinarith
  have hsq : ‖T a‖ ^ 2 ≤ ((2 * (C + 1)) * t a ^ 2) ^ 2 := by
    calc ‖T a‖ ^ 2 ≤ 2 * (C + C ^ 2) * (t a ^ 2) ^ 2 := he
         _ ≤ (2 * (C + 1)) ^ 2 * (t a ^ 2) ^ 2 :=
           mul_le_mul_of_nonneg_right hk (sq_nonneg _)
         _ = _ := by ring
  have he' := (sq_le_sq₀ (norm_nonneg (T a))
    (mul_nonneg (by positivity : 0 ≤ 2 * (C + 1)) (sq_nonneg (t a)))).mp hsq
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (t a))] using he'
end Proof.LowerRate
