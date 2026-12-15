/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerPartialTrace
/-! Trace coercivity and the rate inferred from the Section 6 energy inequality. -/
@[expose] public section
namespace Proof.LowerEnergy
open Matrix Filter Asymptotics LowerTangent
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable def energy (T : Small 6) : ℝ := (trace (Tᴴ * T)).re

theorem energy_nonneg (T : Small 6) : 0 ≤ energy T :=
  (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self T).trace_nonneg).1

theorem energy_eq_zero (T : Small 6) : energy T = 0 ↔ T = 0 := by
  constructor
  · intro he
    have hp := RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self T).trace_nonneg
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext he hp.2)
  · rintro rfl; simp [energy]

theorem energy_smul (r : ℝ) (T : Small 6) : energy (r • T) = r ^ 2 * energy T := by
  simp only [energy, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The exact positive trace form controls the operator norm with a dimension-dependent constant. -/
theorem trace_coercive : ∃ K : ℝ, 0 < K ∧ ∀ T : Small 6, ‖T‖ ^ 2 ≤ K * energy T := by
  have hc : Continuous energy := by unfold energy; fun_prop
  have hn : (Metric.sphere (0 : Small 6) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨T₀, ht₀, hmin⟩ := (isCompact_sphere (0 : Small 6) 1).exists_isMinOn hn hc.continuousOn
  have ht : T₀ ≠ 0 := by intro h; simp [h] at ht₀
  have hp : 0 < energy T₀ := lt_of_le_of_ne (energy_nonneg T₀)
    (Ne.symm fun h => ht ((energy_eq_zero T₀).mp h))
  refine ⟨(energy T₀)⁻¹, inv_pos.mpr hp, ?_⟩
  intro T
  by_cases hz : T = 0
  · simp [hz, energy]
  have hnorm : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : ‖‖T‖⁻¹ • T‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ hnorm]
  have hmem : ‖T‖⁻¹ • T ∈ Metric.sphere (0 : Small 6) 1 := by simpa using hu
  have hb : energy T₀ ≤ energy (‖T‖⁻¹ • T) := hmin hmem
  rw [energy_smul] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖T‖)
  have he : (‖T‖⁻¹ ^ 2 * energy T) * ‖T‖ ^ 2 = energy T := by field_simp [hnorm]
  rw [he] at hh
  have hbound : ‖T‖ ^ 2 ≤ energy T / energy T₀ :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hh)
  simpa only [div_eq_mul_inv, mul_comm] using hbound

/-- The paper's traced energy inequality implies O(t²); it does not assume the rate. -/
theorem rate_of_trace_energy {α : Type*} (l : Filter α) (T : α → Small 6) (t : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hT : Tendsto T l (𝓝 0)) (hh : ∀ a, (T a)ᴴ = T a)
    (hb : ∀ᶠ a in l, (trace (T a ^ 2)).re ≤
      C * (t a ^ 4 + t a ^ 2 * ‖T a‖ + ‖T a‖ ^ 3)) :
    T =O[l] (fun a => t a ^ 2) := by
  obtain ⟨K, hk, hc⟩ := trace_coercive
  apply LowerRate.absorb_flat l T t (K * C) (mul_nonneg hk.le hC) hT
  filter_upwards [hb] with a ha
  have he : energy (T a) = (trace (T a ^ 2)).re := by simp only [energy, hh a, pow_two]
  calc ‖T a‖ ^ 2 ≤ K * energy (T a) := hc (T a)
       _ ≤ K * (C * (t a ^ 4 + t a ^ 2 * ‖T a‖ + ‖T a‖ ^ 3)) :=
         mul_le_mul_of_nonneg_left (by rw [he]; exact ha) hk.le
       _ = _ := by ring
end Proof.LowerEnergy
