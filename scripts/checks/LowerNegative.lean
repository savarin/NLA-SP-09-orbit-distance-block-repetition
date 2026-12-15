/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
import Proof.LowerPartialTrace
/-! Controls for the flat slice, positive coefficient, and convergence needed for absorption. -/
namespace Proof.LowerNegative
open Matrix Filter Asymptotics LowerTangent LowerSecondVariation UpperGeometry
open scoped Matrix.Norms.L2Operator

theorem changed_flat_trace_rejected :
    trace (rho * (flatQ + 1)) ≠ (1 / 52 : ℂ) := by
  rw [Matrix.mul_add, Matrix.mul_one, trace_add, flat_trace, rho_trace]
  norm_num

theorem convergence_cannot_be_dropped :
    ¬ (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun _ : ℕ => (0 : ℝ)) := by
  intro h
  obtain ⟨C, hc⟩ := isBigO_iff.mp h
  obtain ⟨n, hn⟩ := hc.exists
  norm_num at hn

theorem constant_energy_inequality : ∀ _n : ℕ,
    ‖(1 : ℝ)‖ ^ 2 ≤ 1 * ((0 : ℝ) ^ 4 + 0 ^ 2 * ‖(1 : ℝ)‖ + ‖(1 : ℝ)‖ ^ 3) := by
  intro _
  norm_num

theorem omitted_flat_direction_rejected :
    ¬ ∀ Z : Big 1, Zᴴ = -Z → outerLeft 1 Z + transverse 1 Z + outerRight 1 Z = Z := by
  intro hbad
  let Z : Big 1 := lift 1 (inputX 3) (1 : Small 1)
  have hz : Zᴴ = -Z := lift_skew 1 _ _ (inputX_star 3) (by simp)
  have he := decomposition 1 Z hz
  have hb := hbad Z hz
  have hh : flat 1 Z = 0 := by
    change outerLeft 1 Z + (flat 1 Z + transverse 1 Z) + outerRight 1 Z = Z at he
    calc flat 1 Z = (outerLeft 1 Z + (flat 1 Z + transverse 1 Z) + outerRight 1 Z) -
           (outerLeft 1 Z + transverse 1 Z + outerRight 1 Z) := by abel
         _ = 0 := by rw [he, hb]; exact sub_self Z
  have ht : flatCoefficient 1 Z = 1 := by
    simp only [Z, flatX_eq]
    ext i j
    fin_cases i; fin_cases j
    norm_num [flatCoefficient, realPart_apply, block_apply, lift_apply, flatXHint,
        q2, conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply]
    upper_roots
  have hp : flat 1 Z (0,1) (0,2) = q2 / 8 := by
    simp [flat, ht, lift_apply, flatX_eq, flatXHint]
    ring
  have hq : q2 = 0 := by
    have heq := congrArg (fun M : Big 1 => M (0,1) (0,2)) hh
    rw [hp] at heq
    exact (div_eq_zero_iff.mp heq).resolve_right (by norm_num)
  have hs := ofReal_sqrt_sq 2 (by norm_num)
  change (q2 : ℂ) ^ 2 = 2 at hs
  rw [hq] at hs
  norm_num at hs

#print axioms changed_flat_trace_rejected
#print axioms convergence_cannot_be_dropped
#print axioms omitted_flat_direction_rejected
theorem changed_stationary_hint_rejected : rho * Dᴴ ≠ LowerStationarity.rhoDStarHint + 1 := by
  rw [LowerStationarity.rhoDStar_eq]
  intro he
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) he
  simp only [Matrix.add_apply, Matrix.one_apply_eq] at h
  have hz : (1 : ℂ) = 0 := by linear_combination -h
  exact one_ne_zero hz

#print axioms changed_stationary_hint_rejected
end Proof.LowerNegative
