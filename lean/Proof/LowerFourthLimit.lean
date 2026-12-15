/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerFourthScalar
/-! The actual normalized fourth-order inequality along the compact subsequence. -/
@[expose] public section
namespace Proof.LowerFourthLimit
open Matrix Filter Asymptotics LowerTangent LowerFamilyJets LowerWeighted LowerNormalizedInputs
open LowerHomogeneous LowerCompetitors
open scoped Topology Matrix.Norms.L2Operator
variable {C₀ : ℝ}

theorem limiting_inequality (s : Competitor C₀) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Y₀ : Fin 3 → Small 6) (hy : ∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j)))
    (T₀ : Small 6) (ht : Tendsto (fun n => s.normalizedT (φ n)) atTop (𝓝 T₀)) :
    psi (form (lift 6 (UpperGeometry.inputX 3) T₀ + LowerLeadingInputs.leading Y₀)
      (Lk 0 Y₀) (Nk 0 Y₀)) + (trace (fourth Y₀)).re ≤ 0 := by
  have hx := normalized_X s φ hφ Y₀ hy T₀ ht
  have hl := normalized_L s φ hφ Y₀ hy
  have hn := normalized_N s φ hφ Y₀ hy
  have hq := continuous_form.tendsto
    (lift 6 (UpperGeometry.inputX 3) T₀ + LowerLeadingInputs.leading Y₀,Lk 0 Y₀,Nk 0 Y₀)
      |>.comp (hx.prodMk_nhds (hl.prodMk_nhds hn))
  have heq (n : ℕ) : (s.t (φ n) ^ 4)⁻¹ •
      LowerSchurFamily.quad (s.t (φ n)) (fun j => s.Y j (φ n)) (s.X (φ n)) =
        form ((s.t (φ n) ^ 2)⁻¹ • s.X (φ n))
          ((s.t (φ n) ^ 2)⁻¹ • s.L (φ n)) ((s.t (φ n) ^ 2)⁻¹ • s.N (φ n)) := by
    rw [quad_eq,normalized]
    rfl
  have hp : Tendsto (fun n => psi ((s.t (φ n) ^ 4)⁻¹ •
      LowerSchurFamily.quad (s.t (φ n)) (fun j => s.Y j (φ n)) (s.X (φ n)))) atTop
        (𝓝 (psi (form (lift 6 (UpperGeometry.inputX 3) T₀ + LowerLeadingInputs.leading Y₀)
          (Lk 0 Y₀) (Nk 0 Y₀)))) := by
    simp_rw [heq]
    exact psiMap.continuous.tendsto _ |>.comp hq
  have hc : Continuous (fun Y : Fin 3 → Small 6 => (trace (fourth Y)).re) := by
    have hf := fourth_continuous
    fun_prop
  have hf := hc.tendsto Y₀ |>.comp (tendsto_pi_nhds.mpr hy)
  have hr0 := (LowerNormalization.divide_tendsto atTop s.t
    (fun n => ne_of_gt (s.t_pos n)) s.t_zero s.rhs 4 1 (by decide) s.rhs_fifth).comp hφ
  have hr : Tendsto (fun n => psi ((s.t (φ n) ^ 4)⁻¹ • s.rhs (φ n))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => psiMap ((s.t (φ n) ^ 4)⁻¹ • s.rhs (φ n)))
        atTop (𝓝 (psiMap 0)) := psiMap.continuous.tendsto 0 |>.comp hr0
    rw [map_zero] at hh
    exact hh
  apply le_of_tendsto_of_tendsto (hp.add hf) hr
  filter_upwards [hφ.eventually s.scalar_necessary] with n hh
  have hpos := inv_nonneg.mpr (pow_nonneg (s.t_pos (φ n)).le 4)
  have hb := mul_le_mul_of_nonneg_left hh hpos
  have hcancel : (s.t (φ n) ^ 4)⁻¹ * s.t (φ n) ^ 4 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero 4 (ne_of_gt (s.t_pos _)))
  change psiMap ((s.t (φ n) ^ 4)⁻¹ • _) +
    (trace (fourth (fun j => s.Y j (φ n)))).re ≤ psiMap ((s.t (φ n) ^ 4)⁻¹ • _)
  rw [map_smul psiMap,map_smul psiMap]
  change (s.t (φ n) ^ 4)⁻¹ * (psiMap (LowerSchurFamily.quad (s.t (φ n))
    (fun j => s.Y j (φ n)) (s.X (φ n))) + s.t (φ n) ^ 4 *
      (trace (fourth (fun j => s.Y j (φ n)))).re) ≤
        (s.t (φ n) ^ 4)⁻¹ * psiMap (s.rhs (φ n)) at hb
  simpa only [smul_eq_mul,mul_add,← mul_assoc,hcancel,one_mul] using hb
end Proof.LowerFourthLimit
