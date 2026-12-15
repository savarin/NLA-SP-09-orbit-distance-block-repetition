/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramPositive
/-! Limits of the three normalized inputs along the common compact subsequence. -/
@[expose] public section
namespace Proof.LowerNormalizedInputs
open Matrix Filter Asymptotics LowerTangent LowerFamilyJets LowerLeadingInputs LowerNormalization
open scoped Topology Matrix.Norms.L2Operator

theorem Lk_continuous (k : Fin 3) : Continuous (Lk k) := by
  unfold Lk
  fun_prop

theorem Nk_continuous (k : Fin 3) : Continuous (Nk k) := by
  unfold Nk
  fun_prop

theorem leading_continuous : Continuous leading := by
  unfold leading Z
  fun_prop

theorem fourth_continuous : Continuous fourth := by
  unfold fourth
  fun_prop

variable {C₀ : ℝ}
open LowerCompetitors

theorem L_tail (s : Competitor C₀) :
    (fun n => s.L n - s.t n ^ 2 • Lk 0 (fun j => s.Y j n)) =O[atTop]
      (fun n => s.t n ^ 3) := by
  have h (k : Fin 3) (p : ℕ) :
      (fun n => s.t n ^ p • Lk k (fun j => s.Y j n)) =O[atTop] (fun n => s.t n ^ p) := by
    simpa only [smul_eq_mul,mul_one] using
      (isBigO_refl (fun n => s.t n ^ p) atTop).smul (Lk_bounded atTop s.Y s.Y_orbit k)
  have he (n : ℕ) : s.L n - s.t n ^ 2 • Lk 0 (fun j => s.Y j n) =
      s.t n ^ 3 • Lk 1 (fun j => s.Y j n) + s.t n ^ 4 • Lk 2 (fun j => s.Y j n) := by
    change LowerBridge.left _ _ - _ = _
    rw [left_jet]
    abel
  simp_rw [he]
  exact (h 1 3).add ((h 2 4).trans (power_dominated atTop s.t s.t_zero 4 3 (by decide)))

theorem N_tail (s : Competitor C₀) :
    (fun n => s.N n - s.t n ^ 2 • Nk 0 (fun j => s.Y j n)) =O[atTop]
      (fun n => s.t n ^ 3) := by
  have h (k : Fin 3) (p : ℕ) :
      (fun n => s.t n ^ p • Nk k (fun j => s.Y j n)) =O[atTop] (fun n => s.t n ^ p) := by
    simpa only [smul_eq_mul,mul_one] using
      (isBigO_refl (fun n => s.t n ^ p) atTop).smul (Nk_bounded atTop s.Y s.Y_orbit k)
  have he (n : ℕ) : s.N n - s.t n ^ 2 • Nk 0 (fun j => s.Y j n) =
      s.t n ^ 3 • Nk 1 (fun j => s.Y j n) + s.t n ^ 4 • Nk 2 (fun j => s.Y j n) := by
    change LowerBridge.right _ _ - _ = _
    rw [right_jet]
    abel
  simp_rw [he]
  exact (h 1 3).add ((h 2 4).trans (power_dominated atTop s.t s.t_zero 4 3 (by decide)))

theorem normalized_L (s : Competitor C₀) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Y₀ : Fin 3 → Small 6) (hy : ∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j))) :
    Tendsto (fun n => (s.t (φ n) ^ 2)⁻¹ • s.L (φ n)) atTop (𝓝 (Lk 0 Y₀)) := by
  have hc := Lk_continuous 0 |>.tendsto Y₀ |>.comp (tendsto_pi_nhds.mpr hy)
  have he := (divide_tendsto atTop s.t (fun n => ne_of_gt (s.t_pos n)) s.t_zero
    _ 2 1 (by decide) (L_tail s)).comp hφ
  have hh := he.add hc
  convert hh using 1
  · funext n
    dsimp only [Function.comp_def]
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (s.t_pos _))),one_smul]
    abel
  · simp

theorem normalized_N (s : Competitor C₀) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Y₀ : Fin 3 → Small 6) (hy : ∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j))) :
    Tendsto (fun n => (s.t (φ n) ^ 2)⁻¹ • s.N (φ n)) atTop (𝓝 (Nk 0 Y₀)) := by
  have hc := Nk_continuous 0 |>.tendsto Y₀ |>.comp (tendsto_pi_nhds.mpr hy)
  have he := (divide_tendsto atTop s.t (fun n => ne_of_gt (s.t_pos n)) s.t_zero
    _ 2 1 (by decide) (N_tail s)).comp hφ
  have hh := he.add hc
  convert hh using 1
  · funext n
    dsimp only [Function.comp_def]
    simp only [smul_sub,smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (s.t_pos _))),one_smul]
    abel
  · simp

theorem normalized_X (s : Competitor C₀) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Y₀ : Fin 3 → Small 6) (hy : ∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j)))
    (T₀ : Small 6) (ht : Tendsto (fun n => s.normalizedT (φ n)) atTop (𝓝 T₀)) :
    Tendsto (fun n => (s.t (φ n) ^ 2)⁻¹ • s.X (φ n)) atTop
      (𝓝 (lift 6 (UpperGeometry.inputX 3) T₀ + leading Y₀)) := by
  have hc := leading_continuous.tendsto Y₀ |>.comp (tendsto_pi_nhds.mpr hy)
  have he := (divide_tendsto atTop s.t (fun n => ne_of_gt (s.t_pos n)) s.t_zero
    s.transverseError 2 1 (by decide) s.transverseError_order).comp hφ
  have ha := (lift 6 (UpperGeometry.inputX 3)).continuous.tendsto T₀ |>.comp ht
  have hh := (ha.add hc).add he
  convert hh using 1
  · funext n
    dsimp only [Function.comp_def]
    rw [s.split]
    simp only [Competitor.transverseError,Competitor.A,Competitor.normalizedT,
      smul_add,smul_sub,smul_smul,map_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt (s.t_pos _))),one_smul]
    abel
  · simp
end Proof.LowerNormalizedInputs
