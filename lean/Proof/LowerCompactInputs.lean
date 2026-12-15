/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCorrection
/-! Simultaneous compact limits of the spectra and the now-bounded normalized flat coordinate. -/
@[expose] public section
namespace Proof.LowerCompactInputs
open Matrix Filter Asymptotics LowerTangent
open scoped Topology Matrix.Norms.L2Operator

theorem bounded_subseq (Z : ℕ → Small 6) (hz : Z =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    ∃ (φ : ℕ → ℕ) (Z₀ : Small 6), StrictMono φ ∧
      Tendsto (fun n => Z (φ n)) atTop (𝓝 Z₀) := by
  classical
  obtain ⟨C,hC⟩ := isBigO_iff.mp hz
  let R : ℝ := |C| + 1
  have hr : 0 < R := by positivity
  have hbound : ∀ᶠ n in atTop, ‖Z n‖ ≤ R := by
    filter_upwards [hC] with n hn
    simp only [norm_one,mul_one] at hn
    exact hn.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  let V : ℕ → Small 6 := fun n => if ‖Z n‖ ≤ R then Z n else 0
  have hm (n : ℕ) : V n ∈ Metric.closedBall (0 : Small 6) R := by
    simp only [Metric.mem_closedBall,dist_zero_right]
    dsimp only [V]
    split_ifs with h
    · exact h
    · simpa only [norm_zero] using hr.le
  have heq : V =ᶠ[atTop] Z := hbound.mono (fun n hn => ite_eq_left hn)
  obtain ⟨Z₀,_,φ,hφ,hl⟩ := (isCompact_closedBall (0 : Small 6) R).tendsto_subseq hm
  refine ⟨φ,Z₀,hφ,?_⟩
  exact hl.congr' (hφ.tendsto_atTop.eventually heq)

theorem hermitian_limit (Z : ℕ → Small 6) (Z₀ : Small 6) (hz : ∀ n, (Z n)ᴴ = Z n)
    (hl : Tendsto Z atTop (𝓝 Z₀)) : Z₀ᴴ = Z₀ := by
  have hs := hl.star
  simp only [Matrix.star_eq_conjTranspose] at hs
  have he : (fun n => (Z n)ᴴ) = Z := funext hz
  rw [he] at hs
  exact tendsto_nhds_unique hs hl
end Proof.LowerCompactInputs

namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerCompactInputs LowerNormalization
open scoped Topology Matrix.Norms.L2Operator
variable {C₀ : ℝ}
noncomputable def normalizedT (s : Competitor C₀) (n : ℕ) : Small 6 :=
  (s.t n ^ 2)⁻¹ • s.T n

theorem normalizedT_bounded (s : Competitor C₀) :
    s.normalizedT =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  have hh := divide_order atTop s.t (fun n => ne_of_gt (s.t_pos n)) s.T 2 0 s.T_order
  change (fun n => (s.t n ^ 2)⁻¹ • s.T n) =O[atTop] (fun _ : ℕ => (1 : ℝ))
  simpa only [pow_zero] using hh

theorem normalizedT_star (s : Competitor C₀) (n : ℕ) :
    (s.normalizedT n)ᴴ = s.normalizedT n := by
  simp only [normalizedT,conjTranspose_smul,star_trivial,s.T_star]

theorem compact_limits (s : Competitor C₀) :
    ∃ (φ : ℕ → ℕ) (Y₀ : Fin 3 → Small 6) (T₀ : Small 6), StrictMono φ ∧
      (∀ j, Y₀ j ∈ LowerFamilies.orbit j) ∧
      (∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j))) ∧
      Tendsto (fun n => s.normalizedT (φ n)) atTop (𝓝 T₀) ∧ T₀ᴴ = T₀ ∧
      (∑ j : Fin 3, Y₀ j) = 0 := by
  obtain ⟨φ,Y₀,hφ,hy,hl⟩ := LowerFamilies.representatives_subseq s.Y s.Y_orbit
  have hb : (fun n => s.normalizedT (φ n)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    s.normalizedT_bounded.comp_tendsto hφ.tendsto_atTop
  obtain ⟨ψ,T₀,hψ,ht⟩ := bounded_subseq (fun n => s.normalizedT (φ n)) hb
  have hyLim (j : Fin 3) : Tendsto (fun n => s.Y j ((φ ∘ ψ) n)) atTop (𝓝 (Y₀ j)) :=
    (hl j).comp hψ.tendsto_atTop
  have htLim : Tendsto (fun n => s.normalizedT ((φ ∘ ψ) n)) atTop (𝓝 T₀) := ht
  refine ⟨φ ∘ ψ,Y₀,T₀,hφ.comp hψ,hy,hyLim,htLim,?_,?_⟩
  · exact hermitian_limit _ _ (fun n => s.normalizedT_star _) htLim
  · exact s.forced_sum (φ ∘ ψ) (hφ.comp hψ).tendsto_atTop Y₀ hy hyLim
end Proof.LowerCompetitors.Competitor
