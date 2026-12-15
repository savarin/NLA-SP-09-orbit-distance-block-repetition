/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerEnergyScale
/-! The actual energy inequality and the derived order-two rate in Section 6. -/
@[expose] public section
namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerSchurFamily LowerFamilyJets LowerWeighted LowerPhi
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {C₀ : ℝ}

noncomputable def energyUpper (s : Competitor C₀) (n : ℕ) : ℝ :=
  psi (s.rhs n) - psi (compressedLinear (s.L n + s.N n)) - psi (s.deltaQ n)

theorem energyUpper_order (s : Competitor C₀) : s.energyUpper =O[atTop] s.z := by
  have hr := (psiMap.isBigO_comp s.rhs atTop).trans s.rhs_z
  have hl := (psi_family_order atTop s.t s.Y s.Y_orbit).trans s.t4_z
  have hd := (psiMap.isBigO_comp s.deltaQ atTop).trans s.deltaQ_z
  exact (hr.sub hl).sub hd

theorem pure_trace (s : Competitor C₀) (n : ℕ) :
    psi (s.pureQ n) = (1 / 52 : ℝ) * (trace (s.T n ^ 2)).re := by
  have hm : commutator (s.A n) = LowerTangent.lift 6 (UpperGeometry.inputM 3) (s.T n) := by
    exact LowerAmplified.pureM_eq 6 (s.T n)
  have hq : s.pureQ n = LowerAmplified.quadratic 6 (s.A n) (commutator (s.A n)) := rfl
  rw [hq,hm]
  change (trace (blockRepeat 6 UpperGeometry.rho * LowerAmplified.quadratic 6
    (lift 6 (UpperGeometry.inputX 3) (s.T n)) (lift 6 (UpperGeometry.inputM 3) (s.T n)))).re = _
  rw [LowerAmplified.pure_flat_trace 6 (s.T n) (s.T_star n)]
  norm_num [Complex.mul_re]

theorem energy_compare (s : Competitor C₀) : ∀ᶠ n in atTop,
    (1 / 52 : ℝ) * (trace (s.T n ^ 2)).re ≤ s.energyUpper n := by
  filter_upwards [s.bound] with n hn
  have ho := necessary C₀ (s.t n) (fun j => s.Y j n) (s.X n) hn
  have hp := psi_mono ho
  rw [psi_variation_zero (s.X n) (s.X_skew n)] at hp
  have hu : upper C₀ (s.t n) (fun j => s.Y j n) (s.X n) =
      s.rhs n - compressedLinear (s.L n + s.N n) - quad (s.t n) (fun j => s.Y j n) (s.X n) := rfl
  rw [hu] at hp
  have hq : quad (s.t n) (fun j => s.Y j n) (s.X n) = s.deltaQ n + s.pureQ n := by
    unfold deltaQ
    abel
  rw [hq] at hp
  change 0 ≤ psiMap (s.rhs n - compressedLinear (s.L n + s.N n) - (s.deltaQ n + s.pureQ n)) at hp
  rw [map_sub psiMap,map_sub psiMap,map_add psiMap] at hp
  change 0 ≤ psi (s.rhs n) - psi (compressedLinear (s.L n + s.N n)) -
    (psi (s.deltaQ n) + psi (s.pureQ n)) at hp
  rw [s.pure_trace n] at hp
  unfold energyUpper
  linarith

/-- This is the energy inequality for actual competitors, obtained without assuming their rate. -/
theorem energy_inequality (s : Competitor C₀) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n in atTop, (trace (s.T n ^ 2)).re ≤ K * s.z n := by
  obtain ⟨D,hD⟩ := isBigO_iff.mp s.energyUpper_order
  refine ⟨52 * (|D| + 1),by positivity,?_⟩
  filter_upwards [s.energy_compare,hD] with n he hd
  simp only [Real.norm_eq_abs,abs_of_nonneg (s.z_nonneg n)] at hd
  have hb : s.energyUpper n ≤ D * s.z n := (le_abs_self _).trans hd
  have hc : D * s.z n ≤ (|D| + 1) * s.z n := by
    apply mul_le_mul_of_nonneg_right _ (s.z_nonneg n)
    exact (le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)
  have hu := hb.trans hc
  nlinarith

theorem T_order (s : Competitor C₀) : s.T =O[atTop] (fun n => s.t n ^ 2) := by
  obtain ⟨K,hk,hb⟩ := s.energy_inequality
  apply LowerEnergy.rate_of_trace_energy atTop s.T s.t K hk (s.H_zero 0) s.T_star
  simpa only [z,r] using hb

theorem f_quadratic (s : Competitor C₀) : s.f =O[atTop] (fun n => s.t n ^ 2) := by
  have hrt : s.r =O[atTop] (fun n => s.t n ^ 2) := s.T_order.norm_left
  have hr : (fun n => s.r n ^ 2) =O[atTop] (fun n => s.t n ^ 4) := by
    have hh : (fun n => s.r n ^ 2) =O[atTop] (fun n => (s.t n ^ 2) ^ 2) := hrt.pow 2
    simpa only [← pow_mul] using hh
  have hd := power_dominated atTop s.t s.t_zero 4 2 (by decide)
  exact (isBigO_refl (fun n => s.t n ^ 2) atTop).add (hr.trans hd)

theorem S_quadratic (s : Competitor C₀) : s.S =O[atTop] (fun n => s.t n ^ 2) :=
  s.S_order.trans s.f_quadratic

theorem X_order (s : Competitor C₀) : s.X =O[atTop] (fun n => s.t n ^ 2) := by
  have he : s.X = (fun n => s.A n + s.S n) := funext s.split
  rw [he]
  exact (s.A_order.trans s.T_order.norm_left).add s.S_quadratic
end Proof.LowerCompetitors.Competitor
