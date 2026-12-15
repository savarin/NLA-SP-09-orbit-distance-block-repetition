/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerForcedSum
/-! The actual order-three transverse correction to the leading inputs. -/
@[expose] public section
namespace Proof.LowerLeadingInputs
open Matrix LowerTangent LowerTransverse LowerFamilyJets LowerSchurFamily
open scoped Matrix.Norms.L2Operator

noncomputable def adjusted (t : ℝ) (H : Fin 4 → Small 6) (Y : Fin 3 → Small 6) :
    Fin 4 → Small 6 := ![0,H 1 - t ^ 2 • coordinate1 Y,H 2 - t ^ 2 • coordinate2 Y,H 3]

theorem adjusted_star (t : ℝ) (H : Fin 4 → Small 6) (Y : Fin 3 → Small 6)
    (hh : ∀ i, (H i)ᴴ = H i) (hy : ∀ j, (Y j)ᴴ = Y j) (i : Fin 4) :
    (adjusted t H Y i)ᴴ = adjusted t H Y i := by
  fin_cases i <;> simp [adjusted,conjTranspose_sub,conjTranspose_smul,hh,
    coordinate1_star Y hy,coordinate2_star Y hy]

theorem S_explicit (H : Fin 4 → Small 6) : LowerPreRate.S H =
    lift 6 (UpperGeometry.rot 0 1) (H 1) + lift 6 (UpperGeometry.rot 0 2) (H 2) +
      lift 6 imagRot (H 3) := by
  have he := generator_eq 6 H
  change lift 6 (UpperGeometry.inputX 3) (H 0) +
      (lift 6 (UpperGeometry.rot 0 1) (H 1) + lift 6 (UpperGeometry.rot 0 2) (H 2) +
        lift 6 imagRot (H 3)) = lift 6 (UpperGeometry.inputX 3) (H 0) + LowerPreRate.S H at he
  exact (add_left_cancel he).symm

theorem adjusted_generator (t : ℝ) (H : Fin 4 → Small 6) (Y : Fin 3 → Small 6) :
    LowerGauge.generator 6 (adjusted t H Y) = LowerPreRate.S H - t ^ 2 • leading Y := by
  rw [S_explicit,leading_expression]
  change lift 6 (UpperGeometry.inputX 3) 0 +
      (lift 6 (UpperGeometry.rot 0 1) (H 1 - t ^ 2 • coordinate1 Y) +
        lift 6 (UpperGeometry.rot 0 2) (H 2 - t ^ 2 • coordinate2 Y) + lift 6 imagRot (H 3)) = _
  simp only [map_zero,map_sub,map_smul,smul_add]
  abel

theorem adjusted_transverse (t : ℝ) (H : Fin 4 → Small 6) (Y : Fin 3 → Small 6) :
    LowerPreRate.S (adjusted t H Y) = LowerPreRate.S H - t ^ 2 • leading Y := by
  have he := generator_eq 6 (adjusted t H Y)
  change LowerGauge.generator 6 (adjusted t H Y) =
    lift 6 (UpperGeometry.inputX 3) 0 + LowerPreRate.S (adjusted t H Y) at he
  rw [map_zero,zero_add] at he
  rw [← he,adjusted_generator]

theorem paired_jet (t : ℝ) (Y : Fin 3 → Small 6) :
    LowerBridge.left t Y + LowerBridge.right t Y =
      t ^ 2 • (Lk 0 Y + Nk 0 Y) + t ^ 3 • (Lk 1 Y + Nk 1 Y) + t ^ 4 • (Lk 2 Y + Nk 2 Y) := by
  rw [left_jet,right_jet]
  module

theorem paired_linear_jet (t : ℝ) (Y : Fin 3 → Small 6) :
    compressedLinear (LowerBridge.left t Y + LowerBridge.right t Y) =
      t ^ 2 • compressedLinear (Lk 0 Y + Nk 0 Y) +
        t ^ 3 • compressedLinear (Lk 1 Y + Nk 1 Y) +
          t ^ 4 • compressedLinear (Lk 2 Y + Nk 2 Y) := by
  rw [paired_jet,map_add compressedLinear,map_add compressedLinear,
    map_smul compressedLinear,map_smul compressedLinear,map_smul compressedLinear]
end Proof.LowerLeadingInputs

namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerLeadingInputs LowerTransverse LowerSchurFamily
open LowerFamilyJets LowerPreRate
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {C₀ : ℝ}

noncomputable def transverseError (s : Competitor C₀) (n : ℕ) : Big 6 :=
  s.S n - s.t n ^ 2 • leading (fun j => s.Y j n)
noncomputable def correctionParameters (s : Competitor C₀) (n : ℕ) : Fin 4 → Small 6 :=
  adjusted (s.t n) (fun i => s.H i n) (fun j => s.Y j n)

theorem correctionParameters_star (s : Competitor C₀) (n : ℕ) (i : Fin 4) :
    (s.correctionParameters n i)ᴴ = s.correctionParameters n i :=
  adjusted_star _ _ _ (fun j => s.H_star j n)
    (fun j => LowerFamilies.orbit_hermitian j _ (s.Y_orbit j n)) i

theorem error_generator (s : Competitor C₀) (n : ℕ) :
    LowerGauge.generator 6 (s.correctionParameters n) = s.transverseError n :=
  adjusted_generator _ _ _
theorem error_transverse (s : Competitor C₀) (n : ℕ) :
    LowerPreRate.S (s.correctionParameters n) = s.transverseError n :=
  adjusted_transverse _ _ _

theorem transverseError_skew (s : Competitor C₀) (n : ℕ) :
    (s.transverseError n)ᴴ = -s.transverseError n := by
  rw [← s.error_generator n]
  exact LowerGauge.generator_skew 6 _ (s.correctionParameters_star n)

theorem error_variation (s : Competitor C₀) (n : ℕ) :
    variation 6 (s.transverseError n) = variation 6 (s.X n) +
      s.t n ^ 2 • compressedLinear (Lk 0 (fun j => s.Y j n) + Nk 0 (fun j => s.Y j n)) := by
  change variation 6 (s.S n - s.t n ^ 2 • leading (fun j => s.Y j n)) = _
  rw [map_sub,map_smul]
  have hs : variation 6 (s.S n) = variation 6 (s.X n) :=
    (slice_variation 6 (fun i => s.H i n) (fun i => s.H_star i n)).symm
  rw [hs]
  have hc := leading_cancel (fun j => s.Y j n)
    (fun j => LowerFamilies.orbit_hermitian j _ (s.Y_orbit j n))
  have hp := (eq_neg_of_add_eq_zero_left hc).symm
  rw [sub_eq_add_neg,← smul_neg,hp]

noncomputable def correctionUpper (s : Competitor C₀) (n : ℕ) : Big 6 :=
  s.rhs n - quad (s.t n) (fun j => s.Y j n) (s.X n) -
    s.t n ^ 3 • compressedLinear (Lk 1 (fun j => s.Y j n) + Nk 1 (fun j => s.Y j n)) -
      s.t n ^ 4 • compressedLinear (Lk 2 (fun j => s.Y j n) + Nk 2 (fun j => s.Y j n))

theorem correction_necessary (s : Competitor C₀) : ∀ᶠ n in atTop,
    variation 6 (s.transverseError n) ≤ s.correctionUpper n := by
  filter_upwards [s.bound] with n hn
  have hh := necessary C₀ (s.t n) (fun j => s.Y j n) (s.X n) hn
  rw [s.error_variation n]
  calc variation 6 (s.X n) + s.t n ^ 2 •
      compressedLinear (Lk 0 (fun j => s.Y j n) + Nk 0 (fun j => s.Y j n)) ≤
      upper C₀ (s.t n) (fun j => s.Y j n) (s.X n) + s.t n ^ 2 •
        compressedLinear (Lk 0 (fun j => s.Y j n) + Nk 0 (fun j => s.Y j n)) :=
        add_le_add hh le_rfl
       _ = _ := by
        change (s.rhs n - compressedLinear (LowerBridge.left (s.t n) (fun j => s.Y j n) +
          LowerBridge.right (s.t n) (fun j => s.Y j n)) -
            quad (s.t n) (fun j => s.Y j n) (s.X n)) + s.t n ^ 2 •
              compressedLinear (Lk 0 (fun j => s.Y j n) + Nk 0 (fun j => s.Y j n)) = _
        rw [paired_linear_jet]
        unfold correctionUpper
        abel

theorem correctionUpper_order (s : Competitor C₀) :
    s.correctionUpper =O[atTop] (fun n => s.t n ^ 3) := by
  have hp := power_dominated atTop s.t s.t_zero 4 3 (by decide)
  have hr := s.rhs_quartic.trans hp
  have hq := s.quad_quartic.trans hp
  have hc (k : Fin 3) : (fun n => compressedLinear
      (Lk k (fun j => s.Y j n) + Nk k (fun j => s.Y j n))) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (compressedLinear.isBigO_comp _ atTop).trans
      ((Lk_bounded atTop s.Y s.Y_orbit k).add (Nk_bounded atTop s.Y s.Y_orbit k))
  have h3 : (fun n => s.t n ^ 3 • compressedLinear
      (Lk 1 (fun j => s.Y j n) + Nk 1 (fun j => s.Y j n))) =O[atTop]
      (fun n => s.t n ^ 3) := by
    simpa only [smul_eq_mul,mul_one] using (isBigO_refl (fun n => s.t n ^ 3) atTop).smul (hc 1)
  have h4 : (fun n => s.t n ^ 4 • compressedLinear
      (Lk 2 (fun j => s.Y j n) + Nk 2 (fun j => s.Y j n))) =O[atTop]
      (fun n => s.t n ^ 3) := by
    have hh : (fun n => s.t n ^ 4 • compressedLinear
        (Lk 2 (fun j => s.Y j n) + Nk 2 (fun j => s.Y j n))) =O[atTop]
        (fun n => s.t n ^ 4) := by
      simpa only [smul_eq_mul,mul_one] using (isBigO_refl (fun n => s.t n ^ 4) atTop).smul (hc 2)
    exact hh.trans hp
  exact ((hr.sub hq).sub h3).sub h4

theorem transverseError_order (s : Competitor C₀) :
    s.transverseError =O[atTop] (fun n => s.t n ^ 3) := by
  obtain ⟨K,hk,hvar⟩ := variation_domination
  obtain ⟨L,hl,htrans⟩ := slice_norm_bound 6
  have hdom : s.transverseError =O[atTop] s.correctionUpper := by
    refine isBigO_iff.mpr ⟨L * K,?_⟩
    filter_upwards [s.correction_necessary] with n hn
    have hB := htrans (s.correctionParameters n) (s.correctionParameters_star n)
    change ‖LowerPreRate.S (s.correctionParameters n)‖ ≤
      L * ‖variation 6 (LowerGauge.generator 6 (s.correctionParameters n))‖ at hB
    rw [s.error_transverse n,s.error_generator n] at hB
    calc ‖s.transverseError n‖ ≤ L * ‖variation 6 (s.transverseError n)‖ := hB
         _ ≤ L * (K * ‖s.correctionUpper n‖) := mul_le_mul_of_nonneg_left
           (hvar _ _ (s.transverseError_skew n) hn) hl.le
         _ = _ := by ring
  exact hdom.trans s.correctionUpper_order
end Proof.LowerCompetitors.Competitor
