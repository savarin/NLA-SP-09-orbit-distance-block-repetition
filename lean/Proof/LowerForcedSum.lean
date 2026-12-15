/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerLeadingInputs
/-! The forced zero sum of limiting list representatives after the derived rate. -/
@[expose] public section
namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerSchurFamily LowerFamilyJets LowerPhi
open LowerNormalization
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {C₀ : ℝ}

theorem scale_quadratic (s : Competitor C₀) :
    (fun n => scale (s.t n) (s.X n)) =O[atTop] (fun n => s.t n ^ 2) :=
  s.X_order.norm_left.add (isBigO_refl (fun n => s.t n ^ 2) atTop)

theorem z_quartic (s : Competitor C₀) : s.z =O[atTop] (fun n => s.t n ^ 4) := by
  have hr : s.r =O[atTop] (fun n => s.t n ^ 2) := s.T_order.norm_left
  have hprod : (fun n => s.t n ^ 2 * s.r n) =O[atTop] (fun n => s.t n ^ 4) := by
    have hh : (fun n => s.t n ^ 2 * s.r n) =O[atTop]
        (fun n => s.t n ^ 2 * s.t n ^ 2) := (isBigO_refl (fun n => s.t n ^ 2) atTop).mul hr
    have he : (fun n => s.t n ^ 2 * s.t n ^ 2) = (fun n => s.t n ^ 4) := by
      funext n
      ring
    rw [he] at hh
    exact hh
  have hp : (fun n => s.r n ^ 3) =O[atTop] (fun n => s.t n ^ 6) := by
    have hh : (fun n => s.r n ^ 3) =O[atTop] (fun n => (s.t n ^ 2) ^ 3) := hr.pow 3
    simpa only [← pow_mul] using hh
  exact ((isBigO_refl (fun n => s.t n ^ 4) atTop).add hprod).add
    (hp.trans (power_dominated atTop s.t s.t_zero 6 4 (by decide)))

theorem quad_quartic (s : Competitor C₀) :
    (fun n => quad (s.t n) (fun j => s.Y j n) (s.X n)) =O[atTop] (fun n => s.t n ^ 4) := by
  have hq := quad_order atTop (fun n => scale (s.t n) (s.X n)) _ _
    (first_order atTop s.t s.t_zero s.Y s.Y_orbit s.X)
    (second_order atTop s.t s.t_zero s.Y s.Y_orbit s.X)
  have hu : (fun n => scale (s.t n) (s.X n) ^ 2) =O[atTop] (fun n => s.t n ^ 4) := by
    have hh : (fun n => scale (s.t n) (s.X n) ^ 2) =O[atTop]
        (fun n => (s.t n ^ 2) ^ 2) := s.scale_quadratic.pow 2
    simpa only [← pow_mul] using hh
  exact hq.trans hu

theorem error_sixth (s : Competitor C₀) :
    (fun n => error (s.t n) (fun j => s.Y j n) (s.X n)) =O[atTop] (fun n => s.t n ^ 6) := by
  have hu : (fun n => scale (s.t n) (s.X n) ^ 3) =O[atTop] (fun n => s.t n ^ 6) := by
    have hh : (fun n => scale (s.t n) (s.X n) ^ 3) =O[atTop]
        (fun n => (s.t n ^ 2) ^ 3) := s.scale_quadratic.pow 3
    simpa only [← pow_mul] using hh
  exact (error_order atTop s.t s.t_zero s.Y s.Y_orbit s.X s.X_zero).trans hu

theorem rhs_quartic (s : Competitor C₀) : s.rhs =O[atTop] (fun n => s.t n ^ 4) :=
  s.rhs_z.trans s.z_quartic

noncomputable def sumUpper (s : Competitor C₀) (n : ℕ) : Small 6 :=
  Phi (s.rhs n) - (s.t n ^ 4) • fourth (fun j => s.Y j n) -
    Phi (quad (s.t n) (fun j => s.Y j n) (s.X n))

theorem sum_necessary (s : Competitor C₀) : ∀ᶠ n in atTop,
    (s.t n ^ 3) • (∑ j : Fin 3, s.Y j n) ≤ s.sumUpper n := by
  filter_upwards [s.bound] with n hn
  have hh := Phi_mono (necessary C₀ (s.t n) (fun j => s.Y j n) (s.X n) hn)
  rw [variation_zero (s.X n) (s.X_skew n)] at hh
  have hu : upper C₀ (s.t n) (fun j => s.Y j n) (s.X n) =
      s.rhs n - compressedLinear (s.L n + s.N n) - quad (s.t n) (fun j => s.Y j n) (s.X n) := rfl
  rw [hu,map_sub Phi,map_sub Phi] at hh
  simp only [L,N] at hh
  rw [Phi_family (s.t n) (fun j => s.Y j n)
    (fun j => LowerFamilies.orbit_hermitian j _ (s.Y_orbit j n))] at hh
  have he : Phi (s.rhs n) -
      ((s.t n ^ 3) • (∑ j : Fin 3, s.Y j n) + (s.t n ^ 4) • fourth (fun j => s.Y j n)) -
        Phi (quad (s.t n) (fun j => s.Y j n) (s.X n)) =
      s.sumUpper n - (s.t n ^ 3) • (∑ j : Fin 3, s.Y j n) := by
    unfold sumUpper
    abel
  rw [he] at hh
  exact sub_nonneg.mp hh

theorem sum_upper_quartic (s : Competitor C₀) :
    s.sumUpper =O[atTop] (fun n => s.t n ^ 4) := by
  have hfirst := (Phi.isBigO_comp s.rhs atTop).trans s.rhs_quartic
  have hfourth : (fun n => (s.t n ^ 4) • fourth (fun j => s.Y j n)) =O[atTop]
      (fun n => s.t n ^ 4) := by
    simpa only [smul_eq_mul,mul_one] using
      (isBigO_refl (fun n => s.t n ^ 4) atTop).smul (fourth_bounded atTop s.Y s.Y_orbit)
  have hquad := (Phi.isBigO_comp
    (fun n => quad (s.t n) (fun j => s.Y j n) (s.X n)) atTop).trans s.quad_quartic
  exact (hfirst.sub hfourth).sub hquad

theorem sum_upper_zero (s : Competitor C₀) :
    Tendsto (fun n => (s.t n ^ 3)⁻¹ • s.sumUpper n) atTop (𝓝 0) :=
  divide_tendsto atTop s.t (fun n => ne_of_gt (s.t_pos n)) s.t_zero s.sumUpper 3 1
    (by decide) s.sum_upper_quartic

theorem forced_sum (s : Competitor C₀) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (Y₀ : Fin 3 → Small 6) (hy : ∀ j, Y₀ j ∈ LowerFamilies.orbit j)
    (hl : ∀ j, Tendsto (fun n => s.Y j (φ n)) atTop (𝓝 (Y₀ j))) :
    ∑ j : Fin 3, Y₀ j = 0 := by
  have hs : Tendsto (fun n => ∑ j : Fin 3, s.Y j (φ n)) atTop (𝓝 (∑ j : Fin 3, Y₀ j)) := by
    simpa only [Fin.sum_univ_three] using ((hl 0).add (hl 1)).add (hl 2)
  have hn := s.sum_upper_zero.comp hφ
  have he : ∀ᶠ n in atTop, (∑ j : Fin 3, s.Y j (φ n)) ≤
      (s.t (φ n) ^ 3)⁻¹ • s.sumUpper (φ n) := by
    filter_upwards [hφ.eventually s.sum_necessary] with n hh
    exact divide_le _ (s.t_pos (φ n)) 3 _ _ hh
  have hle : (∑ j : Fin 3, Y₀ j) ≤ 0 := le_of_tendsto_of_tendsto hs hn he
  exact nonpos_trace_zero _ hle (trace_sum_zero Y₀ hy)
end Proof.LowerCompetitors.Competitor
