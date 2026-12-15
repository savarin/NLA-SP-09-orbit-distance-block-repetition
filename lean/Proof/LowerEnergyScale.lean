/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerQuadraticError
/-! Actual energy scales obtained from transverse control, before a flat quadratic rate. -/
@[expose] public section
namespace Proof.LowerCompetitors.Competitor
open Matrix Filter Asymptotics LowerTangent LowerQuadraticError LowerSchurFamily LowerFamilyJets
open scoped Topology Matrix.Norms.L2Operator
variable {C₀ : ℝ}

theorem t2_f (s : Competitor C₀) : (fun n => s.t n ^ 2) =O[atTop] s.f :=
  left_sum_dom atTop _ _ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
theorem r_w (s : Competitor C₀) : s.r =O[atTop] s.w :=
  left_sum_dom atTop _ _ s.r_nonneg (fun _ => sq_nonneg _)
theorem t2_w (s : Competitor C₀) : (fun n => s.t n ^ 2) =O[atTop] s.w :=
  right_sum_dom atTop _ _ s.r_nonneg (fun _ => sq_nonneg _)
theorem r2_r (s : Competitor C₀) : (fun n => s.r n ^ 2) =O[atTop] s.r := by
  simpa only [pow_one] using power_dominated atTop s.r s.r_zero 2 1 (by decide)
theorem f_w (s : Competitor C₀) : s.f =O[atTop] s.w := s.t2_w.add (s.r2_r.trans s.r_w)

theorem X_w (s : Competitor C₀) : s.X =O[atTop] s.w := by
  have he : s.X = (fun n => s.A n + s.S n) := funext s.split
  rw [he]
  exact (s.A_order.trans s.r_w).add (s.S_order.trans s.f_w)

theorem scale_w (s : Competitor C₀) : (fun n => scale (s.t n) (s.X n)) =O[atTop] s.w :=
  s.X_w.norm_left.add s.t2_w

theorem L_f (s : Competitor C₀) : s.L =O[atTop] s.f := s.L_order.trans s.t2_f
theorem N_f (s : Competitor C₀) : s.N =O[atTop] s.f := s.N_order.trans s.t2_f

theorem mixed_z (s : Competitor C₀) :
    (fun n => mixedScale (s.r n) (s.f n)) =O[atTop] s.z := by
  refine isBigO_iff.mpr ⟨3,?_⟩
  filter_upwards [s.r_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hr := s.r_nonneg n
  have hmix : 0 ≤ mixedScale (s.r n) (s.f n) :=
    add_nonneg (mul_nonneg hr (s.f_nonneg n)) (sq_nonneg _)
  simp only [Real.norm_eq_abs,abs_of_nonneg hmix,abs_of_nonneg (s.z_nonneg n)]
  have hrr : s.r n ^ 2 ≤ s.r n := by
    simpa only [← pow_two,one_mul] using mul_le_mul_of_nonneg_right hn.le hr
  have hcross := mul_le_mul_of_nonneg_left hrr (sq_nonneg (s.t n))
  have hfour := mul_le_mul_of_nonneg_right hn.le (pow_nonneg hr 3)
  dsimp only [mixedScale,f,z]
  nlinarith [sq_nonneg (s.t n),pow_nonneg hr 3]

theorem cube_z (s : Competitor C₀) : (fun n => s.w n ^ 3) =O[atTop] s.z := by
  have ht2 : Tendsto (fun n => s.t n ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using s.t_zero.pow 2
  refine isBigO_iff.mpr ⟨6,?_⟩
  filter_upwards [s.r_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hr1 ht1
  have hr := s.r_nonneg n
  have ht := sq_nonneg (s.t n)
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (s.w_nonneg n) 3),
    abs_of_nonneg (s.z_nonneg n)]
  have hrr : s.r n ^ 2 ≤ s.r n := by
    simpa only [← pow_two,one_mul] using mul_le_mul_of_nonneg_right hr1.le hr
  have htt : (s.t n ^ 2) ^ 2 ≤ s.t n ^ 2 := by
    simpa only [← pow_two,one_mul] using mul_le_mul_of_nonneg_right ht1.le ht
  have hcross1 := mul_le_mul_of_nonneg_right hrr ht
  have hcross2 := mul_le_mul_of_nonneg_left htt hr
  have hsix := mul_le_mul_of_nonneg_right ht1.le (sq_nonneg (s.t n ^ 2))
  dsimp only [w,z]
  nlinarith [pow_nonneg hr 3]

theorem t4_z (s : Competitor C₀) : (fun n => s.t n ^ 4) =O[atTop] s.z := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro n
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (s.t_pos n).le 4),
    abs_of_nonneg (s.z_nonneg n)]
  dsimp only [z]
  nlinarith [mul_nonneg (sq_nonneg (s.t n)) (s.r_nonneg n),pow_nonneg (s.r_nonneg n) 3]

theorem error_z (s : Competitor C₀) :
    (fun n => error (s.t n) (fun j => s.Y j n) (s.X n)) =O[atTop] s.z :=
  (error_order atTop s.t s.t_zero s.Y s.Y_orbit s.X s.X_zero).trans
    ((s.scale_w.pow 3).trans s.cube_z)

noncomputable def pureQ (s : Competitor C₀) (n : ℕ) : Big 6 :=
  LowerSchurGeometry.quadratic 6 (commutator (s.A n)) (pureJ (s.A n))
noncomputable def deltaQ (s : Competitor C₀) (n : ℕ) : Big 6 :=
  quad (s.t n) (fun j => s.Y j n) (s.X n) - s.pureQ n

theorem deltaQ_z (s : Competitor C₀) : s.deltaQ =O[atTop] s.z := by
  have he : s.deltaQ = (fun n => quad (s.t n) (fun j => s.Y j n) (s.A n + s.S n) - s.pureQ n) := by
    funext n
    rw [deltaQ,s.split]
  rw [he]
  exact (quad_error_order atTop s.r s.f s.r_nonneg s.f_nonneg s.t s.Y s.A s.S
    s.A_order s.S_order s.L_f s.N_f).trans s.mixed_z

noncomputable def rhs (s : Competitor C₀) (n : ℕ) : Big 6 :=
  ((C₀ * s.t n ^ 5 : ℝ) : ℂ) •
    ((LowerSchurFamily.test (s.t n) (fun j => s.Y j n) (s.X n))ᴴ *
      LowerSchurFamily.test (s.t n) (fun j => s.Y j n) (s.X n)) +
    algebraMap ℝ (Big 6) ‖error (s.t n) (fun j => s.Y j n) (s.X n)‖

theorem rhs_z (s : Competitor C₀) : s.rhs =O[atTop] s.z := by
  have hs : (fun n => C₀ * s.t n ^ 5) =O[atTop] s.z :=
    ((power_dominated atTop s.t s.t_zero 5 4 (by decide)).const_mul_left C₀).trans s.t4_z
  have hb := test_gram_bounded atTop s.t s.t_zero s.Y s.Y_orbit s.X s.X_zero
  have hfirst : (fun n => ((C₀ * s.t n ^ 5 : ℝ) : ℂ) •
      ((LowerSchurFamily.test (s.t n) (fun j => s.Y j n) (s.X n))ᴴ *
        LowerSchurFamily.test (s.t n) (fun j => s.Y j n) (s.X n))) =O[atTop] s.z := by
    have hh := hs.smul hb
    simpa only [real_smul_big,smul_eq_mul,mul_one] using hh
  have hi : (fun _ : ℕ => (1 : Big 6)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Big 6)) atTop (𝓝 1)).isBigO_one ℝ
  have hlast : (fun n => algebraMap ℝ (Big 6) ‖error (s.t n) (fun j => s.Y j n) (s.X n)‖)
      =O[atTop] s.z := by
    have hh := s.error_z.norm_left.smul hi
    simpa only [Algebra.algebraMap_eq_smul_one,smul_eq_mul,mul_one] using hh
  exact hfirst.add hlast
end Proof.LowerCompetitors.Competitor
