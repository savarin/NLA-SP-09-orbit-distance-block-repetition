/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerBridge
/-! The weighted one-sided norm estimate on the repeated reference face. -/
@[expose] public section
namespace Proof.LowerWeighted
open Matrix Filter Asymptotics LowerTangent LowerSchurGeometry UpperGeometry
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable def mass (T : Big 6) : ℝ := (trace (Tᴴ * T)).re

theorem mass_nonneg (T : Big 6) : 0 ≤ mass T :=
  (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self T).trace_nonneg).1

theorem mass_eq_zero (T : Big 6) : mass T = 0 ↔ T = 0 := by
  constructor
  · intro he
    have hp := RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self T).trace_nonneg
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext he hp.2)
  · rintro rfl; simp [mass]

theorem mass_smul (r : ℝ) (T : Big 6) : mass (r • T) = r ^ 2 * mass T := by
  simp only [mass, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The exact positive trace form controls the operator norm with a dimension-dependent constant. -/
theorem trace_coercive : ∃ K : ℝ, 0 < K ∧ ∀ T : Big 6, ‖T‖ ^ 2 ≤ K * mass T := by
  have hc : Continuous mass := by unfold mass; fun_prop
  have hn : (Metric.sphere (0 : Big 6) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨T₀, ht₀, hmin⟩ := (isCompact_sphere (0 : Big 6) 1).exists_isMinOn hn hc.continuousOn
  have ht : T₀ ≠ 0 := by intro h; simp [h] at ht₀
  have hp : 0 < mass T₀ := lt_of_le_of_ne (mass_nonneg T₀)
    (Ne.symm fun h => ht ((mass_eq_zero T₀).mp h))
  refine ⟨(mass T₀)⁻¹, inv_pos.mpr hp, ?_⟩
  intro T
  by_cases hz : T = 0
  · simp [hz, mass]
  have hnorm : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : ‖‖T‖⁻¹ • T‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ hnorm]
  have hmem : ‖T‖⁻¹ • T ∈ Metric.sphere (0 : Big 6) 1 := by simpa using hu
  have hb : mass T₀ ≤ mass (‖T‖⁻¹ • T) := hmin hmem
  rw [mass_smul] at hb
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖T‖)
  have he : (‖T‖⁻¹ ^ 2 * mass T) * ‖T‖ ^ 2 = mass T := by field_simp [hnorm]
  rw [he] at hh
  have hbound : ‖T‖ ^ 2 ≤ mass T / mass T₀ :=
    (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hh)
  simpa only [div_eq_mul_inv, mul_comm] using hbound

noncomputable def psi (A : Big 6) : ℝ := (trace (blockRepeat 6 rho * A)).re
noncomputable def psiMap : Big 6 →L[ℝ] ℝ where
  toFun := psi
  map_add' A B := by simp [psi,Matrix.mul_add]
  map_smul' r A := by simp [psi]
  cont := by unfold psi; fun_prop

theorem v_square : vProjection * vProjection = vProjection := by
  have hr : refR * refR = 1 := by simpa only [refR_star] using refR_unitary
  have hh : (1 - refR) * (1 - refR) = (1 - refR) + (1 - refR) := by
    noncomm_ring [hr]
  simp only [vProjection,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hh,smul_add]
  module

theorem v_E : vProjection * E = vProjection := by
  have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => Aᴴ) E_vProjection
  simpa only [conjTranspose_mul,E_star,vProjection_star] using h

noncomputable def P : Matrix (Fin 3) (Fin 3) ℂ := E - vProjection

theorem P_star : Pᴴ = P := by simp [P,E_star,vProjection_star]
theorem P_square : P * P = P := by
  unfold P
  noncomm_ring [E_idempotent,E_vProjection,v_E,v_square]

theorem P_pos : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  rwa [P_star,P_square] at h

theorem rho_split : rho = (5 / 28 : ℂ) • E + (18 / 28 : ℂ) • P := by
  unfold rho P
  module

theorem trace_projection_mul_nonneg (Q A : Big 6) (hq : Qᴴ = Q) (hi : Q * Q = Q)
    (ha : 0 ≤ A) : 0 ≤ (trace (Q * A)).re := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp ha).mul_mul_conjTranspose_same Q
  rw [hq] at hp
  have he : trace (Q * A * Q) = trace (Q * A) := by
    rw [trace_mul_comm,← Matrix.mul_assoc,hi]
  have ht := hp.trace_nonneg
  rw [he] at ht
  exact (RCLike.nonneg_iff.mp ht).1

theorem trace_lower (A : Big 6) (ha : 0 ≤ A) (he : Em 6 * A = A) :
    (5 / 28 : ℝ) * (trace A).re ≤ psi A := by
  have hps : (blockRepeat 6 P)ᴴ = blockRepeat 6 P := by rw [blockRepeat_conjTranspose,P_star]
  have hpi : blockRepeat 6 P * blockRepeat 6 P = blockRepeat 6 P := by
    rw [blockRepeat_mul,P_square]
  have hp := trace_projection_mul_nonneg (blockRepeat 6 P) A hps hpi ha
  change blockRepeat 6 E * A = A at he
  have hid : psi A = (5 / 28 : ℝ) * (trace A).re +
      (18 / 28 : ℝ) * (trace (blockRepeat 6 P * A)).re := by
    simp only [psi,rho_split,blockRepeat_add,blockRepeat_smul,Matrix.add_mul,
      Matrix.smul_mul,trace_add,trace_smul,he,smul_eq_mul,Complex.add_re,Complex.mul_re]
    norm_num
  rw [hid]
  nlinarith

theorem norm_positive_le_trace : ∃ K : ℝ, 0 < K ∧ ∀ A : Big 6,
    0 ≤ A → ‖A‖ ≤ K * (trace A).re := by
  obtain ⟨K,hk,hb⟩ := trace_coercive
  refine ⟨K,hk,?_⟩
  intro A ha
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  change ‖star B * B‖ ≤ K * (trace (Bᴴ * B)).re
  rw [CStarRing.norm_star_mul_self]
  simpa only [pow_two,mass] using hb B

theorem psi_E : psi (Em 6) = 6 := by
  simp only [psi,LowerPartialTrace.rho_Em]
  rw [blockRepeat_eq_kronecker,trace_kronecker,rho_trace]
  norm_num [Matrix.trace]

theorem one_sided : ∃ K : ℝ, 0 < K ∧ ∀ (H : Big 6) (a : ℝ),
    Hᴴ = H → Em 6 * H * Em 6 = H → psi H = 0 → 0 ≤ a →
    H ≤ algebraMap ℝ (Big 6) a → ‖H‖ ≤ K * a := by
  obtain ⟨K,hk,hkA⟩ := norm_positive_le_trace
  refine ⟨‖Em 6‖ + 168 / 5 * K + 1,by positivity,?_⟩
  intro H a hs he hz ha hb
  let A : Big 6 := (a : ℂ) • Em 6 - H
  have hA : 0 ≤ A := by
    have hh := star_left_conjugate_le_conjugate hb (Em 6)
    simp only [Matrix.star_eq_conjTranspose,Em_star,he,Algebra.algebraMap_eq_smul_one,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Em_square] at hh
    exact sub_nonneg.mpr hh
  have hEA : Em 6 * A = A := by
    have hEH : Em 6 * H = H := by
      calc Em 6 * H = Em 6 * (Em 6 * H * Em 6) := by rw [he]
           _ = H := by
             rw [← Matrix.mul_assoc (Em 6) (Em 6 * H),← Matrix.mul_assoc (Em 6) (Em 6),
               Em_square,he]
    simp only [A,Matrix.mul_sub,Matrix.mul_smul,Em_square,hEH]
  have hpsi : psi A = a * 6 := by
    change psiMap ((a : ℂ) • Em 6 - H) = a * 6
    have hs' : (a : ℂ) • Em 6 = a • Em 6 := by ext i j; simp [Complex.real_smul]
    rw [hs',map_sub,map_smul]
    change a * psi (Em 6) - psi H = a * 6
    rw [psi_E,hz,sub_zero]
  have ht := trace_lower A hA hEA
  rw [hpsi] at ht
  have hn := hkA A hA
  have hHA : H = (a : ℂ) • Em 6 - A := by unfold A; abel
  have hnH : ‖H‖ ≤ a * ‖Em 6‖ + ‖A‖ := by
    rw [hHA]
    exact (norm_sub_le _ _).trans (by simp [norm_smul,abs_of_nonneg ha])
  nlinarith [mul_le_mul_of_nonneg_left ht hk.le]
end Proof.LowerWeighted
