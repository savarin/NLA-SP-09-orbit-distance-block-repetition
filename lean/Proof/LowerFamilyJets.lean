/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerPhi
/-! Exact polynomial jets and weighted linear cancellations on the compact list orbits. -/
@[expose] public section
namespace Proof.LowerFamilyJets
open Matrix Filter Asymptotics LowerTangent LowerAmplified LowerFamilies LowerBridge LowerPhi
open UpperGeometry LowerStationarity LowerSchurGeometry
open scoped Topology Matrix.Norms.L2Operator

noncomputable def Lpos : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![RigidityCertificate.MatrixUnits.unit 0 0,RigidityCertificate.MatrixUnits.unit 1 1,0]
noncomputable def Npos : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![0,0,refR * RigidityCertificate.MatrixUnits.unit 0 0 * refR]
noncomputable def pos (j : Fin 3) := Lpos j + Npos j
noncomputable def coeff : Fin 3 → Fin 3 → ℂ :=
  ![fun j => etaCoeff j * (bCoeff j : ℂ),fun j => 1 / (dCoeff j : ℂ),
    fun j => (eCoeff j : ℂ) / (dCoeff j : ℂ)]
def degree : Fin 3 → ℕ := ![2,1,4]
@[simp] theorem degree_zero : degree 0 = 2 := rfl
@[simp] theorem degree_one : degree 1 = 1 := rfl
@[simp] theorem degree_two : degree 2 = 4 := rfl
@[simp] theorem lift_zero (H : Small 6) : lift 6 0 H = 0 := by ext p q; simp
noncomputable def Lk (k : Fin 3) (Y : Fin 3 → Small 6) : Big 6 :=
  ∑ j : Fin 3, lift 6 (coeff k j • Lpos j) ((Y j) ^ degree k)
noncomputable def Nk (k : Fin 3) (Y : Fin 3 → Small 6) : Big 6 :=
  ∑ j : Fin 3, lift 6 (coeff k j • Npos j) ((Y j) ^ degree k)

theorem lift_scalar_right (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small 6) (c : ℂ) :
    lift 6 A (c • H) = lift 6 (c • A) H := by
  ext p q
  simp only [lift_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem left_positions (t : ℝ) (Y : Fin 3 → Small 6) :
    left t Y = ∑ j : Fin 3, lift 6 (Lpos j) (polynomial j t (Y j)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [left,pack,Lpos,Fin.sum_univ_three,lift_apply,RigidityCertificate.MatrixUnits.unit]

theorem right_positions (t : ℝ) (Y : Fin 3 → Small 6) :
    right t Y = ∑ j : Fin 3, lift 6 (Npos j) (polynomial j t (Y j)) := by
  have he : rightRaw t Y = lift 6 (RigidityCertificate.MatrixUnits.unit 0 0)
      (polynomial 2 t (Y 2)) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    fin_cases a <;> fin_cases b <;>
      simp [rightRaw,pack,lift_apply,RigidityCertificate.MatrixUnits.unit]
  rw [right,he,reflected_lift]
  simp [Npos,Fin.sum_univ_three]

theorem polynomial_jet (j : Fin 3) (t : ℝ) (Y : Small 6) :
    polynomial j t Y =
      (t ^ 2) • (coeff 0 j • Y ^ 2) + (t ^ 3) • (coeff 1 j • Y) +
        (t ^ 4) • (coeff 2 j • Y ^ 4) := by
  ext i a
  simp only [polynomial,coeff,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  push_cast
  ring

theorem left_jet (t : ℝ) (Y : Fin 3 → Small 6) :
    left t Y = (t ^ 2) • Lk 0 Y + (t ^ 3) • Lk 1 Y + (t ^ 4) • Lk 2 Y := by
  rw [left_positions]
  simp only [polynomial_jet,map_add,map_smul,lift_scalar_right,Lk,
    degree_zero,degree_one,degree_two,pow_one]
  simp only [← Finset.smul_sum,Finset.sum_add_distrib]

theorem right_jet (t : ℝ) (Y : Fin 3 → Small 6) :
    right t Y = (t ^ 2) • Nk 0 Y + (t ^ 3) • Nk 1 Y + (t ^ 4) • Nk 2 Y := by
  rw [right_positions]
  simp only [polynomial_jet,map_add,map_smul,lift_scalar_right,Nk,
    degree_zero,degree_one,degree_two,pow_one]
  simp only [← Finset.smul_sum,Finset.sum_add_distrib]

theorem position_trace (j : Fin 3) : trace (rho * Dᴴ * pos j) =
    ![(153 - 45 * iSqrt3) / 364,(225 - 135 * iSqrt3) / 364,
      (153 - 45 * iSqrt3) / 364] j := by
  rw [rhoDStar_eq]
  fin_cases j <;>
    norm_num [pos,Lpos,Npos,rhoDStarHint,refR_eq,RigidityCertificate.MatrixUnits.unit,
      Matrix.single,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMul,dotProduct,
      Matrix.of_apply,
      Matrix.vecHead,Matrix.vecTail,q2,q5,iSqrt3] <;> upper_roots

theorem trace_h_scalar (A : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) :
    trace (rho * h (c • A)) = c * trace (rho * Dᴴ * A) +
      star c * star (trace (rho * Dᴴ * A)) := by
  have hs : trace (rho * Aᴴ * D) = star (trace (rho * Dᴴ * A)) := by
    calc trace (rho * Aᴴ * D) = trace ((Aᴴ * D) * rho) := by
           rw [Matrix.mul_assoc,trace_mul_comm]
         _ = trace ((rho * Dᴴ * A)ᴴ) := by
           simp only [conjTranspose_mul,conjTranspose_conjTranspose,rho_star,Matrix.mul_assoc]
         _ = _ := trace_conjTranspose _
  simp only [h,conjTranspose_smul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,← Matrix.mul_assoc,hs]

theorem weighted_coeff (k j : Fin 3) : trace (rho * h (coeff k j • pos j)) =
    ![0,1,(eCoeff j : ℂ)] k := by
  rw [trace_h_scalar,position_trace]
  fin_cases k <;> fin_cases j <;>
    norm_num [coeff,etaCoeff,bCoeff,dCoeff,eCoeff,kappa,kDiag,iSqrt3] <;> upper_roots

noncomputable def hMap : Big 6 →L[ℝ] Big 6 where
  toFun := LowerSchurGeometry.linear 6
  map_add' A B := by
    simp only [LowerSchurGeometry.linear,Matrix.mul_add,Matrix.add_mul,conjTranspose_add]
    abel
  map_smul' r A := by
    simp only [LowerSchurGeometry.linear,conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,star_trivial,smul_add,RingHom.id_apply]
  cont := by unfold LowerSchurGeometry.linear; fun_prop

noncomputable def compressedLinear : Big 6 →L[ℝ] Big 6 where
  toFun A := Em 6 * hMap A * Em 6
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' r A := by simp
  cont := by fun_prop

noncomputable def fourth (Y : Fin 3 → Small 6) : Small 6 :=
  ∑ j : Fin 3, (eCoeff j : ℂ) • (Y j) ^ 4

theorem paired (k : Fin 3) (Y : Fin 3 → Small 6) : Lk k Y + Nk k Y =
    ∑ j : Fin 3, lift 6 (coeff k j • pos j) ((Y j) ^ degree k) := by
  simp only [Lk,Nk,pos,smul_add,lift_add,Finset.sum_add_distrib]

theorem Phi_paired (k : Fin 3) (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    Phi (hMap (Lk k Y + Nk k Y)) = ∑ j : Fin 3,
      (![0,1,(eCoeff j : ℂ)] k) • (Y j) ^ degree k := by
  change (Phi.comp hMap) (Lk k Y + Nk k Y) = _
  rw [paired,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Phi (LowerSchurGeometry.linear 6 (lift 6 (coeff k j • pos j)
    ((Y j) ^ degree k))) = _
  rw [Phi_linear_lift _ _ (by simp only [conjTranspose_pow,hh]),weighted_coeff]

theorem Phi_paired_zero (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    Phi (hMap (Lk 0 Y + Nk 0 Y)) = 0 := by
  simpa using Phi_paired 0 Y hh

theorem Phi_paired_one (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    Phi (hMap (Lk 1 Y + Nk 1 Y)) = ∑ j : Fin 3, Y j := by
  simpa using Phi_paired 1 Y hh

theorem Phi_paired_two (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    Phi (hMap (Lk 2 Y + Nk 2 Y)) = fourth Y := by
  simpa [fourth] using Phi_paired 2 Y hh

theorem Phi_family (t : ℝ) (Y : Fin 3 → Small 6) (hh : ∀ j, (Y j)ᴴ = Y j) :
    Phi (compressedLinear (left t Y + right t Y)) =
      (t ^ 3) • (∑ j : Fin 3, Y j) + (t ^ 4) • fourth Y := by
  have he : left t Y + right t Y =
      (t ^ 2) • (Lk 0 Y + Nk 0 Y) + (t ^ 3) • (Lk 1 Y + Nk 1 Y) +
        (t ^ 4) • (Lk 2 Y + Nk 2 Y) := by
    rw [left_jet,right_jet]
    module
  change Phi (Em 6 * hMap (left t Y + right t Y) * Em 6) = _
  rw [Phi_compress]
  change (Phi.comp hMap) (left t Y + right t Y) = _
  rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  change (t ^ 2) • Phi (hMap (Lk 0 Y + Nk 0 Y)) +
      (t ^ 3) • Phi (hMap (Lk 1 Y + Nk 1 Y)) +
        (t ^ 4) • Phi (hMap (Lk 2 Y + Nk 2 Y)) = _
  rw [Phi_paired_zero Y hh,Phi_paired_one Y hh,Phi_paired_two Y hh,smul_zero,zero_add]

theorem trace_orbit (j : Fin 3) (Y : Small 6) (hy : Y ∈ orbit j) :
    trace Y = trace (listMatrix j) := by
  obtain ⟨U,hu,rfl⟩ := hy
  rw [trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem trace_sum_zero (Y : Fin 3 → Small 6) (hy : ∀ j, Y j ∈ orbit j) :
    trace (∑ j : Fin 3, Y j) = 0 := by
  rw [trace_sum]
  trans ∑ j : Fin 3, trace (listMatrix j)
  · apply Finset.sum_congr rfl
    intro j _
    exact trace_orbit j (Y j) (hy j)
  · norm_num [listMatrix,Matrix.trace,lists,Fin.sum_univ_succ]

theorem psi_family (t : ℝ) (Y : Fin 3 → Small 6) (hy : ∀ j, Y j ∈ orbit j) :
    LowerWeighted.psi (compressedLinear (left t Y + right t Y)) =
      (t ^ 4) * (trace (fourth Y)).re := by
  rw [psi_eq,Phi_family t Y (fun j => orbit_hermitian j _ (hy j))]
  simp only [trace_add,trace_smul,trace_sum_zero Y hy,smul_zero,zero_add,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem orbit_norm (j : Fin 3) (Y : Small 6) (hy : Y ∈ orbit j) : ‖Y‖ ≤ ‖listMatrix j‖ := by
  obtain ⟨U,hu,rfl⟩ := hy
  exact LowerCompactness.norm_conjugate_le U hu _

variable {α : Type*}
theorem orbit_bounded (l : Filter α) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ orbit j) (j : Fin 3) :
    Y j =O[l] (fun _ : α => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨‖listMatrix j‖,Eventually.of_forall ?_⟩
  intro a
  simpa only [norm_one,mul_one] using orbit_norm j (Y j a) (hy j a)

theorem lifted_coefficient_bounded (l : Filter α) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ orbit j) (A : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) (p : ℕ) :
    (fun a => ∑ j : Fin 3, lift 6 (A j) ((Y j a) ^ p)) =O[l] (fun _ : α => (1 : ℝ)) := by
  have hp (j : Fin 3) : (fun a => (Y j a) ^ p) =O[l] (fun _ : α => (1 : ℝ)) := by
    simpa only [one_pow] using (orbit_bounded l Y hy j).pow p
  have hl (j : Fin 3) : (fun a => lift 6 (A j) ((Y j a) ^ p)) =O[l] (fun _ : α => (1 : ℝ)) :=
    ((lift 6 (A j)).isBigO_comp _ l).trans (hp j)
  simpa only [Fin.sum_univ_three] using ((hl 0).add (hl 1)).add (hl 2)

theorem Lk_bounded (l : Filter α) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ orbit j) (k : Fin 3) :
    (fun a => Lk k (fun j => Y j a)) =O[l] (fun _ : α => (1 : ℝ)) :=
  lifted_coefficient_bounded l Y hy (fun j => coeff k j • Lpos j) (degree k)

theorem Nk_bounded (l : Filter α) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ orbit j) (k : Fin 3) :
    (fun a => Nk k (fun j => Y j a)) =O[l] (fun _ : α => (1 : ℝ)) :=
  lifted_coefficient_bounded l Y hy (fun j => coeff k j • Npos j) (degree k)

theorem power_dominated (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (p q : ℕ) (hqp : q ≤ p) : (fun a => t a ^ p) =O[l] (fun a => t a ^ q) := by
  simpa only [one_pow,one_mul,← pow_add,Nat.sub_add_cancel hqp] using
    ((ht.isBigO_one ℝ).pow (p - q)).mul (isBigO_refl (fun a => t a ^ q) l)

theorem left_order (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ orbit j) :
    (fun a => left (t a) (fun j => Y j a)) =O[l] (fun a => t a ^ 2) := by
  have h (k : Fin 3) (p : ℕ) (hp : 2 ≤ p) :
      (fun a => (t a ^ p) • Lk k (fun j => Y j a)) =O[l] (fun a => t a ^ 2) := by
    simpa only [smul_eq_mul,mul_one] using
      (power_dominated l t ht p 2 hp).smul (Lk_bounded l Y hy k)
  simp_rw [left_jet]
  exact ((h 0 2 le_rfl).add (h 1 3 (by decide))).add (h 2 4 (by decide))

theorem right_order (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ orbit j) :
    (fun a => right (t a) (fun j => Y j a)) =O[l] (fun a => t a ^ 2) := by
  have h (k : Fin 3) (p : ℕ) (hp : 2 ≤ p) :
      (fun a => (t a ^ p) • Nk k (fun j => Y j a)) =O[l] (fun a => t a ^ 2) := by
    simpa only [smul_eq_mul,mul_one] using
      (power_dominated l t ht p 2 hp).smul (Nk_bounded l Y hy k)
  simp_rw [right_jet]
  exact ((h 0 2 le_rfl).add (h 1 3 (by decide))).add (h 2 4 (by decide))

noncomputable def traceReMap : Small 6 →L[ℝ] ℝ where
  toFun A := (trace A).re
  map_add' A B := by simp
  map_smul' r A := by simp
  cont := by fun_prop

theorem fourth_bounded (l : Filter α) (Y : Fin 3 → α → Small 6)
    (hy : ∀ j a, Y j a ∈ orbit j) :
    (fun a => fourth (fun j => Y j a)) =O[l] (fun _ : α => (1 : ℝ)) := by
  have hp (j : Fin 3) : (fun a => (eCoeff j : ℂ) • (Y j a) ^ 4) =O[l]
      (fun _ : α => (1 : ℝ)) := by
    have h4 : (fun a => (Y j a) ^ 4) =O[l] (fun _ : α => (1 : ℝ)) := by
      simpa only [one_pow] using (orbit_bounded l Y hy j).pow 4
    exact h4.const_smul_left (eCoeff j : ℂ)
  simpa only [fourth,Fin.sum_univ_three] using ((hp 0).add (hp 1)).add (hp 2)

theorem psi_family_order (l : Filter α) (t : α → ℝ)
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ orbit j) :
    (fun a => LowerWeighted.psi (compressedLinear
      (left (t a) (fun j => Y j a) + right (t a) (fun j => Y j a)))) =O[l]
      (fun a => t a ^ 4) := by
  have hb : (fun a => traceReMap (fourth (fun j => Y j a))) =O[l]
      (fun _ : α => (1 : ℝ)) :=
    (traceReMap.isBigO_comp _ l).trans (fourth_bounded l Y hy)
  have he (a : α) : LowerWeighted.psi (compressedLinear
      (left (t a) (fun j => Y j a) + right (t a) (fun j => Y j a))) =
      t a ^ 4 * traceReMap (fourth (fun j => Y j a)) := psi_family _ _ (fun j => hy j a)
  simp_rw [he]
  simpa only [mul_one] using (isBigO_refl (fun a => t a ^ 4) l).mul hb
end Proof.LowerFamilyJets
