/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerHomogeneous
/-! Ordered-word lifting of the full four-input quadratic coefficient. -/
@[expose] public section
namespace Proof.LowerGramLift
open Matrix LowerTangent LowerAmplified UpperGeometry LowerSchurGeometry LowerLeadingInputs
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable def sums (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (Z : Fin 4 → Small 6) : Big 6 :=
  ∑ i : Fin 4, lift 6 (A i) (Z i)
noncomputable def ci (i : Fin 4) := inputX i * C - C * inputX i
noncomputable def u (i j : Fin 4) := inputX i * inputN j - inputN i * inputX j +
  (1 / 2 : ℂ) • (inputX i * ci j - ci i * inputX j)
noncomputable def coefficient (i j : Fin 4) : ℂ :=
  trace (rho * ((inputM i)ᴴ * inputM j)) + trace (rho * (Dᴴ * u i j)) +
    trace (rho * (u i j)ᴴ * D) +
      (13 / 23 : ℂ) * trace (rho * (h (inputM i) * F * h (inputM j)))

theorem weighted_lift (A : Matrix (Fin 3) (Fin 3) ℂ) (W : Small 6) :
    trace (blockRepeat 6 rho * lift 6 A W) = trace (rho * A) * trace W := by
  rw [← lift_one]
  simp only [lift_mul,Matrix.one_mul]
  simp only [lift_eq_kronecker,trace_kronecker]
  ring

theorem remove_E (B : Big 6) :
    trace (blockRepeat 6 rho * (Em 6 * B * Em 6)) = trace (blockRepeat 6 rho * B) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,LowerPartialTrace.rho_Em]
  rw [trace_mul_comm _ (Em 6),← Matrix.mul_assoc,LowerPartialTrace.Em_rho]

theorem sums_mul (A B : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (Z : Fin 4 → Small 6) :
    sums A Z * sums B Z = ∑ i : Fin 4, ∑ j : Fin 4,
      lift 6 (A i * B j) (Z i * Z j) := by
  unfold sums
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,lift_mul]

theorem first_eq (Z : Fin 4 → Small 6) :
    sums inputL Z + sums inputN Z + LowerSchurFamily.commutator (sums inputX Z) =
      sums inputM Z := by
  simp only [sums,map_sum,← Finset.sum_add_distrib,total_lift]

theorem comm_eq (Z : Fin 4 → Small 6) :
    LowerSchurFamily.commutator (sums inputX Z) = sums ci Z := by
  simp only [sums,map_sum,comm_lift,ci]

theorem second_eq (Z : Fin 4 → Small 6) :
    (sums inputX Z * sums inputN Z - sums inputN Z * sums inputX Z) +
      (1 / 2 : ℂ) • (sums inputX Z * LowerSchurFamily.commutator (sums inputX Z) -
        LowerSchurFamily.commutator (sums inputX Z) * sums inputX Z) =
      ∑ i : Fin 4, ∑ j : Fin 4, lift 6 (u i j) (Z i * Z j) := by
  rw [comm_eq]
  simp only [sums_mul,u,lift_add,lift_sub,lift_smul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.smul_sum,smul_sub]

theorem linear_sum (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (Z : Fin 4 → Small 6)
    (hz : ∀ i, (Z i)ᴴ = Z i) : linear 6 (sums A Z) = sums (fun i => h (A i)) Z := by
  change LowerFamilyJets.hMap (sums A Z) = _
  simp only [sums,map_sum]
  congr 1
  funext i
  exact hBig_lift 6 (A i) (Z i) (hz i)

theorem star_sum (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (Z : Fin 4 → Small 6)
    (hz : ∀ i, (Z i)ᴴ = Z i) : (sums A Z)ᴴ = sums (fun i => (A i)ᴴ) Z := by
  simp only [sums,conjTranspose_sum,lift_star,hz]

theorem weighted_linear_word (A : Matrix (Fin 3) (Fin 3) ℂ)
    (Z W : Small 6) (hz : Zᴴ = Z) (hw : Wᴴ = W) :
    trace (blockRepeat 6 rho * linear 6 (lift 6 A (Z * W))) =
      (trace (rho * (Dᴴ * A)) + trace (rho * Aᴴ * D)) * trace (Z * W) := by
  change trace (blockRepeat 6 rho * ((blockRepeat 6 D)ᴴ * lift 6 A (Z * W) +
    (lift 6 A (Z * W))ᴴ * blockRepeat 6 D)) = _
  simp only [← lift_one]
  simp only [lift_star,lift_mul,Matrix.one_mul,Matrix.mul_one,
    conjTranspose_one,conjTranspose_mul,hz,hw,Matrix.mul_add,trace_add]
  simp only [lift_eq_kronecker,trace_kronecker]
  rw [trace_mul_comm W Z]
  simp only [Matrix.mul_assoc]
  ring

theorem expansion (Z : Fin 4 → Small 6) (hz : ∀ i, (Z i)ᴴ = Z i) :
    trace (blockRepeat 6 rho * LowerSchurGeometry.quadratic 6 (sums inputM Z)
      (∑ i : Fin 4, ∑ j : Fin 4, lift 6 (u i j) (Z i * Z j))) =
        ∑ i : Fin 4, ∑ j : Fin 4, coefficient i j * trace (Z i * Z j) := by
  rw [LowerSchurGeometry.quadratic,remove_E]
  simp only [Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul]
  rw [star_sum _ _ hz,sums_mul,linear_sum _ _ hz]
  have hf : (sums (fun i => h (inputM i)) Z) * Fm 6 * sums (fun i => h (inputM i)) Z =
      ∑ i : Fin 4, ∑ j : Fin 4,
        lift 6 (h (inputM i) * F * h (inputM j)) (Z i * Z j) := by
    simp only [sums,Finset.sum_mul,Finset.mul_sum,Fm,← lift_one,lift_mul,
      Matrix.mul_one]
    exact Finset.sum_comm
  rw [hf]
  change _ + trace (blockRepeat 6 rho * LowerFamilyJets.hMap _) + _ = _
  simp only [map_sum,Finset.mul_sum,trace_sum,weighted_lift,
    coefficient,
    Finset.sum_add_distrib,Finset.mul_sum,add_mul,mul_assoc]
  change _ + (∑ i : Fin 4, ∑ j : Fin 4, trace (blockRepeat 6 rho *
    linear 6 (lift 6 (u i j) (Z i * Z j)))) + _ = _
  simp only [weighted_linear_word _ _ _ (hz _) (hz _),add_mul,
    Finset.sum_add_distrib,smul_eq_mul,Finset.mul_sum,Matrix.mul_assoc]
  ring
end Proof.LowerGramLift
