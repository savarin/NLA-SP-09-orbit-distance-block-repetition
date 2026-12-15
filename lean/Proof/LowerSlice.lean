/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCompactness
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
/-! Small exponential coordinates before the gauge-fixed slice, paper Sections 3 and 6. -/

@[expose] public section
namespace Proof.LowerSlice
open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat := Matrix ι ι ℂ

theorem exp_derivative : HasStrictFDerivAt (NormedSpace.exp : Mat (ι := ι) → Mat)
    (ContinuousLinearEquiv.refl ℝ (Mat (ι := ι)) : Mat →L[ℝ] Mat) 0 :=
  hasStrictFDerivAt_exp_zero

noncomputable def expChart : OpenPartialHomeomorph (Mat (ι := ι)) (Mat (ι := ι)) :=
  (exp_derivative (ι := ι)).toOpenPartialHomeomorph
    NormedSpace.exp

noncomputable def localLog : Mat (ι := ι) → Mat (ι := ι) :=
  (exp_derivative (ι := ι)).localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℝ _) 0

theorem localLog_one : localLog (1 : Mat (ι := ι)) = 0 := by
  have h := (exp_derivative (ι := ι)).localInverse_apply_image
  simpa [localLog, NormedSpace.exp_zero] using h

theorem localLog_tendsto : Tendsto (localLog (ι := ι)) (𝓝 1) (𝓝 0) := by
  have h := (exp_derivative (ι := ι)).localInverse_tendsto
  simpa [localLog, NormedSpace.exp_zero] using h

theorem exp_localLog : ∀ᶠ U : Mat (ι := ι) in 𝓝 1,
    NormedSpace.exp (localLog U) = U := by
  have h := (exp_derivative (ι := ι)).eventually_right_inverse
  simpa [localLog, NormedSpace.exp_zero] using h

theorem localLog_exp : ∀ᶠ X : Mat (ι := ι) in 𝓝 0,
    localLog (NormedSpace.exp X) = X := by
  exact (exp_derivative (ι := ι)).eventually_left_inverse

/-- A sufficiently small unitary has a small skew-Hermitian logarithm. No rate is imposed. -/
theorem localLog_skew : ∀ᶠ U : Mat (ι := ι) in 𝓝 1,
    Uᴴ * U = 1 → (localLog U)ᴴ = -localLog U := by
  let : NormedAlgebra ℚ (Mat (ι := ι)) := .restrictScalars ℚ ℂ _
  have hs : Tendsto (fun U : Mat (ι := ι) => (localLog U)ᴴ) (𝓝 1) (𝓝 0) := by
    simpa only [Matrix.star_eq_conjTranspose, star_zero] using localLog_tendsto.star
  have hn : Tendsto (fun U : Mat (ι := ι) => -localLog U) (𝓝 1) (𝓝 0) := by
    simpa using localLog_tendsto.neg
  filter_upwards [exp_localLog, hs.eventually localLog_exp, hn.eventually localLog_exp]
    with U he hstar hneg hU
  have hexp : NormedSpace.exp ((localLog U)ᴴ) = NormedSpace.exp (-localLog U) := by
    have hu : NormedSpace.exp ((localLog U)ᴴ) * NormedSpace.exp (localLog U) = 1 := by
      rw [← Matrix.star_eq_conjTranspose, ← NormedSpace.star_exp, he]
      exact hU
    have hc := congrArg (fun M => M * NormedSpace.exp (-localLog U)) hu
    simpa only [Matrix.mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl (localLog U)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul] using hc
  exact hstar.symm.trans ((congrArg localLog hexp).trans hneg)

theorem localLog_derivative : HasStrictFDerivAt (localLog (ι := ι))
    (ContinuousLinearMap.id ℝ (Mat (ι := ι))) 1 := by
  simpa only [localLog, NormedSpace.exp_zero, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.coe_refl] using (exp_derivative (ι := ι)).to_localInverse

/-- A Hermitian exponential can be unitary near zero only at zero. -/
theorem selfadjoint_unitary_exp : ∀ᶠ H : Mat (ι := ι) in 𝓝 0,
    Hᴴ = H → (NormedSpace.exp H)ᴴ * NormedSpace.exp H = 1 → H = 0 := by
  have hc : Tendsto (NormedSpace.exp : Mat (ι := ι) → Mat) (𝓝 0) (𝓝 1) := by
    simpa only [NormedSpace.exp_zero] using (exp_derivative (ι := ι)).continuousAt.tendsto
  filter_upwards [localLog_exp, hc.eventually localLog_skew] with H hl hs hh hu
  have hn := hs hu
  rw [hl, hh] at hn
  have he : H + H = 0 := by
    calc H + H = -H + H := congrArg (fun M => M + H) hn
         _ = 0 := neg_add_cancel H
  have hz := congrArg (fun M : Mat (ι := ι) => (1 / 2 : ℂ) • M) he
  simpa only [smul_add, smul_zero, ← add_smul, show (1 / 2 + 1 / 2 : ℂ) = 1 by norm_num,
    one_smul] using hz

/-- Coordinates along an arbitrary unitary sequence converging to the identity. -/
theorem unitary_sequence_coordinates (U : ℕ → Mat (ι := ι))
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hlim : Tendsto U atTop (𝓝 1)) :
    ∃ X : ℕ → Mat (ι := ι), Tendsto X atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (X n)ᴴ = -X n ∧ NormedSpace.exp (X n) = U n := by
  refine ⟨fun n => localLog (U n), localLog_tendsto.comp hlim, ?_⟩
  filter_upwards [hlim.eventually localLog_skew, hlim.eventually exp_localLog] with n hs he
  exact ⟨hs (hU n), he⟩

/-- Recenter at a unitary reference point without assuming any convergence rate. -/
theorem centered_sequence_coordinates (U : ℕ → Mat (ι := ι)) (U₀ : Mat (ι := ι))
    (hU : ∀ n, (U n)ᴴ * U n = 1) (hU₀ : U₀ᴴ * U₀ = 1)
    (hlim : Tendsto U atTop (𝓝 U₀)) :
    ∃ X : ℕ → Mat (ι := ι), Tendsto X atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (X n)ᴴ = -X n ∧ NormedSpace.exp (X n) * U₀ = U n := by
  have h₀ : U₀ * U₀ᴴ = 1 := mul_eq_one_comm.mp hU₀
  have hv (n : ℕ) : (U n * U₀ᴴ)ᴴ * (U n * U₀ᴴ) = 1 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U n)ᴴ (U n), hU n, Matrix.one_mul, h₀]
  have hl : Tendsto (fun n => U n * U₀ᴴ) atTop (𝓝 1) := by
    simpa only [h₀] using hlim.mul_const U₀ᴴ
  obtain ⟨X, hx, he⟩ := unitary_sequence_coordinates (fun n => U n * U₀ᴴ) hv hl
  refine ⟨X, hx, ?_⟩
  filter_upwards [he] with n hn
  refine ⟨hn.1, ?_⟩
  rw [hn.2, Matrix.mul_assoc, hU₀, Matrix.mul_one]

end Proof.LowerSlice
