/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityMomentIdentity
public import Proof.RigidityGram0
public import Proof.RigidityGram1
public import Proof.RigidityGram2

/-! The rigidity lower bound from the exact trace certificate. -/

@[expose] public section

namespace Proof.RigidityCertificate.Lower

open Matrix RigidityWords RigidityTrace RigidityPolynomial RigidityProjections
open RigidityPositivity TraceInput MomentIdentity
open scoped ComplexOrder Matrix.Norms.L2Operator

theorem gram1_split : complexMatrix GramData1.gram = complexMatrix GramData1.rawGram +
    (GramData1.coordinateDenominator : ℂ) •
      vecMulVec (fun i => embed (GramData1.q i)) (star (fun i => embed (GramData1.q i))) := by
  ext i j
  simp [GramData1.gram, complexMatrix, vecMulVec_apply, embed_star]

theorem coordinateDenominator_pos : 0 < GramData1.coordinateDenominator := by decide +kernel

theorem distinguishedSum_ne_zero (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    distinguishedSum m U ≠ 0 := by
  intro hz
  have h := distinguished_trace m hm U hU
  rw [hz, normalizedTrace_zero] at h
  norm_num [GramData1.qTrace] at h

/-- The distinguished part of the middle moment is strictly positive below the norm bound. -/
theorem numerator_norm_sq_ge (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    351 ≤ ‖referenceNumerator m U‖ ^ 2 := by
  let : NeZero m := ⟨hm.ne'⟩
  by_contra hnot
  have hn : ‖referenceNumerator m U‖ ^ 2 < 351 := lt_of_not_ge hnot
  have hs : (351 : ℝ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) =
      (351 : ℂ) • 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply]
    rw [RCLike.real_smul_eq_coe_mul]
    norm_num
  have hH1 : (evaluate (letters m U) localizer1).PosDef := by
    rw [evaluate_localizer1]
    have hh := localizer_posDef (referenceNumerator m U) 351 hn
    rw [hs] at hh
    exact hh
  have hH2 : (evaluate (letters m U) localizer2).PosDef := by
    rw [evaluate_localizer2]
    have hh : ‖(referenceNumerator m U)ᴴ‖ ^ 2 < 351 := by
      rw [l2_opNorm_conjTranspose]
      exact hn
    have hp := localizer_posDef (referenceNumerator m U)ᴴ 351 hh
    rw [hs, conjTranspose_conjTranspose] at hp
    exact hp
  have hH0 : (evaluate (letters m U) [(169, [])]).PosSemidef := by
    have h : ((169 : ℂ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by norm_num)
    simpa [evaluate, eval, embed_apply] using h
  have hM0 := moments_posSemidef 61 m U [(169, [])] hH0
  have hM1 := moments_posSemidef 29 m U localizer1 hH1.posSemidef
  have hM2 := moments_posSemidef 29 m U localizer2 hH2.posSemidef
  have h0 := trace_mul_nonneg (complexMatrix GramData0.gram)
    (moments 61 m U [(169, [])]) Gram0.rawGram_posSemidef hM0
  have h1 := trace_mul_nonneg (complexMatrix GramData1.rawGram)
    (moments 29 m U localizer1) Gram1.rawGram_posSemidef hM1
  have h2 := trace_mul_nonneg (complexMatrix GramData2.gram)
    (moments 29 m U localizer2) Gram2.rawGram_posSemidef hM2
  have hQ := trace_congruence_pos (evaluate (letters m U) localizer1)
    (distinguishedSum m U) hH1 (distinguishedSum_ne_zero m hm U hU)
  have hτQ : 0 < traceFunctional m ((distinguishedSum m U)ᴴ *
      evaluate (letters m U) localizer1 * distinguishedSum m U) := by
    rw [traceFunctional_apply, normalizedTrace]
    apply mul_pos
    · have hr : (0 : ℝ) < (3 * (m : ℝ))⁻¹ := by positivity
      have hrC : (0 : ℂ) < (((3 * (m : ℝ))⁻¹ : ℝ) : ℂ) := RCLike.ofReal_pos.mpr hr
      simpa using hrC
    · exact hQ
  have hN : (0 : ℂ) < (GramData1.coordinateDenominator : ℂ) := by
    exact_mod_cast coordinateDenominator_pos
  have hRank := rank_one_trace (traceFunctional m) (evaluate (letters m U) localizer1)
    (fun i : Fin 29 => eval (letters m U) (word i.val)) (fun i => embed (GramData1.q i))
  change (vecMulVec (fun i => embed (GramData1.q i)) (star (fun i => embed (GramData1.q i))) *
      moments 29 m U localizer1).trace = traceFunctional m ((distinguishedSum m U)ᴴ *
      evaluate (letters m U) localizer1 * distinguishedSum m U) at hRank
  have hmiddle : (complexMatrix GramData1.gram * moments 29 m U localizer1).trace =
      (complexMatrix GramData1.rawGram * moments 29 m U localizer1).trace +
      (GramData1.coordinateDenominator : ℂ) *
        traceFunctional m ((distinguishedSum m U)ᴴ *
          evaluate (letters m U) localizer1 * distinguishedSum m U) := by
    rw [gram1_split, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul]
    change _ + _ * _ = _
    rw [hRank]
  have hpos := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos h0 (add_pos_of_nonneg_of_pos h1 (mul_pos hN hτQ))) h2
  rw [← hmiddle] at hpos
  exact (ne_of_gt hpos) (matrix_trace_identity m hm U hU)

/-- Every amplified reference residual has squared operator norm at least `27/13`. -/
theorem reference_norm_sq_ge (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    27 / 13 ≤ ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 := by
  have h := numerator_norm_sq_ge m hm U hU
  rw [referenceNumerator_eq m U hU, norm_smul] at h
  norm_num at h
  nlinarith

end Proof.RigidityCertificate.Lower
