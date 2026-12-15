/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityLowerCertificate
public import Proof.RigidityKernel

/-! Equality in the rigidity trace certificate forces every model relation. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.OptimizerRelations

open Matrix RigidityWords RigidityTrace RigidityPolynomial RigidityProjections
open RigidityPositivity TraceInput MomentIdentity
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The two generated copies of the relation matrix agree, checked row by row. -/
private theorem k_row_0 : ∀ j : Fin 52,
    GramData0.k 0 j = KernelData.relations 0 j := by
  decide +kernel

private theorem k_row_1 : ∀ j : Fin 52,
    GramData0.k 1 j = KernelData.relations 1 j := by
  decide +kernel

private theorem k_row_2 : ∀ j : Fin 52,
    GramData0.k 2 j = KernelData.relations 2 j := by
  decide +kernel

private theorem k_row_3 : ∀ j : Fin 52,
    GramData0.k 3 j = KernelData.relations 3 j := by
  decide +kernel

private theorem k_row_4 : ∀ j : Fin 52,
    GramData0.k 4 j = KernelData.relations 4 j := by
  decide +kernel

private theorem k_row_5 : ∀ j : Fin 52,
    GramData0.k 5 j = KernelData.relations 5 j := by
  decide +kernel

private theorem k_row_6 : ∀ j : Fin 52,
    GramData0.k 6 j = KernelData.relations 6 j := by
  decide +kernel

private theorem k_row_7 : ∀ j : Fin 52,
    GramData0.k 7 j = KernelData.relations 7 j := by
  decide +kernel

private theorem k_row_8 : ∀ j : Fin 52,
    GramData0.k 8 j = KernelData.relations 8 j := by
  decide +kernel

private theorem k_row_9 : ∀ j : Fin 52,
    GramData0.k 9 j = KernelData.relations 9 j := by
  decide +kernel

private theorem k_row_10 : ∀ j : Fin 52,
    GramData0.k 10 j = KernelData.relations 10 j := by
  decide +kernel

private theorem k_row_11 : ∀ j : Fin 52,
    GramData0.k 11 j = KernelData.relations 11 j := by
  decide +kernel

private theorem k_row_12 : ∀ j : Fin 52,
    GramData0.k 12 j = KernelData.relations 12 j := by
  decide +kernel

private theorem k_row_13 : ∀ j : Fin 52,
    GramData0.k 13 j = KernelData.relations 13 j := by
  decide +kernel

private theorem k_row_14 : ∀ j : Fin 52,
    GramData0.k 14 j = KernelData.relations 14 j := by
  decide +kernel

private theorem k_row_15 : ∀ j : Fin 52,
    GramData0.k 15 j = KernelData.relations 15 j := by
  decide +kernel

private theorem k_row_16 : ∀ j : Fin 52,
    GramData0.k 16 j = KernelData.relations 16 j := by
  decide +kernel

private theorem k_row_17 : ∀ j : Fin 52,
    GramData0.k 17 j = KernelData.relations 17 j := by
  decide +kernel

private theorem k_row_18 : ∀ j : Fin 52,
    GramData0.k 18 j = KernelData.relations 18 j := by
  decide +kernel

private theorem k_row_19 : ∀ j : Fin 52,
    GramData0.k 19 j = KernelData.relations 19 j := by
  decide +kernel

private theorem k_row_20 : ∀ j : Fin 52,
    GramData0.k 20 j = KernelData.relations 20 j := by
  decide +kernel

private theorem k_row_21 : ∀ j : Fin 52,
    GramData0.k 21 j = KernelData.relations 21 j := by
  decide +kernel

private theorem k_row_22 : ∀ j : Fin 52,
    GramData0.k 22 j = KernelData.relations 22 j := by
  decide +kernel

private theorem k_row_23 : ∀ j : Fin 52,
    GramData0.k 23 j = KernelData.relations 23 j := by
  decide +kernel

private theorem k_row_24 : ∀ j : Fin 52,
    GramData0.k 24 j = KernelData.relations 24 j := by
  decide +kernel

private theorem k_row_25 : ∀ j : Fin 52,
    GramData0.k 25 j = KernelData.relations 25 j := by
  decide +kernel

private theorem k_row_26 : ∀ j : Fin 52,
    GramData0.k 26 j = KernelData.relations 26 j := by
  decide +kernel

private theorem k_row_27 : ∀ j : Fin 52,
    GramData0.k 27 j = KernelData.relations 27 j := by
  decide +kernel

private theorem k_row_28 : ∀ j : Fin 52,
    GramData0.k 28 j = KernelData.relations 28 j := by
  decide +kernel

private theorem k_row_29 : ∀ j : Fin 52,
    GramData0.k 29 j = KernelData.relations 29 j := by
  decide +kernel

private theorem k_row_30 : ∀ j : Fin 52,
    GramData0.k 30 j = KernelData.relations 30 j := by
  decide +kernel

private theorem k_row_31 : ∀ j : Fin 52,
    GramData0.k 31 j = KernelData.relations 31 j := by
  decide +kernel

private theorem k_row_32 : ∀ j : Fin 52,
    GramData0.k 32 j = KernelData.relations 32 j := by
  decide +kernel

private theorem k_row_33 : ∀ j : Fin 52,
    GramData0.k 33 j = KernelData.relations 33 j := by
  decide +kernel

private theorem k_row_34 : ∀ j : Fin 52,
    GramData0.k 34 j = KernelData.relations 34 j := by
  decide +kernel

private theorem k_row_35 : ∀ j : Fin 52,
    GramData0.k 35 j = KernelData.relations 35 j := by
  decide +kernel

private theorem k_row_36 : ∀ j : Fin 52,
    GramData0.k 36 j = KernelData.relations 36 j := by
  decide +kernel

private theorem k_row_37 : ∀ j : Fin 52,
    GramData0.k 37 j = KernelData.relations 37 j := by
  decide +kernel

private theorem k_row_38 : ∀ j : Fin 52,
    GramData0.k 38 j = KernelData.relations 38 j := by
  decide +kernel

private theorem k_row_39 : ∀ j : Fin 52,
    GramData0.k 39 j = KernelData.relations 39 j := by
  decide +kernel

private theorem k_row_40 : ∀ j : Fin 52,
    GramData0.k 40 j = KernelData.relations 40 j := by
  decide +kernel

private theorem k_row_41 : ∀ j : Fin 52,
    GramData0.k 41 j = KernelData.relations 41 j := by
  decide +kernel

private theorem k_row_42 : ∀ j : Fin 52,
    GramData0.k 42 j = KernelData.relations 42 j := by
  decide +kernel

private theorem k_row_43 : ∀ j : Fin 52,
    GramData0.k 43 j = KernelData.relations 43 j := by
  decide +kernel

private theorem k_row_44 : ∀ j : Fin 52,
    GramData0.k 44 j = KernelData.relations 44 j := by
  decide +kernel

private theorem k_row_45 : ∀ j : Fin 52,
    GramData0.k 45 j = KernelData.relations 45 j := by
  decide +kernel

private theorem k_row_46 : ∀ j : Fin 52,
    GramData0.k 46 j = KernelData.relations 46 j := by
  decide +kernel

private theorem k_row_47 : ∀ j : Fin 52,
    GramData0.k 47 j = KernelData.relations 47 j := by
  decide +kernel

private theorem k_row_48 : ∀ j : Fin 52,
    GramData0.k 48 j = KernelData.relations 48 j := by
  decide +kernel

private theorem k_row_49 : ∀ j : Fin 52,
    GramData0.k 49 j = KernelData.relations 49 j := by
  decide +kernel

private theorem k_row_50 : ∀ j : Fin 52,
    GramData0.k 50 j = KernelData.relations 50 j := by
  decide +kernel

private theorem k_row_51 : ∀ j : Fin 52,
    GramData0.k 51 j = KernelData.relations 51 j := by
  decide +kernel

private theorem k_row_52 : ∀ j : Fin 52,
    GramData0.k 52 j = KernelData.relations 52 j := by
  decide +kernel

private theorem k_row_53 : ∀ j : Fin 52,
    GramData0.k 53 j = KernelData.relations 53 j := by
  decide +kernel

private theorem k_row_54 : ∀ j : Fin 52,
    GramData0.k 54 j = KernelData.relations 54 j := by
  decide +kernel

private theorem k_row_55 : ∀ j : Fin 52,
    GramData0.k 55 j = KernelData.relations 55 j := by
  decide +kernel

private theorem k_row_56 : ∀ j : Fin 52,
    GramData0.k 56 j = KernelData.relations 56 j := by
  decide +kernel

private theorem k_row_57 : ∀ j : Fin 52,
    GramData0.k 57 j = KernelData.relations 57 j := by
  decide +kernel

private theorem k_row_58 : ∀ j : Fin 52,
    GramData0.k 58 j = KernelData.relations 58 j := by
  decide +kernel

private theorem k_row_59 : ∀ j : Fin 52,
    GramData0.k 59 j = KernelData.relations 59 j := by
  decide +kernel

private theorem k_row_60 : ∀ j : Fin 52,
    GramData0.k 60 j = KernelData.relations 60 j := by
  decide +kernel

theorem k_eq_relations : GramData0.k = KernelData.relations := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact k_row_0 j
  · exact k_row_1 j
  · exact k_row_2 j
  · exact k_row_3 j
  · exact k_row_4 j
  · exact k_row_5 j
  · exact k_row_6 j
  · exact k_row_7 j
  · exact k_row_8 j
  · exact k_row_9 j
  · exact k_row_10 j
  · exact k_row_11 j
  · exact k_row_12 j
  · exact k_row_13 j
  · exact k_row_14 j
  · exact k_row_15 j
  · exact k_row_16 j
  · exact k_row_17 j
  · exact k_row_18 j
  · exact k_row_19 j
  · exact k_row_20 j
  · exact k_row_21 j
  · exact k_row_22 j
  · exact k_row_23 j
  · exact k_row_24 j
  · exact k_row_25 j
  · exact k_row_26 j
  · exact k_row_27 j
  · exact k_row_28 j
  · exact k_row_29 j
  · exact k_row_30 j
  · exact k_row_31 j
  · exact k_row_32 j
  · exact k_row_33 j
  · exact k_row_34 j
  · exact k_row_35 j
  · exact k_row_36 j
  · exact k_row_37 j
  · exact k_row_38 j
  · exact k_row_39 j
  · exact k_row_40 j
  · exact k_row_41 j
  · exact k_row_42 j
  · exact k_row_43 j
  · exact k_row_44 j
  · exact k_row_45 j
  · exact k_row_46 j
  · exact k_row_47 j
  · exact k_row_48 j
  · exact k_row_49 j
  · exact k_row_50 j
  · exact k_row_51 j
  · exact k_row_52 j
  · exact k_row_53 j
  · exact k_row_54 j
  · exact k_row_55 j
  · exact k_row_56 j
  · exact k_row_57 j
  · exact k_row_58 j
  · exact k_row_59 j
  · exact k_row_60 j

/-- At the boundary, the localizer is semidefinite. -/
theorem localizer_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Matrix ι ι ℂ) (γ : ℝ) (h : ‖D‖ ^ 2 ≤ γ) :
    (γ • (1 : Matrix ι ι ℂ) - Dᴴ * D).PosSemidef := by
  have hps : (‖D‖ ^ 2 • (1 : Matrix ι ι ℂ) - Dᴴ * D).PosSemidef := by
    simpa only [Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] using
      (Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq D))
  have hp : ((γ - ‖D‖ ^ 2) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    PosSemidef.one.smul (sub_nonneg.mpr h)
  convert hp.add hps using 1
  module

/-- A definite coefficient makes the trace pairing faithful on the positive cone. -/
theorem posDef_trace_zero {ι : Type*} [Fintype ι]
    (Z B : Matrix ι ι ℂ) (hZ : Z.PosDef) (hB : B.PosSemidef)
    (hz : (Z * B).trace = 0) : B = 0 := by
  classical
  by_contra hne
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hSne : S ≠ 0 := by
    intro h
    apply hne
    rw [hS, h, star_zero, Matrix.zero_mul]
  have hSt : Sᴴ ≠ 0 := by
    intro h
    apply hSne
    have hh := congrArg Matrix.conjTranspose h
    simpa using hh
  have hp := trace_congruence_pos Z Sᴴ hZ hSt
  simp only [conjTranspose_conjTranspose] at hp
  have heq : (S * Z * Sᴴ).trace = (Z * B).trace := by
    rw [hS]
    simpa only [star_eq_conjTranspose, Matrix.mul_assoc] using
      (Matrix.trace_mul_cycle Z Sᴴ S).symm
  rw [heq, hz] at hp
  exact (lt_irrefl (0 : ℂ)) hp

theorem gram1_posSemidef : (complexMatrix GramData1.gram).PosSemidef := by
  rw [Lower.gram1_split]
  apply Gram1.rawGram_posSemidef.add
  apply (posSemidef_vecMulVec_self_star (fun i => embed (GramData1.q i))).smul
  exact_mod_cast Lower.coordinateDenominator_pos.le

/-- The first Gram trace vanishes at any residual norm at most the optimal value. -/
theorem first_trace_zero (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13) :
    (complexMatrix GramData0.gram * moments 61 m U [(169, [])]).trace = 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  have hn : ‖referenceNumerator m U‖ ^ 2 ≤ 351 := by
    rw [referenceNumerator_eq m U hU, norm_smul]
    norm_num
    nlinarith
  have hs : (351 : ℝ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) =
      (351 : ℂ) • 1 := by
    ext i j
    simp only [Matrix.smul_apply]
    rw [RCLike.real_smul_eq_coe_mul]
    norm_num
  have hH1 : (evaluate (letters m U) localizer1).PosSemidef := by
    rw [evaluate_localizer1]
    have hh := localizer_posSemidef (referenceNumerator m U) 351 hn
    rw [hs] at hh
    exact hh
  have hH2 : (evaluate (letters m U) localizer2).PosSemidef := by
    rw [evaluate_localizer2]
    have hh : ‖(referenceNumerator m U)ᴴ‖ ^ 2 ≤ 351 := by
      rw [l2_opNorm_conjTranspose]
      exact hn
    have hp := localizer_posSemidef (referenceNumerator m U)ᴴ 351 hh
    rw [hs, conjTranspose_conjTranspose] at hp
    exact hp
  have hH0 : (evaluate (letters m U) [(169, [])]).PosSemidef := by
    have h : ((169 : ℂ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by norm_num)
    simpa [evaluate, eval, embed_apply] using h
  have h0 := trace_mul_nonneg _ _ Gram0.rawGram_posSemidef
    (moments_posSemidef 61 m U [(169, [])] hH0)
  have h1 := trace_mul_nonneg _ _ gram1_posSemidef
    (moments_posSemidef 29 m U localizer1 hH1)
  have h2 := trace_mul_nonneg _ _ Gram2.rawGram_posSemidef
    (moments_posSemidef 29 m U localizer2 hH2)
  apply le_antisymm _ h0
  calc
    _ ≤ (complexMatrix GramData0.gram * moments 61 m U [(169, [])]).trace +
        ((complexMatrix GramData1.gram * moments 29 m U localizer1).trace +
          (complexMatrix GramData2.gram * moments 29 m U localizer2).trace) :=
      le_add_of_nonneg_right (add_nonneg h1 h2)
    _ = 0 := by simpa only [add_assoc] using matrix_trace_identity m hm U hU

/-- Cyclic trace and strict coefficient positivity force the compressed moment matrix to zero. -/
theorem compressed_moments_zero (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13) :
    (complexMatrix GramData0.k)ᴴ * moments 61 m U [(169, [])] *
      complexMatrix GramData0.k = 0 := by
  let K := complexMatrix GramData0.k
  let M := moments 61 m U [(169, [])]
  let Z := complexMatrix Data0.z
  have hM : M.PosSemidef := by
    apply moments_posSemidef
    have h : ((169 : ℂ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by norm_num)
    simpa [evaluate, eval, embed_apply] using h
  apply posDef_trace_zero Z _ Positivity0.z_posDef (hM.conjTranspose_mul_mul_same K)
  have ht := first_trace_zero m hm U hU hopt
  change (complexMatrix GramData0.rawGram * M).trace = 0 at ht
  rw [Gram0.rawGram_eq, complexMatrix_mul, complexMatrix_mul,
    complexMatrix_conjTranspose] at ht
  have heq : (K * Z * Kᴴ * M).trace = (Z * (Kᴴ * M * K)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm K (Z * Kᴴ * M)
  exact heq.symm.trans ht

/-- A column's compressed moment is the trace pairing with its rank-one coefficient matrix. -/
theorem congruence_diagonal {κ ν : Type*} [Fintype κ]
    (M : Matrix κ κ ℂ) (K : Matrix κ ν ℂ) (j : ν) :
    (Kᴴ * M * K) j j =
      (vecMulVec (fun i => K i j) (star (fun i => K i j)) * M).trace := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.trace, Matrix.diag,
    vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Each of the 52 represented relation polynomials vanishes. -/
theorem columns_vanish (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (j : Fin 52) :
    ∑ i : Fin 61, embed (KernelData.relations i j) • eval (letters m U) (word i.val) = 0 := by
  let K := complexMatrix GramData0.k
  let W := fun i : Fin 61 => eval (letters m U) (word i.val)
  let R := ∑ i : Fin 61, K i j • W i
  have hKM := compressed_moments_zero m hm U hU hopt
  have hd : (vecMulVec (fun i => K i j) (star (fun i => K i j)) *
      moments 61 m U [(169, [])]).trace = 0 := by
    rw [← congruence_diagonal, hKM]
    rfl
  have hrank := rank_one_trace (traceFunctional m) (evaluate (letters m U) [(169, [])])
    W (fun i => K i j)
  change (vecMulVec (fun i => K i j) (star (fun i => K i j)) *
    moments 61 m U [(169, [])]).trace = traceFunctional m
      (Rᴴ * evaluate (letters m U) [(169, [])] * R) at hrank
  have ht := hrank.symm.trans hd
  have heval : evaluate (letters m U) [(169, [])] =
      (169 : ℂ) • (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) := by
    simp [evaluate, eval, embed_apply]
  rw [heval, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, map_smul, smul_eq_mul] at ht
  have hnt : normalizedTrace m (Rᴴ * R) = 0 := by
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have htr : (Rᴴ * R).trace = 0 :=
    (mul_eq_zero.mp hnt).resolve_left (inv_ne_zero (mul_ne_zero (by norm_num) hmC))
  have hR := trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  simpa only [R, K, W, complexMatrix, Matrix.map_apply, k_eq_relations] using hR

/-- Every relation in the exact degree-four model is forced in the actual projections. -/
theorem all_model_relations_vanish (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (x : Fin 61 → ℂ) (hx : complexMatrix KernelData.evaluation *ᵥ x = 0) :
    ∑ i : Fin 61, x i • eval (letters m U) (word i.val) = 0 := by
  obtain ⟨c, hc⟩ := Kernel.relations_span x hx
  rw [← hc]
  change (∑ i : Fin 61, (∑ j : Fin 52, embed (KernelData.relations i j) * c j) •
    eval (letters m U) (word i.val)) = 0
  calc
    _ = ∑ j : Fin 52, c j • (∑ i : Fin 61,
        embed (KernelData.relations i j) • eval (letters m U) (word i.val)) := by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm]
    _ = 0 := by simp only [columns_vanish m hm U hU hopt, smul_zero, Finset.sum_const_zero]

end Proof.RigidityCertificate.OptimizerRelations
