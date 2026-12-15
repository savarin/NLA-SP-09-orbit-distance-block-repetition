/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerEnergy
/-! The exact residual after reindexing and applying the optimizer slice. -/
@[expose] public section
namespace Proof.LowerBridge
open Matrix Filter LowerTangent LowerFamilies LowerAmplified UpperGeometry
open scoped Topology Matrix.Norms.L2Operator

noncomputable def pack (A : Fin 3 → Small 6) : Big 6 :=
  fun p q => if p.2 = q.2 then A p.2 p.1 q.1 else 0

theorem pack_mul (A B : Fin 3 → Small 6) :
    pack A * pack B = pack (fun a => A a * B a) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a = b
  · subst b
    simp [pack, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp [pack, Matrix.mul_apply, Fintype.sum_prod_type, hab,
      ite_mul, mul_ite]

theorem pack_star (A : Fin 3 → Small 6) :
    (pack A)ᴴ = pack (fun a => (A a)ᴴ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b
  · subst b; simp [pack, conjTranspose_apply]
  · simp [pack, conjTranspose_apply, h, Ne.symm h]

theorem pack_add (A B : Fin 3 → Small 6) :
    pack (fun a => A a + B a) = pack A + pack B := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [pack,h]

theorem pack_neg (A : Fin 3 → Small 6) : pack (fun a => -A a) = -pack A := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [pack,h]

theorem pack_smul (c : ℂ) (A : Fin 3 → Small 6) :
    pack (fun a => c • A a) = c • pack A := by
  ext p q; by_cases h : p.2 = q.2 <;> simp [pack,h]

theorem pack_zero : pack (fun _ => 0) = 0 := by ext p q; simp [pack]

theorem pack_one : pack (fun _ => 1) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> by_cases k : i = j <;> simp [pack,h,k,Matrix.one_apply]

theorem pack_blocks (V : Big 6) (hV : BlockDiagonal 6 V) :
    pack (fun a => block 6 a a V) = V := by
  ext ⟨i,a⟩ ⟨j,b⟩
  exact (block_entry 6 V hV a b i j).symm

theorem pack_centre : pack (fun a => centre a • (1 : Small 6)) = blockRepeat 6 refA := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a = b <;> by_cases k : i = j <;>
    simp [pack,refA,blockRepeat,h,k,Matrix.diagonal_apply]

noncomputable def polynomial (j : Fin 3) (t : ℝ) (Y : Small 6) : Small 6 :=
  ((t : ℂ)^2 * etaCoeff j * (bCoeff j : ℂ)) • Y^2 +
    ((t : ℂ)^3 / (dCoeff j : ℂ)) • Y +
    ((t : ℂ)^4 * (eCoeff j : ℂ) / (dCoeff j : ℂ)) • Y^4

theorem polynomial_diagonal (j : Fin 3) (t : ℝ) :
    polynomial j t (listMatrix j) = diagonal (fun i => fPert j t (lists j i)) := by
  ext i k
  by_cases h : i = k
  · subst k
    simp [polynomial,listMatrix,diagonal_pow,fPert]
    ring
  · simp [polynomial,listMatrix,diagonal_pow,h]

theorem conjugate_pow (U Y : Small 6) (hU : Uᴴ * U = 1) (n : ℕ) :
    U * Y^n * Uᴴ = (U * Y * Uᴴ)^n := by
  induction n with
  | zero => simpa using RigidityProjections.unitary_other_side U hU
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]

theorem polynomial_conjugate (j : Fin 3) (t : ℝ) (U Y : Small 6) (hU : Uᴴ * U = 1) :
    U * polynomial j t Y * Uᴴ = polynomial j t (U * Y * Uᴴ) := by
  simp only [polynomial,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    conjugate_pow U Y hU]

noncomputable def left (t : ℝ) (Y : Fin 3 → Small 6) : Big 6 :=
  pack ![polynomial 0 t (Y 0),polynomial 1 t (Y 1),0]
noncomputable def rightRaw (t : ℝ) (Y : Fin 3 → Small 6) : Big 6 :=
  pack ![polynomial 2 t (Y 2),0,0]
noncomputable def right (t : ℝ) (Y : Fin 3 → Small 6) : Big 6 :=
  blockRepeat 6 refR * rightRaw t Y * blockRepeat 6 refR
noncomputable def residual (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  blockRepeat 6 refA + left t Y + NormedSpace.exp X *
    (blockRepeat 6 C + right t Y) * NormedSpace.exp (-X)

theorem reindex_pairA (t : ℝ) :
    LowerCompactness.referencePermutation * pairA t * LowerCompactness.referencePermutationᴴ =
      blockRepeat 6 refA + left t listMatrix := by
  rw [LowerCompactness.referencePermutation,UpperAssembly.permutation_conjugation,
    ← pack_centre,left,← pack_add]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a = b <;> by_cases hij : i = j
  · subst b; subst j
    fin_cases a <;>
      simp [Matrix.submatrix_apply,pairA,diagA,entryA,LowerCompactness.referenceEquiv,
        pack,polynomial_diagonal]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hij (congrArg Prod.fst h))
    subst b
    fin_cases a <;> simp [Matrix.submatrix_apply,pairA,pack,polynomial_diagonal,hij]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hab (congrArg Prod.snd h))
    simp [Matrix.submatrix_apply,pairA,hn,pack,hab]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hab (congrArg Prod.snd h))
    simp [Matrix.submatrix_apply,pairA,hn,pack,hab]

theorem reindex_pairB (t : ℝ) :
    LowerCompactness.referencePermutation * pairB t * LowerCompactness.referencePermutationᴴ =
      -(blockRepeat 6 refA + rightRaw t listMatrix) := by
  rw [LowerCompactness.referencePermutation,UpperAssembly.permutation_conjugation,
    ← pack_centre,rightRaw,← pack_add,← pack_neg]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab : a = b <;> by_cases hij : i = j
  · subst b; subst j
    fin_cases a <;>
      simp [Matrix.submatrix_apply,pairB,diagB,entryB,LowerCompactness.referenceEquiv,
        pack,polynomial_diagonal]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hij (congrArg Prod.fst h))
    subst b
    fin_cases a <;> simp [Matrix.submatrix_apply,pairB,pack,polynomial_diagonal,hij]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hab (congrArg Prod.snd h))
    simp [Matrix.submatrix_apply,pairB,hn,pack,hab]
  · have hn : LowerCompactness.referenceEquiv (i,a) ≠
        LowerCompactness.referenceEquiv (j,b) :=
      LowerCompactness.referenceEquiv.injective.ne (fun h => hab (congrArg Prod.snd h))
    simp [Matrix.submatrix_apply,pairB,hn,pack,hab]

theorem conjugate_pack (V : Big 6) (hB : BlockDiagonal 6 V) (A : Fin 3 → Small 6) :
    Vᴴ * pack A * V = pack (fun a => (block 6 a a V)ᴴ * A a * block 6 a a V) := by
  conv_lhs => rw [← pack_blocks V hB]
  rw [pack_star,pack_mul,pack_mul]

theorem conjugate_pack_right (V : Big 6) (hB : BlockDiagonal 6 V) (A : Fin 3 → Small 6) :
    V * pack A * Vᴴ = pack (fun a => block 6 a a V * A a * (block 6 a a V)ᴴ) := by
  conv_lhs => rw [← pack_blocks V hB]
  rw [pack_star,pack_mul,pack_mul]

noncomputable def representatives (V W : Big 6) : Fin 3 → Small 6 :=
  ![(block 6 0 0 V)ᴴ * listMatrix 0 * block 6 0 0 V,
    (block 6 1 1 V)ᴴ * listMatrix 1 * block 6 1 1 V,
    block 6 0 0 W * listMatrix 2 * (block 6 0 0 W)ᴴ]

theorem representatives_orbit (V W : Big 6) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (hbv : BlockDiagonal 6 V) (hbw : BlockDiagonal 6 W) (j : Fin 3) :
    representatives V W j ∈ orbit j := by
  have hvb := unitary_block 6 V hv hbv
  have hwb := unitary_block 6 W hw hbw
  fin_cases j
  · exact ⟨(block 6 0 0 V)ᴴ, by simpa using
      RigidityProjections.unitary_other_side _ (hvb 0), by simp [representatives]⟩
  · exact ⟨(block 6 1 1 V)ᴴ, by simpa using
      RigidityProjections.unitary_other_side _ (hvb 1), by simp [representatives]⟩
  · exact ⟨block 6 0 0 W,hwb 0,by simp [representatives]⟩

theorem left_conjugate (t : ℝ) (V W : Big 6) (hv : Vᴴ * V = 1)
    (hbv : BlockDiagonal 6 V) :
    Vᴴ * (blockRepeat 6 refA + left t listMatrix) * V =
      blockRepeat 6 refA + left t (representatives V W) := by
  rw [← pack_centre,left,left,← pack_add,conjugate_pack V hbv,← pack_add]
  congr 1
  funext a
  have hh := unitary_block 6 V hv hbv
  have ho := RigidityProjections.unitary_other_side _ (hh a)
  have hp (j : Fin 3) := polynomial_conjugate j t (block 6 a a V)ᴴ (listMatrix j)
    (by simpa only [conjTranspose_conjTranspose] using ho)
  fin_cases a
  · simpa [Matrix.mul_add,Matrix.add_mul,hh,representatives,Matrix.mul_assoc] using
      congrArg (fun M => centre 0 • (1 : Small 6) + M) (hp 0)
  · simpa [Matrix.mul_add,Matrix.add_mul,hh,representatives,Matrix.mul_assoc] using
      congrArg (fun M => centre 1 • (1 : Small 6) + M) (hp 1)
  · simp [hh]

theorem right_conjugate (t : ℝ) (V W : Big 6) (hw : Wᴴ * W = 1)
    (hbw : BlockDiagonal 6 W) :
    W * (blockRepeat 6 refA + rightRaw t listMatrix) * Wᴴ =
      blockRepeat 6 refA + rightRaw t (representatives V W) := by
  rw [← pack_centre,rightRaw,rightRaw,← pack_add,conjugate_pack_right W hbw,← pack_add]
  congr 1
  funext a
  have hh := unitary_block 6 W hw hbw
  have ho (b : Fin 3) := RigidityProjections.unitary_other_side _ (hh b)
  have hp := polynomial_conjugate 2 t (block 6 a a W) (listMatrix 2) (hh a)
  fin_cases a
  · simpa [Matrix.mul_add,Matrix.add_mul,ho,representatives,Matrix.mul_assoc] using
      congrArg (fun M => centre 0 • (1 : Small 6) + M) hp
  · simp [ho]
  · simp [ho]

theorem reflected_reference : refR * refA * refR = C := by
  simp only [C,D,Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add,refR_star]
  abel

theorem exp_star (X : Big 6) (hX : Xᴴ = -X) :
    (NormedSpace.exp X)ᴴ = NormedSpace.exp (-X) := by
  let : NormedAlgebra ℚ (Big 6) := .restrictScalars ℚ ℂ _
  simpa only [Matrix.star_eq_conjTranspose,hX] using NormedSpace.star_exp X


theorem sliced_identity (t : ℝ) (V W X : Big 6) (hv : Vᴴ * V = 1)
    (hw : Wᴴ * W = 1) (hbv : BlockDiagonal 6 V) (hbw : BlockDiagonal 6 W)
    (hX : Xᴴ = -X) :
    residual t (representatives V W) X =
      Vᴴ * ((blockRepeat 6 refA + left t listMatrix) +
        (V * NormedSpace.exp X * blockRepeat 6 refR * W) *
          (blockRepeat 6 refA + rightRaw t listMatrix) *
            (V * NormedSpace.exp X * blockRepeat 6 refR * W)ᴴ) * V := by
  have hr : blockRepeat 6 refR *
      (W * (blockRepeat 6 refA + rightRaw t listMatrix) * Wᴴ) * blockRepeat 6 refR =
      blockRepeat 6 C + right t (representatives V W) := by
    rw [right_conjugate t V W hw hbw,Matrix.mul_add,Matrix.add_mul,
      blockRepeat_mul,blockRepeat_mul,reflected_reference]
    rfl
  rw [show Vᴴ * ((blockRepeat 6 refA + left t listMatrix) +
      (V * NormedSpace.exp X * blockRepeat 6 refR * W) *
        (blockRepeat 6 refA + rightRaw t listMatrix) *
          (V * NormedSpace.exp X * blockRepeat 6 refR * W)ᴴ) * V =
      Vᴴ * (blockRepeat 6 refA + left t listMatrix) * V +
        NormedSpace.exp X * (blockRepeat 6 refR *
          (W * (blockRepeat 6 refA + rightRaw t listMatrix) * Wᴴ) * blockRepeat 6 refR) *
            NormedSpace.exp (-X) by
    simp only [Matrix.mul_add,Matrix.add_mul,conjTranspose_mul,
      LowerGauge.repeatedR_star,exp_star X hX,Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,Matrix.mul_one]]
  rw [left_conjugate t V W hv hbv,hr]
  rfl

theorem reindex_residual (t : ℝ) (U : LowerLimit.Mat) :
    LowerCompactness.referencePermutation * (pairA t - Uᴴ * pairB t * U) *
      LowerCompactness.referencePermutationᴴ =
      (blockRepeat 6 refA + left t listMatrix) +
        (LowerCompactness.referencePermutation * U * LowerCompactness.referencePermutationᴴ)ᴴ *
          (blockRepeat 6 refA + rightRaw t listMatrix) *
            (LowerCompactness.referencePermutation * U *
              LowerCompactness.referencePermutationᴴ) := by
  have hp := UpperAssembly.permutation_left LowerCompactness.referenceEquiv
  change LowerCompactness.referencePermutationᴴ * LowerCompactness.referencePermutation = 1 at hp
  rw [← reindex_pairA,← neg_eq_iff_eq_neg.mpr (reindex_pairB t)]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc LowerCompactness.referencePermutationᴴ
    LowerCompactness.referencePermutation,hp,Matrix.one_mul]
  rw [← Matrix.mul_assoc LowerCompactness.referencePermutationᴴ
    LowerCompactness.referencePermutation,hp,Matrix.one_mul]
  abel

theorem residual_norm_le (t : ℝ) (U : LowerLimit.Mat) (V W X : Big 6)
    (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (hbv : BlockDiagonal 6 V) (hbw : BlockDiagonal 6 W) (hX : Xᴴ = -X)
    (hs : (LowerCompactness.referencePermutation * U * LowerCompactness.referencePermutationᴴ)ᴴ =
      V * NormedSpace.exp X * blockRepeat 6 refR * W) :
    ‖residual t (representatives V W) X‖ ≤ ‖pairA t - Uᴴ * pairB t * U‖ := by
  rw [sliced_identity t V W X hv hw hbv hbw hX,← hs]
  simp only [conjTranspose_conjTranspose]
  rw [← reindex_residual]
  have hv' : (Vᴴ)ᴴ * Vᴴ = 1 := by
    simpa only [conjTranspose_conjTranspose] using RigidityProjections.unitary_other_side V hv
  have h₁ := LowerCompactness.norm_conjugate_le Vᴴ hv'
    (LowerCompactness.referencePermutation * (pairA t - Uᴴ * pairB t * U) *
      LowerCompactness.referencePermutationᴴ)
  simp only [conjTranspose_conjTranspose] at h₁
  exact h₁.trans (LowerCompactness.norm_conjugate_le LowerCompactness.referencePermutation
    (UpperAssembly.permutation_left LowerCompactness.referenceEquiv) _)

theorem countersequence_residual (C₀ : ℝ)
    (h : ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      27 / 13 + C₀ * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2) :
    ∃ (t : ℕ → ℝ) (H : Fin 4 → ℕ → Small 6) (Y : Fin 3 → ℕ → Small 6),
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, Tendsto (H i) atTop (𝓝 0)) ∧ (∀ i n, (H i n)ᴴ = H i n) ∧
      (∀ j n, Y j n ∈ orbit j) ∧
      Tendsto (fun n => LowerGauge.generator 6 (fun i => H i n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ‖residual (t n) (fun j => Y j n) (LowerGauge.generator 6 (fun i => H i n))‖ ^ 2 ≤
          27 / 13 + C₀ * t n ^ 5 := by
  obtain ⟨t,U,U₀,V,W,H,hp,ht,hu,hl,hb,hh,hs,hvw,hg,hsl⟩ :=
    LowerSequence.countersequence_in_slice C₀ h
  refine ⟨t,H,(fun j n => representatives (V n) (W n) j),hp,ht,hh,hs,?_,hg,?_⟩
  · intro j n
    exact representatives_orbit _ _ (hvw n).1 (hvw n).2.1 (hvw n).2.2.1 (hvw n).2.2.2 j
  · filter_upwards [hsl] with n hn
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (residual_norm_le _ _ _ _ _
      (hvw n).1 (hvw n).2.1 (hvw n).2.2.1 (hvw n).2.2.2
      (LowerGauge.generator_skew 6 (fun i => H i n) (fun i => hs i n)) hn) 2)
    exact hb n

end Proof.LowerBridge
