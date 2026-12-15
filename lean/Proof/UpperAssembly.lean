/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperResidual

/-! Regrouping the doubled lists and assembling their three-dimensional unitary paths. -/

@[expose] public section

namespace Proof.UpperAssembly
open Matrix

noncomputable def permutation {I J : Type*} [DecidableEq J] (e : I ≃ J) : Matrix I J ℂ :=
  fun i j => if e i = j then 1 else 0

theorem permutation_star {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    (permutation e)ᴴ = permutation e.symm := by
  ext i j
  by_cases h : e j = i
  · have he : e.symm i = j := by rw [← h]; simp
    simp [permutation, conjTranspose_apply, h, he]
  · have he : e.symm i ≠ j := by
      intro he
      apply h
      rw [← he]
      simp
    simp [permutation, conjTranspose_apply, h, he]

theorem permutation_left {I J : Type*} [Fintype I] [DecidableEq J] (e : I ≃ J) :
    (permutation e)ᴴ * permutation e = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
  · simp [permutation, conjTranspose_apply, Matrix.one_apply]
  · intro k _ hk
    have hne : e k ≠ i := by
      intro h
      apply hk
      apply e.injective
      simpa using h
    simp [permutation, conjTranspose_apply, hne]
  · simp

theorem permutation_right {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    permutation e * (permutation e)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [permutation, conjTranspose_apply, Matrix.one_apply, eq_comm]
  · intro k _ hk
    simp [permutation, conjTranspose_apply, Ne.symm hk]
  · simp

theorem permutation_mul {I J : Type*} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (A : Matrix J J ℂ) (i : I) (j : J) :
    (permutation e * A) i j = A (e i) j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
  · simp [permutation]
  · intro k _ hk
    simp [permutation, Ne.symm hk]
  · simp

theorem permutation_conjugation {I J : Type*} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (A : Matrix J J ℂ) :
    permutation e * A * (permutation e)ᴴ = A.submatrix e e := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [permutation_mul, permutation, conjTranspose_apply]
  · intro k _ hk
    simp [permutation, conjTranspose_apply, Ne.symm hk]
  · simp

noncomputable def copyPosition (p : Fin 12) : Fin 2 × Fin 6 :=
  (⟨p.val / 6, by omega⟩, ⟨p.val % 6, Nat.mod_lt _ (by decide)⟩)

noncomputable def oldA (q : Fin 3 × Fin 12) : Fin 2 × Fin 18 :=
  let p := if q.1 = 1 then matchY (copyPosition q.2) else copyPosition q.2
  (p.1, finProdFinEquiv (q.1, p.2))

noncomputable def oldB (q : Fin 3 × Fin 12) : Fin 2 × Fin 18 :=
  let p := if q.1 = 0 then matchZ (copyPosition q.2) else copyPosition q.2
  (p.1, finProdFinEquiv (q.1, p.2))

theorem oldA_bijective : Function.Bijective oldA := by decide +kernel
theorem oldB_bijective : Function.Bijective oldB := by decide +kernel

noncomputable def equivalenceA : (Fin 3 × Fin 12) ≃ (Fin 2 × Fin 18) :=
  Equiv.ofBijective oldA oldA_bijective
noncomputable def equivalenceB : (Fin 3 × Fin 12) ≃ (Fin 2 × Fin 18) :=
  Equiv.ofBijective oldB oldB_bijective
abbrev Index := Fin 3 × Fin 12

noncomputable def assemble (A : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) : Matrix Index Index ℂ :=
  blockDiagonal A

theorem assemble_mul (A B : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) :
    assemble A * assemble B = assemble (fun p => A p * B p) := by
  exact (blockDiagonal_mul A B).symm

theorem assemble_add (A B : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) :
    assemble (fun p => A p + B p) = assemble A + assemble B := by
  exact blockDiagonal_add A B

theorem assemble_star (A : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) :
    (assemble A)ᴴ = assemble (fun p => (A p)ᴴ) := by
  exact blockDiagonal_conjTranspose A

theorem assemble_smul {R : Type*} [SMulZeroClass R ℂ] (r : R)
    (A : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) :
    r • assemble A = assemble (fun p => r • A p) := by
  exact (blockDiagonal_smul r A).symm

theorem assemble_one : assemble (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
  exact blockDiagonal_one

theorem assemble_zero : assemble (fun _ => (0 : Matrix (Fin 3) (Fin 3) ℂ)) = 0 := by
  exact blockDiagonal_zero

theorem assemble_neg (A : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) :
    assemble (fun p => -A p) = -assemble A := by
  exact blockDiagonal_neg A

open UpperWitness UpperGeometry UpperExpansion UpperJets UpperResidual Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator

noncomputable def leftSmall (p : Fin 12) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun i => centre i +
    ![fPert 0 t (triple p 0), fPert 1 t (triple p 1), 0] i

noncomputable def rightSmall (p : Fin 12) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal fun i => centre i + ![fPert 2 t (triple p 2), 0, 0] i

theorem leftSmall_jet (p : Fin 12) (t : ℝ) : leftSmall p t = jet refA (L2 p) (L3 p) (L4 p) t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftSmall, jet, path, L2, L3, L4, refA, fPert,
      RigidityCertificate.MatrixUnits.unit, Matrix.single, Complex.real_smul] <;>
    ring

theorem C_eq_conjugation : C = refRᴴ * refA * refR := by
  unfold C D
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  module

theorem rightSmall_jet (p : Fin 12) (t : ℝ) :
    refRᴴ * rightSmall p t * refR = jet C (N2 p) (N3 p) (N4 p) t := by
  have hr : rightSmall p t = refA + fPert 2 t (triple p 2) •
      RigidityCertificate.MatrixUnits.unit 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rightSmall, refA, RigidityCertificate.MatrixUnits.unit, Matrix.single]
  rw [hr, Matrix.mul_add, Matrix.add_mul, ← C_eq_conjugation]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp [jet, path, N2, N3, N4, fPert, Complex.real_smul,
    Matrix.smul_apply, Matrix.add_apply]
  ring

theorem assemble_jet (A₀ A₂ A₃ A₄ : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    assemble (fun p => jet (A₀ p) (A₂ p) (A₃ p) (A₄ p) t) =
      jet (assemble A₀) (assemble A₂) (assemble A₃) (assemble A₄) t := by
  simp only [jet, path, assemble_add, ← assemble_smul]

noncomputable def globalResidual (t : ℝ) : Matrix Index Index ℂ :=
  residual (assemble fun _ => refA) (assemble fun _ => C)
    (assemble L2) (assemble L3) (assemble L4) (assemble N2) (assemble N3) (assemble N4)
    (assemble UpperWitnessData.X2) (assemble UpperWitnessData.X3) (assemble UpperWitnessData.X4) t

theorem global_residual_error :
    (fun t => globalResidual t - jet (assemble fun _ => D)
      (assemble UpperWitnessData.D2) (assemble UpperWitnessData.D3)
      (assemble UpperWitnessData.D4) t) =O[𝓝 0] (fun t : ℝ => t ^ 5) := by
  have h := residual_error (assemble fun _ => refA) (assemble fun _ => C)
    (assemble L2) (assemble L3) (assemble L4) (assemble N2) (assemble N3) (assemble N4)
    (assemble UpperWitnessData.X2) (assemble UpperWitnessData.X3) (assemble UpperWitnessData.X4)
  have h0 : assemble (fun _ => refA) + assemble (fun _ => C) = assemble (fun _ => D) := by
    rw [← assemble_add]
    congr 1
    funext p
    unfold C
    module
  have h2 : assemble L2 + assemble N2 +
      (assemble UpperWitnessData.X2 * assemble (fun _ => C) -
        assemble (fun _ => C) * assemble UpperWitnessData.X2) = assemble UpperWitnessData.D2 := by
    simp only [assemble, ← blockDiagonal_add, ← blockDiagonal_sub, ← blockDiagonal_mul]
    congr 1
    funext p
    exact second_coefficient p
  have h3 : assemble L3 + assemble N3 +
      (assemble UpperWitnessData.X3 * assemble (fun _ => C) -
        assemble (fun _ => C) * assemble UpperWitnessData.X3) = assemble UpperWitnessData.D3 := by
    simp only [assemble, ← blockDiagonal_add, ← blockDiagonal_sub, ← blockDiagonal_mul]
    congr 1
    funext p
    exact third_coefficient p
  have h4 : assemble L4 + assemble N4 +
      (assemble UpperWitnessData.X4 * assemble (fun _ => C) -
        assemble (fun _ => C) * assemble UpperWitnessData.X4) +
      (assemble UpperWitnessData.X2 * assemble N2 - assemble N2 * assemble UpperWitnessData.X2) +
      (1 / 2 : ℝ) • (assemble UpperWitnessData.X2 *
        (assemble UpperWitnessData.X2 * assemble (fun _ => C) -
          assemble (fun _ => C) * assemble UpperWitnessData.X2) -
        (assemble UpperWitnessData.X2 * assemble (fun _ => C) -
          assemble (fun _ => C) * assemble UpperWitnessData.X2) * assemble UpperWitnessData.X2) =
      assemble UpperWitnessData.D4 := by
    simp only [assemble, ← blockDiagonal_add, ← blockDiagonal_sub, ← blockDiagonal_mul,
      ← blockDiagonal_smul]
    congr 1
    funext p
    exact fourth_coefficient p
  simpa only [h0, h2, h3, h4, globalResidual] using h

theorem real_matrix_smul (r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℂ) : r • M = (r : ℂ) • M := by
  exact (IsScalarTower.algebraMap_smul ℂ r M).symm

theorem global_norm_upper : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ‖globalResidual t‖ ^ 2 ≤ 27 / 13 + K * t ^ 5 := by
  apply upper_of_weighted_gram_coefficients globalResidual (assemble fun _ => D)
    (assemble UpperWitnessData.D2) (assemble UpperWitnessData.D3) (assemble UpperWitnessData.D4)
    (assemble fun _ => refN) (assemble UpperWitnessData.W2) (assemble UpperWitnessData.W3)
    (assemble UpperWitnessData.W4) (27 / 13) (5 / 26) (by norm_num) (by norm_num)
    global_residual_error
  · simp only [assemble, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_smul, ← blockDiagonal_add]
    calc
      _ = blockDiagonal (fun _ : Fin 12 =>
          (27 / 13 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
        congr 1
        funext p
        change Dᴴ * D + (5 / 26 : ℝ) • (refNᴴ * refN) = (27 / 13 : ℂ) • 1
        rw [real_matrix_smul]
        simpa [D] using refD_gram
      _ = _ := by
        ext ⟨i, p⟩ ⟨j, q⟩
        by_cases hpq : p = q <;> by_cases hij : i = j <;>
          norm_num [blockDiagonal_apply, Matrix.one_apply, hpq, hij]
  · simp only [assemble, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_smul, ← blockDiagonal_add]
    calc
      _ = blockDiagonal (fun _ : Fin 12 => (0 : Matrix (Fin 3) (Fin 3) ℂ)) := by
        congr 1
        funext p
        exact (gram_coefficients p).1
      _ = 0 := blockDiagonal_zero
  · simp only [assemble, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_smul, ← blockDiagonal_add]
    calc
      _ = blockDiagonal (fun _ : Fin 12 => (0 : Matrix (Fin 3) (Fin 3) ℂ)) := by
        congr 1
        funext p
        exact (gram_coefficients p).2.1
      _ = 0 := blockDiagonal_zero
  · simp only [assemble, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_smul, ← blockDiagonal_add]
    calc
      _ = blockDiagonal (fun _ : Fin 12 => (0 : Matrix (Fin 3) (Fin 3) ℂ)) := by
        congr 1
        funext p
        exact (gram_coefficients p).2.2
      _ = 0 := blockDiagonal_zero

theorem repeated_diagonal (d : Fin 18 → ℂ) :
    blockRepeat 2 (diagonal d) = diagonal (fun p : Fin 2 × Fin 18 => d p.2) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [blockRepeat, diagonal_apply, hab, hij]

theorem permutation_diagonal {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (d : J → ℂ) :
    permutation e * diagonal d * (permutation e)ᴴ = diagonal (fun i => d (e i)) := by
  rw [permutation_conjugation]
  ext i j
  by_cases h : i = j
  · subst j; simp
  · have he : e i ≠ e j := fun he => h (e.injective he)
    simp [submatrix_apply, h, he]

theorem reordered_A (t : ℝ) :
    permutation equivalenceA * blockRepeat 2 (pairA t) * (permutation equivalenceA)ᴴ =
      assemble (fun p => leftSmall p t) := by
  rw [pairA, repeated_diagonal, permutation_diagonal]
  simp only [assemble, leftSmall, blockDiagonal_diagonal]
  ext q r
  by_cases hqr : q = r
  · subst r
    simp only [diagonal_apply, ite_true]
    rcases q with ⟨i, p⟩
    fin_cases i <;> simp [equivalenceA, oldA, diagA, entryA, triple, position, copyPosition]
  · simp [hqr]

theorem reordered_B (t : ℝ) :
    permutation equivalenceB * blockRepeat 2 (pairB t) * (permutation equivalenceB)ᴴ =
      -assemble (fun p => rightSmall p t) := by
  rw [pairB, repeated_diagonal, permutation_diagonal]
  simp only [assemble, rightSmall, blockDiagonal_diagonal]
  ext q r
  by_cases hqr : q = r
  · subst r
    simp only [Matrix.neg_apply, diagonal_apply, ite_true]
    rcases q with ⟨i, p⟩
    fin_cases i <;> simp [equivalenceB, oldB, diagB, entryB, triple, position, copyPosition]
  · simp [Matrix.neg_apply, hqr]

noncomputable def rotation : Matrix Index Index ℂ := assemble (fun _ => refR)
noncomputable def globalPath (t : ℝ) : Matrix Index Index ℂ :=
  path (assemble UpperWitnessData.X2) (assemble UpperWitnessData.X3)
    (assemble UpperWitnessData.X4) t
noncomputable def witness (t : ℝ) : Matrix Index Index ℂ :=
  rotation * NormedSpace.exp (-globalPath t)

theorem assemble_skew (A : Fin 12 → Matrix (Fin 3) (Fin 3) ℂ) (hA : ∀ p, (A p)ᴴ = -A p) :
    (assemble A)ᴴ = -assemble A := by
  rw [assemble_star]
  have he : (fun p => (A p)ᴴ) = (fun p => -A p) := funext hA
  rw [he, assemble_neg]

theorem globalPath_skew (t : ℝ) : (globalPath t)ᴴ = -globalPath t := by
  have h2 := assemble_skew UpperWitnessData.X2 (fun p => (generators_skew p).1)
  have h3 := assemble_skew UpperWitnessData.X3 (fun p => (generators_skew p).2.1)
  have h4 := assemble_skew UpperWitnessData.X4 (fun p => (generators_skew p).2.2)
  simp only [globalPath, path, conjTranspose_add, conjTranspose_smul, star_trivial,
    h2, h3, h4, smul_neg]
  module

theorem rotation_unitary : rotationᴴ * rotation = 1 := by
  simp only [rotation, assemble_star, assemble_mul, refR_unitary, assemble_one]

theorem witness_unitary (t : ℝ) : (witness t)ᴴ * witness t = 1 := by
  have he := exp_unitary (-globalPath t) (by rw [conjTranspose_neg, globalPath_skew])
  simp only [witness, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc rotationᴴ rotation, rotation_unitary, Matrix.one_mul, he]

theorem exp_negative_star (t : ℝ) :
    (NormedSpace.exp (-globalPath t))ᴴ = NormedSpace.exp (globalPath t) := by
  let : NormedAlgebra ℚ (Matrix Index Index ℂ) := .restrictScalars ℚ ℂ _
  change star (NormedSpace.exp (-globalPath t)) = _
  rw [NormedSpace.star_exp]
  change NormedSpace.exp ((-globalPath t)ᴴ) = _
  rw [conjTranspose_neg, globalPath_skew, neg_neg]

theorem right_global_jet (t : ℝ) :
    rotationᴴ * assemble (fun p => rightSmall p t) * rotation =
      jet (assemble fun _ => C) (assemble N2) (assemble N3) (assemble N4) t := by
  simp only [rotation, assemble_star, assemble_mul]
  have he : (fun p => refRᴴ * rightSmall p t * refR) =
      (fun p => jet C (N2 p) (N3 p) (N4 p) t) := funext (fun p => rightSmall_jet p t)
  rw [he, assemble_jet]

theorem actual_residual (t : ℝ) :
    permutation equivalenceA * blockRepeat 2 (pairA t) * (permutation equivalenceA)ᴴ -
      (witness t)ᴴ * (permutation equivalenceB * blockRepeat 2 (pairB t) *
        (permutation equivalenceB)ᴴ) * witness t = globalResidual t := by
  rw [reordered_A, reordered_B]
  simp only [witness, conjTranspose_mul, exp_negative_star, Matrix.mul_neg,
    Matrix.neg_mul, sub_neg_eq_add]
  have he : assemble (fun p => leftSmall p t) =
      jet (assemble fun _ => refA) (assemble L2) (assemble L3) (assemble L4) t := by
    simp_rw [leftSmall_jet]
    exact assemble_jet _ _ _ _ t
  rw [he]
  calc
    _ = jet (assemble fun _ => refA) (assemble L2) (assemble L3) (assemble L4) t +
        NormedSpace.exp (globalPath t) *
          (rotationᴴ * assemble (fun p => rightSmall p t) * rotation) *
            NormedSpace.exp (-globalPath t) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [right_global_jet]; rfl

theorem doubled_bound : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    orbitDist (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t)) ^ 2 ≤ 27 / 13 + K * t ^ 5 := by
  obtain ⟨K, hK⟩ := global_norm_upper
  refine ⟨K, hK.mono ?_⟩
  intro t ht
  have ho := orbitDist_le_of_isometry (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t))
    (permutation equivalenceA) (permutation equivalenceB) (permutation_left equivalenceA)
    (permutation_right equivalenceB) (witness t) (witness_unitary t)
  rw [actual_residual] at ho
  exact (pow_le_pow_left₀ (orbitDist_nonneg _ _) ho 2).trans ht

end Proof.UpperAssembly
