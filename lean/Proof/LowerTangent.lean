/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSlice
/-! Explicit lifted tangent decomposition for the gauge-fixed slice. -/
@[expose] public section
namespace Proof.LowerTangent
open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator
abbrev Big (m : ℕ) := Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ
abbrev Small (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

noncomputable def block (m : ℕ) (a b : Fin 3) : Big m →L[ℝ] Small m where
  toFun Z := fun i j => Z (i, a) (j, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

noncomputable def lift (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) : Small m →L[ℝ] Big m where
  toFun H := fun p q => A p.2 q.2 * H p.1 q.1
  map_add' H K := by
    funext p q
    change A p.2 q.2 * (H p.1 q.1 + K p.1 q.1) = _
    exact mul_add _ _ _
  map_smul' c H := by
    funext p q
    change A p.2 q.2 * ((c : ℂ) * H p.1 q.1) = (c : ℂ) * (A p.2 q.2 * H p.1 q.1)
    ring
  cont := by fun_prop

noncomputable def realPart (m : ℕ) : Small m →L[ℝ] Small m :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (starL' ℝ : Small m ≃L[ℝ] Small m).toContinuousLinearMap)
noncomputable def imagPart (m : ℕ) : Small m →L[ℝ] Small m :=
  (-Complex.I : ℂ) • ((1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ _ - (starL' ℝ : Small m ≃L[ℝ] Small m).toContinuousLinearMap))

@[simp] theorem lift_apply (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (H : Small m) (p q : Fin m × Fin 3) :
    lift m A H p q = A p.2 q.2 * H p.1 q.1 := rfl
@[simp] theorem block_apply (m : ℕ) (a b : Fin 3) (Z : Big m) (i j : Fin m) :
    block m a b Z i j = Z (i,a) (j,b) := rfl

theorem realPart_apply (m : ℕ) (H : Small m) :
    realPart m H = (1 / 2 : ℂ) • (H + Hᴴ) := by
  ext i j
  change ((1 / 2 : ℝ) : ℂ) * (H i j + star (H j i)) =
    (1 / 2 : ℂ) * (H i j + star (H j i))
  norm_num
theorem imagPart_apply (m : ℕ) (H : Small m) :
    imagPart m H = (-Complex.I / 2 : ℂ) • (H - Hᴴ) := by
  ext i j
  change -Complex.I * (((1 / 2 : ℝ) : ℂ) * (H i j - star (H j i))) =
    (-Complex.I / 2) * (H i j - star (H j i))
  push_cast
  ring

noncomputable def k0 (m : ℕ) : Big m →L[ℝ] Small m :=
  (8 * q5 / 15 : ℂ) • (imagPart m).comp (block m 0 2) +
    (4 * q2 / 3 : ℂ) • (imagPart m).comp (block m 1 2)
noncomputable def k1 (m : ℕ) : Big m →L[ℝ] Small m :=
  (4 * q5 / 3 : ℂ) • (imagPart m).comp (block m 0 2) -
    (2 * q2 / 3 : ℂ) • (imagPart m).comp (block m 1 2)
noncomputable def diagonalCoefficient (m : ℕ) (a : Fin 3) : Big m →L[ℝ] Small m :=
  (-Complex.I : ℂ) • block m a a -
    (![1 / 16, 10 / 16, 5 / 16] a : ℂ) • k0 m -
    (![10 / 16, 4 / 16, 2 / 16] a : ℂ) • k1 m
noncomputable def flatCoefficient (m : ℕ) : Big m →L[ℝ] Small m :=
  (4 * q2 : ℂ) • (realPart m).comp (block m 1 2)
noncomputable def transverse01 (m : ℕ) : Big m →L[ℝ] Small m :=
  (4 * q2 * q5 / 5 : ℂ) • (realPart m).comp (block m 0 1) +
    (3 / 5 : ℂ) • flatCoefficient m
noncomputable def transverse02 (m : ℕ) : Big m →L[ℝ] Small m :=
  (8 * q5 / 5 : ℂ) • (realPart m).comp (block m 0 2) -
    (2 / 5 : ℂ) • flatCoefficient m
noncomputable def transverseI (m : ℕ) : Big m →L[ℝ] Small m :=
  (4 * q2 * q5 / 5 : ℂ) • (imagPart m).comp (block m 0 1) -
    (1 / 2 : ℂ) • k0 m + k1 m
noncomputable def imagRot : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * q2 * q5 / 8) •
    (RigidityCertificate.MatrixUnits.unit 0 1 + RigidityCertificate.MatrixUnits.unit 1 0)
noncomputable def outerLeft (m : ℕ) : Big m →L[ℝ] Big m :=
  ∑ a : Fin 3, (lift m (Complex.I • RigidityCertificate.MatrixUnits.unit a a)).comp
    (diagonalCoefficient m a)
noncomputable def outerRight (m : ℕ) : Big m →L[ℝ] Big m :=
  (lift m (Complex.I • (refR * RigidityCertificate.MatrixUnits.unit 0 0 * refR))).comp (k0 m) +
  (lift m (Complex.I • (refR * RigidityCertificate.MatrixUnits.unit 1 1 * refR))).comp (k1 m)
noncomputable def transverse (m : ℕ) : Big m →L[ℝ] Big m :=
  (lift m (rot 0 1)).comp (transverse01 m) +
  (lift m (rot 0 2)).comp (transverse02 m) +
  (lift m imagRot).comp (transverseI m)
noncomputable def flat (m : ℕ) : Big m →L[ℝ] Big m :=
  (lift m (inputX 3)).comp (flatCoefficient m)
noncomputable def middle (m : ℕ) : Big m →L[ℝ] Big m := flat m + transverse m

theorem reflected_unit_apply (a i j : Fin 3) :
    (refR * RigidityCertificate.MatrixUnits.unit a a * refR) i j = refR i a * refR a j := by
  fin_cases a <;> simp [RigidityCertificate.MatrixUnits.unit, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.single_apply]

theorem realPart_star (m : ℕ) (H : Small m) : (realPart m H)ᴴ = realPart m H := by
  simp only [realPart_apply, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
  module

theorem imagPart_star (m : ℕ) (H : Small m) : (imagPart m H)ᴴ = imagPart m H := by
  simp only [imagPart_apply, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, star_div₀, star_neg, Complex.star_def, Complex.conj_I,
    star_ofNat]
  module

theorem k0_star (m : ℕ) (Z : Big m) : (k0 m Z)ᴴ = k0 m Z := by
  simp [k0, conjTranspose_add, conjTranspose_smul, imagPart_star, q2, q5]
theorem k1_star (m : ℕ) (Z : Big m) : (k1 m Z)ᴴ = k1 m Z := by
  simp [k1, conjTranspose_sub, conjTranspose_smul, imagPart_star, q2, q5]
theorem flatCoefficient_star (m : ℕ) (Z : Big m) :
    (flatCoefficient m Z)ᴴ = flatCoefficient m Z := by
  simp [flatCoefficient, conjTranspose_smul, realPart_star, q2]
theorem transverse01_star (m : ℕ) (Z : Big m) :
    (transverse01 m Z)ᴴ = transverse01 m Z := by
  simp [transverse01, conjTranspose_add, conjTranspose_smul, realPart_star,
    flatCoefficient_star, q2, q5]
theorem transverse02_star (m : ℕ) (Z : Big m) :
    (transverse02 m Z)ᴴ = transverse02 m Z := by
  simp [transverse02, conjTranspose_sub, conjTranspose_smul, realPart_star,
    flatCoefficient_star, q5]
theorem transverseI_star (m : ℕ) (Z : Big m) :
    (transverseI m Z)ᴴ = transverseI m Z := by
  simp [transverseI, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, imagPart_star,
    k0_star, k1_star, q2, q5]

theorem diagonalCoefficient_star (m : ℕ) (Z : Big m) (hZ : Zᴴ = -Z) (a : Fin 3) :
    (diagonalCoefficient m a Z)ᴴ = diagonalCoefficient m a Z := by
  have hb : (block m a a Z)ᴴ = -block m a a Z := by
    ext i j
    exact congrArg (fun M : Big m => M (i,a) (j,a)) hZ
  have hbase : ((-Complex.I : ℂ) • block m a a Z)ᴴ = (-Complex.I : ℂ) • block m a a Z := by
    rw [conjTranspose_smul, hb]
    simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_neg]
    module
  change ((-Complex.I : ℂ) • block m a a Z -
    (![1 / 16, 10 / 16, 5 / 16] a : ℂ) • k0 m Z -
    (![10 / 16, 4 / 16, 2 / 16] a : ℂ) • k1 m Z)ᴴ = _
  rw [conjTranspose_sub, conjTranspose_sub, hbase, conjTranspose_smul,
    conjTranspose_smul, k0_star, k1_star]
  fin_cases a <;> simp [diagonalCoefficient]

theorem lift_skew (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m)
    (hA : Aᴴ = -A) (hH : Hᴴ = H) : (lift m A H)ᴴ = -lift m A H := by
  ext p q
  change star (A q.2 p.2 * H q.1 p.1) = -(A p.2 q.2 * H p.1 q.1)
  have ha : star (A q.2 p.2) = -A p.2 q.2 := congrArg (fun M => M p.2 q.2) hA
  have hh : star (H q.1 p.1) = H p.1 q.1 := congrArg (fun M => M p.1 q.1) hH
  rw [star_mul, ha, hh]
  ring

theorem skew_add {I : Type*} (A B : Matrix I I ℂ)
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) : (A + B)ᴴ = -(A + B) := by
  rw [conjTranspose_add, hA, hB, neg_add]

theorem diagonal_unit_skew (a : Fin 3) :
    (Complex.I • RigidityCertificate.MatrixUnits.unit a a)ᴴ =
    -(Complex.I • RigidityCertificate.MatrixUnits.unit a a) := by
  simp [conjTranspose_smul, RigidityCertificate.MatrixUnits.unit_star]

theorem refR_star : refRᴴ = refR := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [refR_eq, conjTranspose_apply]

theorem reflected_unit_skew (a : Fin 3) :
    (Complex.I • (refR * RigidityCertificate.MatrixUnits.unit a a * refR))ᴴ =
    -(Complex.I • (refR * RigidityCertificate.MatrixUnits.unit a a * refR)) := by
  simp only [conjTranspose_smul, conjTranspose_mul, refR_star,
    RigidityCertificate.MatrixUnits.unit_star, Complex.star_def, Complex.conj_I]
  simp only [Matrix.mul_assoc, neg_smul]

theorem imagRot_star : imagRotᴴ = -imagRot := by
  simp [imagRot, conjTranspose_smul, conjTranspose_add,
    RigidityCertificate.MatrixUnits.unit_star, q2, q5, add_comm]
  module

theorem outerLeft_star (m : ℕ) (Z : Big m) (hZ : Zᴴ = -Z) :
    (outerLeft m Z)ᴴ = -outerLeft m Z := by
  simp only [outerLeft, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    conjTranspose_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact lift_skew m _ _ (diagonal_unit_skew a) (diagonalCoefficient_star m Z hZ a)

theorem outerRight_star (m : ℕ) (Z : Big m) : (outerRight m Z)ᴴ = -outerRight m Z := by
  exact skew_add _ _
    (lift_skew m _ _ (reflected_unit_skew 0) (k0_star m Z))
    (lift_skew m _ _ (reflected_unit_skew 1) (k1_star m Z))

theorem transverse_star (m : ℕ) (Z : Big m) : (transverse m Z)ᴴ = -transverse m Z := by
  exact skew_add _ _ (skew_add _ _
    (lift_skew m _ _ (rot_star 0 1) (transverse01_star m Z))
    (lift_skew m _ _ (rot_star 0 2) (transverse02_star m Z)))
    (lift_skew m _ _ imagRot_star (transverseI_star m Z))

theorem middle_star (m : ℕ) (Z : Big m) : (middle m Z)ᴴ = -middle m Z := by
  exact skew_add _ _ (lift_skew m _ _ (inputX_star 3) (flatCoefficient_star m Z))
    (transverse_star m Z)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
-- The nine lifted block equations require scalar normalization with two square roots.
theorem decomposition (m : ℕ) (Z : Big m) (hZ : Zᴴ = -Z) :
    outerLeft m Z + middle m Z + outerRight m Z = Z := by
  have hs (a b : Fin 3) (i j : Fin m) : star (Z (j, b) (i, a)) = -Z (i, a) (j, b) :=
    congrArg (fun M : Big m => M (i, a) (j, b)) hZ
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h5
  have h2_3 := root_pow_reduce _ _ h2 3
  have h5_3 := root_pow_reduce _ _ h5 3
  norm_num at h2_3 h5_3
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [outerLeft, middle, flat, transverse, outerRight, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
    lift_apply]
  rw [reflected_unit_apply, reflected_unit_apply]
  fin_cases a <;> fin_cases b <;>
    simp [diagonalCoefficient, transverse01, transverse02, transverseI, flatCoefficient,
      k0, k1, realPart_apply, imagPart_apply, block_apply, rot, imagRot, inputX, roots,
      RigidityCertificate.MatrixUnits.unit, refR_eq, conjTranspose_apply, hs, q2, q5] <;>
    ring_nf <;> simp only [h2, h5, h2_3, h5_3, Complex.I_sq] <;> ring_nf

noncomputable def rawRight (m : ℕ) : Big m →L[ℝ] Big m :=
  (lift m (Complex.I • RigidityCertificate.MatrixUnits.unit 0 0)).comp (k0 m) +
    (lift m (Complex.I • RigidityCertificate.MatrixUnits.unit 1 1)).comp (k1 m)

theorem rawRight_star (m : ℕ) (Z : Big m) : (rawRight m Z)ᴴ = -rawRight m Z := by
  exact skew_add _ _ (lift_skew m _ _ (diagonal_unit_skew 0) (k0_star m Z))
    (lift_skew m _ _ (diagonal_unit_skew 1) (k1_star m Z))

open scoped Kronecker in
theorem lift_eq_kronecker (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    lift m A H = H ⊗ₖ A := by
  ext p q
  simp [lift_apply, mul_comm]

open scoped Kronecker in
theorem reflected_lift (m : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (H : Small m) :
    blockRepeat m refR * lift m A H * blockRepeat m refR = lift m (refR * A * refR) H := by
  simp only [blockRepeat_eq_kronecker, lift_eq_kronecker, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem outerRight_eq (m : ℕ) (Z : Big m) :
    outerRight m Z = blockRepeat m refR * rawRight m Z * blockRepeat m refR := by
  simp only [outerRight, rawRight, _root_.add_apply, ContinuousLinearMap.comp_apply,
    Matrix.mul_add, Matrix.add_mul, reflected_lift, Matrix.mul_smul, Matrix.smul_mul]

def BlockDiagonal (m : ℕ) (A : Big m) : Prop :=
  ∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → A p q = 0

theorem diagonal_lift_blocks (m : ℕ) (a : Fin 3) (H : Small m) :
    BlockDiagonal m (lift m (Complex.I • RigidityCertificate.MatrixUnits.unit a a) H) := by
  intro p q hpq
  have hn : ¬ (a = p.2 ∧ a = q.2) := by
    rintro ⟨hp, hq⟩
    exact hpq (hp.symm.trans hq)
  simp [lift_apply, RigidityCertificate.MatrixUnits.unit, hn]

theorem blockDiagonal_add (m : ℕ) (A B : Big m) (ha : BlockDiagonal m A)
    (hb : BlockDiagonal m B) : BlockDiagonal m (A + B) := by
  intro p q h
  simp only [Matrix.add_apply, ha p q h, hb p q h, add_zero]

theorem outerLeft_blocks (m : ℕ) (Z : Big m) : BlockDiagonal m (outerLeft m Z) := by
  simp only [outerLeft, Fin.sum_univ_three]
  exact blockDiagonal_add m _ _ (blockDiagonal_add m _ _
    (diagonal_lift_blocks m 0 _) (diagonal_lift_blocks m 1 _)) (diagonal_lift_blocks m 2 _)

theorem rawRight_blocks (m : ℕ) (Z : Big m) : BlockDiagonal m (rawRight m Z) :=
  blockDiagonal_add m _ _ (diagonal_lift_blocks m 0 _) (diagonal_lift_blocks m 1 _)

theorem exp_blocks (m : ℕ) (A : Big m) (hA : BlockDiagonal m A) :
    BlockDiagonal m (NormedSpace.exp A) := by
  have hc (a : Fin 3) : Commute A (RigidityProjections.spectralProjection m a) := by
    change A * _ = _ * A
    ext p q
    simp only [RigidityProjections.spectralProjection, mul_diagonal, diagonal_mul]
    by_cases hp : p.2 = a <;> by_cases hq : q.2 = a
    · simp [hp, hq]
    · have hn : p.2 ≠ q.2 := by intro h; exact hq (h ▸ hp)
      simp [hp, hq, hA p q hn]
    · have hn : p.2 ≠ q.2 := by intro h; exact hp (h.symm ▸ hq)
      simp [hp, hq, hA p q hn]
    · simp [hp, hq]
  intro p q hpq
  have he := congrArg (fun M : Big m => M p q) (hc p.2).exp_left.eq
  simpa [RigidityProjections.spectralProjection, mul_diagonal, diagonal_mul,
    hpq, Ne.symm hpq] using he.symm

end Proof.LowerTangent
