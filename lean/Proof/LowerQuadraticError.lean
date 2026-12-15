/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCompetitors
/-! The mixed quadratic error, bounded before an order-two rate is known. -/
@[expose] public section
namespace Proof.LowerQuadraticError
open Matrix Filter Asymptotics LowerTangent LowerSchurGeometry LowerSchurFamily LowerFamilyJets
open scoped Topology Matrix.Norms.L2Operator

noncomputable def pureJ (A : Big 6) : Big 6 := (1 / 2 : ℂ) • (A * commutator A - commutator A * A)
noncomputable def deltaM (B L N : Big 6) : Big 6 := L + N + commutator B
noncomputable def deltaJ (A B N : Big 6) : Big 6 :=
  (A * N - N * A) + (B * N - N * B) + (1 / 2 : ℂ) •
    ((A * commutator B - commutator B * A) +
      (B * commutator A - commutator A * B) + (B * commutator B - commutator B * B))
noncomputable def cross (M B J : Big 6) : Big 6 :=
  Em 6 * (Mᴴ * B + Bᴴ * M + Bᴴ * B + LowerSchurGeometry.linear 6 J +
    (13 / 23 : ℂ) •
      (LowerSchurGeometry.linear 6 M * Fm 6 * LowerSchurGeometry.linear 6 B +
        LowerSchurGeometry.linear 6 B * Fm 6 * LowerSchurGeometry.linear 6 M +
        LowerSchurGeometry.linear 6 B * Fm 6 * LowerSchurGeometry.linear 6 B)) * Em 6
noncomputable def mixedScale (r f : ℝ) : ℝ := r * f + f ^ 2

theorem first_split (t : ℝ) (Y : Fin 3 → Small 6) (A B : Big 6) :
    first t Y (A + B) = commutator A + deltaM B (LowerBridge.left t Y) (LowerBridge.right t Y) := by
  rw [first,map_add]
  unfold deltaM
  abel

theorem second_split (t : ℝ) (Y : Fin 3 → Small 6) (A B : Big 6) :
    second t Y (A + B) = pureJ A + deltaJ A B (LowerBridge.right t Y) := by
  rw [second,map_add]
  simp only [pureJ,deltaJ,Matrix.mul_add,Matrix.add_mul,smul_add,smul_sub]
  module

theorem difference (M B J K : Big 6) :
    LowerSchurGeometry.quadratic 6 (M + B) (J + K) -
      LowerSchurGeometry.quadratic 6 M J = cross M B K := by
  have hl (U V : Big 6) : LowerSchurGeometry.linear 6 (U + V) =
      LowerSchurGeometry.linear 6 U + LowerSchurGeometry.linear 6 V := hMap.map_add U V
  simp only [LowerSchurGeometry.quadratic,cross,hl,conjTranspose_add,Matrix.mul_add,
    Matrix.add_mul,smul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  module

theorem quad_split (t : ℝ) (Y : Fin 3 → Small 6) (A B : Big 6) :
    quad t Y (A + B) - LowerSchurGeometry.quadratic 6 (commutator A) (pureJ A) =
      cross (commutator A) (deltaM B (LowerBridge.left t Y) (LowerBridge.right t Y))
        (deltaJ A B (LowerBridge.right t Y)) := by
  rw [quad,first_split,second_split,difference]

variable {α : Type*}
theorem left_sum_dom (l : Filter α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) : f =O[l] (fun a => f a + g a) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro a
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (hf a),
    abs_of_nonneg (add_nonneg (hf a) (hg a))]
  exact le_add_of_nonneg_right (hg a)

theorem right_sum_dom (l : Filter α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) : g =O[l] (fun a => f a + g a) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro a
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (hg a),
    abs_of_nonneg (add_nonneg (hf a) (hg a))]
  exact le_add_of_nonneg_left (hf a)

theorem product_rf (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (U V : α → Big 6) (hu : U =O[l] r) (hv : V =O[l] f) :
    (fun a => U a * V a) =O[l] (fun a => mixedScale (r a) (f a)) :=
  (hu.mul hv).trans (left_sum_dom l _ _ (fun a => mul_nonneg (hr a) (hf a)) (fun _ => sq_nonneg _))

theorem product_fr (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (U V : α → Big 6) (hu : U =O[l] f) (hv : V =O[l] r) :
    (fun a => U a * V a) =O[l] (fun a => mixedScale (r a) (f a)) := by
  have hp : (fun a => U a * V a) =O[l] (fun a => r a * f a) := by
    simpa only [mul_comm] using hu.mul hv
  exact hp.trans (left_sum_dom l _ _ (fun a => mul_nonneg (hr a) (hf a)) (fun _ => sq_nonneg _))

theorem product_ff (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (U V : α → Big 6) (hu : U =O[l] f) (hv : V =O[l] f) :
    (fun a => U a * V a) =O[l] (fun a => mixedScale (r a) (f a)) := by
  have hp : (fun a => U a * V a) =O[l] (fun a => f a ^ 2) := by
    simpa only [← pow_two] using hu.mul hv
  exact hp.trans (right_sum_dom l _ _ (fun a => mul_nonneg (hr a) (hf a)) (fun _ => sq_nonneg _))

theorem deltaM_order (l : Filter α) (f : α → ℝ) (B L N : α → Big 6)
    (hb : B =O[l] f) (hl : L =O[l] f) (hn : N =O[l] f) :
    (fun a => deltaM (B a) (L a) (N a)) =O[l] f :=
  (hl.add hn).add ((commutator.isBigO_comp B l).trans hb)

theorem deltaJ_order (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (A B N : α → Big 6) (ha : A =O[l] r) (hb : B =O[l] f) (hn : N =O[l] f) :
    (fun a => deltaJ (A a) (B a) (N a)) =O[l] (fun a => mixedScale (r a) (f a)) := by
  have hca : (fun a => commutator (A a)) =O[l] r := (commutator.isBigO_comp A l).trans ha
  have hcb : (fun a => commutator (B a)) =O[l] f := (commutator.isBigO_comp B l).trans hb
  have hAN := (product_rf l r f hr hf A N ha hn).sub (product_fr l r f hr hf N A hn ha)
  have hBN := (product_ff l r f hr hf B N hb hn).sub (product_ff l r f hr hf N B hn hb)
  have hAcB := (product_rf l r f hr hf A _ ha hcb).sub (product_fr l r f hr hf _ A hcb ha)
  have hBcA := (product_fr l r f hr hf B _ hb hca).sub (product_rf l r f hr hf _ B hca hb)
  have hBcB := (product_ff l r f hr hf B _ hb hcb).sub (product_ff l r f hr hf _ B hcb hb)
  exact (hAN.add hBN).add (((hAcB.add hBcA).add hBcB).const_smul_left (1 / 2 : ℂ))

theorem cross_order (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (M B J : α → Big 6) (hm : M =O[l] r) (hb : B =O[l] f)
    (hj : J =O[l] (fun a => mixedScale (r a) (f a))) :
    (fun a => cross (M a) (B a) (J a)) =O[l] (fun a => mixedScale (r a) (f a)) := by
  let g : α → ℝ := fun a => mixedScale (r a) (f a)
  have hms : (fun a => (M a)ᴴ) =O[l] r := LowerTaylor.bigO_star l r M hm
  have hbs : (fun a => (B a)ᴴ) =O[l] f := LowerTaylor.bigO_star l f B hb
  have hMM := product_rf l r f hr hf _ B hms hb
  have hBM := product_fr l r f hr hf _ M hbs hm
  have hBB := product_ff l r f hr hf _ B hbs hb
  have hLM := LowerCompression.linear_order 6 l r M hm
  have hLB := LowerCompression.linear_order 6 l f B hb
  have hLJ := LowerCompression.linear_order 6 l g J hj
  have hMF := LowerCompression.right_order 6 l r _ hLM (Fm 6)
  have hBF := LowerCompression.right_order 6 l f _ hLB (Fm 6)
  have hMFB := product_rf l r f hr hf _ _ hMF hLB
  have hBFM := product_fr l r f hr hf _ _ hBF hLM
  have hBFB := product_ff l r f hr hf _ _ hBF hLB
  have hh := (((hMM.add hBM).add hBB).add hLJ).add
    (((hMFB.add hBFM).add hBFB).const_smul_left (13 / 23 : ℂ))
  exact LowerCompression.right_order 6 l g _ (hh.const_mul_left (Em 6)) (Em 6)

theorem quad_error_order (l : Filter α) (r f : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hf : ∀ a, 0 ≤ f a)
    (t : α → ℝ) (Y : Fin 3 → α → Small 6) (A B : α → Big 6)
    (ha : A =O[l] r) (hb : B =O[l] f)
    (hl : (fun a => LowerBridge.left (t a) (fun j => Y j a)) =O[l] f)
    (hn : (fun a => LowerBridge.right (t a) (fun j => Y j a)) =O[l] f) :
    (fun a => quad (t a) (fun j => Y j a) (A a + B a) -
      LowerSchurGeometry.quadratic 6 (commutator (A a)) (pureJ (A a))) =O[l]
        (fun a => mixedScale (r a) (f a)) := by
  simp_rw [quad_split]
  exact cross_order l r f hr hf _ _ _ ((commutator.isBigO_comp A l).trans ha)
    (deltaM_order l f B _ _ hb hl hn) (deltaJ_order l r f hr hf A B _ ha hb hn)
end Proof.LowerQuadraticError
