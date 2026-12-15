/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerFamilyJets
/-! The actual necessary Schur inequality and its bounds before a quadratic rate. -/
@[expose] public section
namespace Proof.LowerSchurFamily
open Matrix Filter Asymptotics LowerTangent LowerBridge LowerFamilyJets LowerSchurGeometry
open LowerCompression LowerTaylor UpperGeometry
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable def commutator : Big 6 →L[ℝ] Big 6 where
  toFun X := X * blockRepeat 6 C - blockRepeat 6 C * X
  map_add' A B := by simp only [Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' r A := by simp [smul_sub]
  cont := by fun_prop
noncomputable def first (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  left t Y + right t Y + commutator X
noncomputable def second (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  (X * right t Y - right t Y * X) + (1 / 2 : ℂ) • (X * commutator X - commutator X * X)
noncomputable def quad (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  LowerSchurGeometry.quadratic 6 (first t Y X) (second t Y X)
noncomputable def test (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  LowerCompression.test 6 (first t Y X)
noncomputable def error (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  (test t Y X)ᴴ * ((residual t Y X)ᴴ * residual t Y X) * test t Y X -
    (27 / 13 : ℂ) • ((test t Y X)ᴴ * test t Y X) -
      (compressedLinear (first t Y X) + quad t Y X)
noncomputable def upper (C₀ t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) : Big 6 :=
  ((C₀ * t ^ 5 : ℝ) : ℂ) • ((test t Y X)ᴴ * test t Y X) +
    algebraMap ℝ (Big 6) ‖error t Y X‖ - compressedLinear (left t Y + right t Y) - quad t Y X
noncomputable def scale (t : ℝ) (X : Big 6) : ℝ := ‖X‖ + t ^ 2
noncomputable def coarse (t : ℝ) (X : Big 6) : ℝ := t ^ 2 + ‖X‖ ^ 2

theorem necessary (C₀ t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6)
    (hb : ‖residual t Y X‖ ^ 2 ≤ 27 / 13 + C₀ * t ^ 5) :
    LowerTransverse.variation 6 X ≤ upper C₀ t Y X := by
  have hn := LowerCompression.necessary_order 6 (fun _ : Unit => residual t Y X)
    (fun _ : Unit => first t Y X) (fun _ : Unit => second t Y X) ()
      (27 / 13 + C₀ * t ^ 5) hb
  change compressedLinear (first t Y X) + quad t Y X ≤
    (((27 / 13 + C₀ * t ^ 5) - 27 / 13 : ℝ) : ℂ) •
      ((test t Y X)ᴴ * test t Y X) + algebraMap ℝ (Big 6) ‖error t Y X‖ at hn
  rw [show (27 / 13 + C₀ * t ^ 5) - 27 / 13 = C₀ * t ^ 5 by ring,first,map_add] at hn
  change compressedLinear (left t Y + right t Y) + LowerTransverse.variation 6 X +
    quad t Y X ≤ _ at hn
  calc LowerTransverse.variation 6 X =
      (compressedLinear (left t Y + right t Y) + LowerTransverse.variation 6 X + quad t Y X) -
        compressedLinear (left t Y + right t Y) - quad t Y X := by abel
       _ ≤ _ := sub_le_sub_right (sub_le_sub_right hn _) _

variable {α : Type*}
theorem scale_nonneg (t : ℝ) (X : Big 6) : 0 ≤ scale t X :=
  add_nonneg (norm_nonneg _) (sq_nonneg _)
theorem coarse_nonneg (t : ℝ) (X : Big 6) : 0 ≤ coarse t X :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem scale_tendsto (l : Filter α) (t : α → ℝ) (X : α → Big 6)
    (ht : Tendsto t l (𝓝 0)) (hx : Tendsto X l (𝓝 0)) :
    Tendsto (fun a => scale (t a) (X a)) l (𝓝 0) := by
  simpa only [scale,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using hx.norm.add (ht.pow 2)

theorem self_in_scale (l : Filter α) (t : α → ℝ) (X : α → Big 6) :
    X =O[l] (fun a => scale (t a) (X a)) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro a
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg _ _)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem square_in_scale (l : Filter α) (t : α → ℝ) (X : α → Big 6) :
    (fun a => t a ^ 2) =O[l] (fun a => scale (t a) (X a)) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro a
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (scale_nonneg _ _),
    abs_of_nonneg (sq_nonneg (t a))]
  exact le_add_of_nonneg_left (norm_nonneg _)

theorem first_order (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) : (fun a => first (t a) (fun j => Y j a) (X a)) =O[l]
      (fun a => scale (t a) (X a)) := by
  have hl := (left_order l t ht Y hy).trans (square_in_scale l t X)
  have hn := (right_order l t ht Y hy).trans (square_in_scale l t X)
  have hc := (commutator.isBigO_comp X l).trans (self_in_scale l t X)
  exact (hl.add hn).add hc

theorem second_order (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) : (fun a => second (t a) (fun j => Y j a) (X a)) =O[l]
      (fun a => scale (t a) (X a) ^ 2) := by
  let u : α → ℝ := fun a => scale (t a) (X a)
  have hx : X =O[l] u := self_in_scale l t X
  have hn : (fun a => right (t a) (fun j => Y j a)) =O[l] u :=
    (right_order l t ht Y hy).trans (square_in_scale l t X)
  have hc : (fun a => commutator (X a)) =O[l] u :=
    (commutator.isBigO_comp X l).trans hx
  have hxn : (fun a => X a * right (t a) (fun j => Y j a)) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hx.mul hn
  have hnx : (fun a => right (t a) (fun j => Y j a) * X a) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hn.mul hx
  have hxc : (fun a => X a * commutator (X a)) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hx.mul hc
  have hcx : (fun a => commutator (X a) * X a) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hc.mul hx
  exact (hxn.sub hnx).add ((hxc.sub hcx).const_smul_left (1 / 2 : ℂ))

theorem quad_order (l : Filter α) (u : α → ℝ) (M J : α → Big 6)
    (hm : M =O[l] u) (hj : J =O[l] (fun a => u a ^ 2)) :
    (fun a => LowerSchurGeometry.quadratic 6 (M a) (J a)) =O[l] (fun a => u a ^ 2) := by
  have hms : (fun a => (M a)ᴴ) =O[l] u := bigO_star l u M hm
  have hmm : (fun a => (M a)ᴴ * M a) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hms.mul hm
  have hlm := linear_order 6 l u M hm
  have hlj := linear_order 6 l (fun a => u a ^ 2) J hj
  have hhh : (fun a => LowerSchurGeometry.linear 6 (M a) * Fm 6 *
      LowerSchurGeometry.linear 6 (M a)) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using (right_order 6 l u _ hlm (Fm 6)).mul hlm
  have hsum := (hmm.add hlj).add (hhh.const_smul_left (13 / 23 : ℂ))
  exact right_order 6 l (fun a => u a ^ 2) _ (hsum.const_mul_left (Em 6)) (Em 6)

theorem reference_sum : blockRepeat 6 refA + blockRepeat 6 C = Dm 6 := by
  simp only [C,blockRepeat_sub,Dm]
  abel

theorem residual_jet (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) (hx : Tendsto X l (𝓝 0)) :
    (fun a => residual (t a) (fun j => Y j a) (X a) -
      LowerTaylor.jet (Dm 6) (fun a => first (t a) (fun j => Y j a) (X a))
        (fun a => second (t a) (fun j => Y j a) (X a)) a) =O[l]
          (fun a => scale (t a) (X a) ^ 3) := by
  let u : α → ℝ := fun a => scale (t a) (X a)
  have hu : Tendsto u l (𝓝 0) := scale_tendsto l t X ht hx
  have hn := (right_order l t ht Y hy).trans (square_in_scale l t X)
  convert LowerTaylor.residual_error l u hu (blockRepeat 6 refA) (blockRepeat 6 C)
    (fun a => left (t a) (fun j => Y j a)) (fun a => right (t a) (fun j => Y j a)) X
      (self_in_scale l t X) hn using 1
  funext a
  rw [reference_sum]
  rfl

theorem error_order (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) (hx : Tendsto X l (𝓝 0)) :
    (fun a => error (t a) (fun j => Y j a) (X a)) =O[l]
      (fun a => scale (t a) (X a) ^ 3) := by
  have he (a : α) : error (t a) (fun j => Y j a) (X a) = LowerCompression.remainder 6
      (fun a => residual (t a) (fun j => Y j a) (X a))
      (fun a => first (t a) (fun j => Y j a) (X a))
      (fun a => second (t a) (fun j => Y j a) (X a)) a := rfl
  simp_rw [he]
  exact LowerCompression.remainder_order 6 l _ (scale_tendsto l t X ht hx) _ _ _
    (first_order l t ht Y hy X) (second_order l t ht Y hy X) (residual_jet l t ht Y hy X hx)

theorem square_in_coarse (l : Filter α) (t : α → ℝ) (X : α → Big 6) :
    (fun a => t a ^ 2) =O[l] (fun a => coarse (t a) (X a)) := by
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
  intro a
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (coarse_nonneg _ _),
    abs_of_nonneg (sq_nonneg (t a))]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem scale_square_coarse (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (X : α → Big 6) : (fun a => scale (t a) (X a) ^ 2) =O[l]
      (fun a => coarse (t a) (X a)) := by
  have ht2 : Tendsto (fun a => t a ^ 2) l (𝓝 (0 : ℝ)) := by simpa using ht.pow 2
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with a ha
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (scale (t a) (X a))),
    abs_of_nonneg (coarse_nonneg (t a) (X a))]
  dsimp only [scale,coarse]
  have hs := mul_le_mul_of_nonneg_right ha.le (sq_nonneg (t a))
  nlinarith [sq_nonneg (‖X a‖ - t a ^ 2)]

theorem test_bounded (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) (hx : Tendsto X l (𝓝 0)) :
    (fun a => test (t a) (fun j => Y j a) (X a)) =O[l] (fun _ : α => (1 : ℝ)) := by
  have hc := correction_order 6 l _ _ (first_order l t ht Y hy X)
  have hct := hc.trans_tendsto (scale_tendsto l t X ht hx)
  have htl : Tendsto (fun a => test (t a) (fun j => Y j a) (X a)) l (𝓝 (Em 6)) := by
    simpa only [test,LowerCompression.test,add_zero] using tendsto_const_nhds.add hct
  exact htl.isBigO_one ℝ

theorem test_gram_bounded (l : Filter α) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) (hx : Tendsto X l (𝓝 0)) :
    (fun a => (test (t a) (fun j => Y j a) (X a))ᴴ *
      test (t a) (fun j => Y j a) (X a)) =O[l] (fun _ : α => (1 : ℝ)) := by
  have hb := test_bounded l t ht Y hy X hx
  simpa only [one_mul] using (bigO_star l (fun _ : α => (1 : ℝ)) _ hb).mul hb

theorem real_smul_big (r : ℝ) (A : Big 6) : (r : ℂ) • A = r • A := by
  ext p q
  simp [Matrix.smul_apply,Complex.real_smul]

theorem upper_order (l : Filter α) (C₀ : ℝ) (t : α → ℝ) (ht : Tendsto t l (𝓝 0))
    (Y : Fin 3 → α → Small 6) (hy : ∀ j a, Y j a ∈ LowerFamilies.orbit j)
    (X : α → Big 6) (hx : Tendsto X l (𝓝 0)) :
    (fun a => upper C₀ (t a) (fun j => Y j a) (X a)) =O[l]
      (fun a => coarse (t a) (X a)) := by
  let u : α → ℝ := fun a => scale (t a) (X a)
  let v : α → ℝ := fun a => coarse (t a) (X a)
  have hu : Tendsto u l (𝓝 0) := scale_tendsto l t X ht hx
  have huv : (fun a => u a ^ 2) =O[l] v := scale_square_coarse l t ht X
  have htv : (fun a => t a ^ 2) =O[l] v := square_in_coarse l t X
  have hm := first_order l t ht Y hy X
  have hj := second_order l t ht Y hy X
  have hq : (fun a => quad (t a) (fun j => Y j a) (X a)) =O[l] v :=
    (quad_order l u _ _ hm hj).trans huv
  have hr : (fun a => error (t a) (fun j => Y j a) (X a)) =O[l] (fun a => u a ^ 2) :=
    (error_order l t ht Y hy X hx).trans (power_dominated l u hu 3 2 (by decide))
  have hi : (fun _ : α => (1 : Big 6)) =O[l] (fun _ : α => (1 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : α => (1 : Big 6)) l (𝓝 1)).isBigO_one ℝ
  have hra : (fun a => algebraMap ℝ (Big 6) ‖error (t a) (fun j => Y j a) (X a)‖) =O[l] v := by
    have hh : (fun a => ‖error (t a) (fun j => Y j a) (X a)‖ • (1 : Big 6)) =O[l]
        (fun a => u a ^ 2) := by
      simpa only [smul_eq_mul,mul_one] using hr.norm_left.smul hi
    simpa only [Algebra.algebraMap_eq_smul_one] using hh.trans huv
  have hl : (fun a => compressedLinear
      (left (t a) (fun j => Y j a) + right (t a) (fun j => Y j a))) =O[l] v :=
    (compressedLinear.isBigO_comp _ l).trans
      (((left_order l t ht Y hy).add (right_order l t ht Y hy)).trans htv)
  have hs : (fun a => C₀ * t a ^ 5) =O[l] (fun a => t a ^ 2) :=
    (power_dominated l t ht 5 2 (by decide)).const_mul_left C₀
  have htst : (fun a => (C₀ * t a ^ 5) •
      ((test (t a) (fun j => Y j a) (X a))ᴴ * test (t a) (fun j => Y j a) (X a))) =O[l] v := by
    have hh : (fun a => (C₀ * t a ^ 5) •
        ((test (t a) (fun j => Y j a) (X a))ᴴ * test (t a) (fun j => Y j a) (X a))) =O[l]
        (fun a => t a ^ 2) := by
      simpa only [smul_eq_mul,mul_one] using hs.smul (test_gram_bounded l t ht Y hy X hx)
    exact hh.trans htv
  simpa only [upper,real_smul_big] using ((htst.add hra).sub hl).sub hq
end Proof.LowerSchurFamily
