/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerSchurGeometry
/-! The necessary Schur expansion with a cubic remainder, before a quadratic rate is known. -/
@[expose] public section
namespace Proof.LowerCompression
open Matrix Filter Asymptotics LowerTangent LowerSchurGeometry LowerTaylor
open scoped Topology Matrix.Norms.L2Operator
variable {α : Type*}
noncomputable def test (m : ℕ) (M : Big m) := Em m + correction m M
noncomputable def remainder (m : ℕ) (f M J : α → Big m) (a : α) : Big m :=
  (test m (M a))ᴴ * ((f a)ᴴ * f a) * test m (M a) -
    (27 / 13 : ℂ) • ((test m (M a))ᴴ * test m (M a)) -
      (Em m * linear m (M a) * Em m + quadratic m (M a) (J a))

theorem right_order (m : ℕ) (l : Filter α) (u : α → ℝ) (f : α → Big m)
    (hf : f =O[l] u) (A : Big m) : (fun a => f a * A) =O[l] u := by
  have hc : (fun _ : α => A) =O[l] (fun _ : α => (1 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : α => A) l (𝓝 A)).isBigO_one ℝ
  simpa only [mul_one] using hf.mul hc

theorem linear_order (m : ℕ) (l : Filter α) (u : α → ℝ) (M : α → Big m)
    (hm : M =O[l] u) : (fun a => linear m (M a)) =O[l] u :=
  (hm.const_mul_left (Dm m)ᴴ).add (right_order m l u _ (bigO_star l u M hm) (Dm m))

theorem correction_order (m : ℕ) (l : Filter α) (u : α → ℝ) (M : α → Big m)
    (hm : M =O[l] u) : (fun a => correction m (M a)) =O[l] u :=
  (right_order m l u _ ((linear_order m l u M hm).const_mul_left (Fm m)) (Em m)).const_smul_left
    (13 / 23 : ℂ)

theorem remainder_order (m : ℕ) (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (f M J : α → Big m) (hm : M =O[l] u) (hj : J =O[l] fun a => u a ^ 2)
    (hf : (fun a => f a - jet (Dm m) M J a) =O[l] fun a => u a ^ 3) :
    remainder m f M J =O[l] fun a => u a ^ 3 := by
  let C : α → Big m := fun a => correction m (M a)
  let G₁ : α → Big m := fun a => linear m (M a)
  let G₂ : α → Big m := fun a => (M a)ᴴ * M a + linear m (J a)
  have hc : C =O[l] u := correction_order m l u M hm
  have hcs : (fun a => (C a)ᴴ) =O[l] u := bigO_star l u C hc
  have hg₁ : G₁ =O[l] u := linear_order m l u M hm
  have hmm : (fun a => (M a)ᴴ * M a) =O[l] fun a => u a ^ 2 := by
    simpa only [← pow_two] using (bigO_star l u M hm).mul hm
  have hg₂ : G₂ =O[l] fun a => u a ^ 2 := hmm.add (linear_order m l _ J hj)
  have hz : (fun _ : α => (0 : Big m)) =O[l] fun a => u a ^ 2 := zero_error l _
  have hfb := bounded_of_error l u hu f (Dm m) M J hm hj hf
  have hgb : (fun a => (f a)ᴴ * f a) =O[l] (fun _ : α => (1 : ℝ)) := by
    simpa only [one_mul] using (bigO_star l (fun _ => (1 : ℝ)) f hfb).mul hfb
  have hys : (fun a => (test m (M a))ᴴ - jet (Em m) (fun a => (C a)ᴴ) (fun _ => 0) a)
      =O[l] fun a => u a ^ 3 := by
    simpa only [test, conjTranspose_add, Em_star, jet, C, add_zero, sub_self] using
      (zero_error (ι := Fin m × Fin 3) l (fun a => u a ^ 3))
  have hge : (fun a => (f a)ᴴ * f a - jet (H₀ m) G₁ G₂ a) =O[l] fun a => u a ^ 3 :=
    gram_error l u hu f (Dm m) M J hm hj hf
  have hfirst := mul_error l u hu (fun a => (test m (M a))ᴴ)
    (fun a => (f a)ᴴ * f a) (Em m) (H₀ m) (fun a => (C a)ᴴ) (fun _ => 0) G₁ G₂
    hcs hz hg₁ hg₂ hys hge hgb
  simp only [Matrix.zero_mul, add_zero] at hfirst
  have hp₁ : (fun a => Em m * G₁ a + (C a)ᴴ * H₀ m) =O[l] u :=
    (hg₁.const_mul_left (Em m)).add (right_order m l u _ hcs (H₀ m))
  have hcg : (fun a => (C a)ᴴ * G₁ a) =O[l] fun a => u a ^ 2 := by
    simpa only [← pow_two] using hcs.mul hg₁
  have hp₂ : (fun a => Em m * G₂ a + (C a)ᴴ * G₁ a) =O[l] fun a => u a ^ 2 :=
    (hg₂.const_mul_left (Em m)).add hcg
  have hye : (fun a => test m (M a) - jet (Em m) C (fun _ => 0) a)
      =O[l] fun a => u a ^ 3 := by
    simpa only [test, jet, C, add_zero, sub_self] using
      (zero_error (ι := Fin m × Fin 3) l (fun a => u a ^ 3))
  have hyb : (fun a => test m (M a)) =O[l] (fun _ : α => (1 : ℝ)) := by
    exact (tendsto_const_nhds.add (hc.trans_tendsto hu)).isBigO_one ℝ
  have hfull := mul_error l u hu
    (fun a => (test m (M a))ᴴ * ((f a)ᴴ * f a)) (fun a => test m (M a))
    (Em m * H₀ m) (Em m)
    (fun a => Em m * G₁ a + (C a)ᴴ * H₀ m)
    (fun a => Em m * G₂ a + (C a)ᴴ * G₁ a) C (fun _ => 0)
    hp₁ hp₂ hc hz hfirst hye hyb
  have hq (a : α) : (Em m * G₁ a + (C a)ᴴ * H₀ m) * C a +
      (Em m * G₂ a + (C a)ᴴ * G₁ a) * Em m =
      quadratic m (M a) (J a) + (27 / 13 : ℂ) • ((C a)ᴴ * C a) :=
    sub_eq_iff_eq_add.mp (quadratic_identity m (M a) (J a))
  simp only [Matrix.mul_zero, zero_add, constant_identity, C, G₁, first_identity] at hfull
  change (fun a => (test m (M a))ᴴ * ((f a)ᴴ * f a) * test m (M a) -
    jet ((27 / 13 : ℂ) • Em m) (fun a => Em m * linear m (M a) * Em m)
      (fun a => (Em m * G₁ a + (C a)ᴴ * H₀ m) * C a +
        (Em m * G₂ a + (C a)ᴴ * G₁ a) * Em m) a) =O[l] (fun a => u a ^ 3) at hfull
  simp only [hq] at hfull
  have he (a : α) : remainder m f M J a =
      (test m (M a))ᴴ * ((f a)ᴴ * f a) * test m (M a) -
        jet ((27 / 13 : ℂ) • Em m) (fun a => Em m * linear m (M a) * Em m)
          (fun a => quadratic m (M a) (J a) + (27 / 13 : ℂ) • ((C a)ᴴ * C a)) a := by
    simp only [remainder, jet, test, test_norm_identity, C, smul_add]
    module
  change (fun a => remainder m f M J a) =O[l] (fun a => u a ^ 3)
  simpa only [he] using hfull

theorem quadratic_star (m : ℕ) (M J : Big m) :
    (quadratic m M J)ᴴ = quadratic m M J := by
  simp only [quadratic, conjTranspose_mul, Em_star, conjTranspose_add,
    conjTranspose_smul, linear_star, conjTranspose_conjTranspose, Fm_star,
    star_div₀, star_ofNat, Matrix.mul_assoc]

theorem remainder_star (m : ℕ) (f M J : α → Big m) (a : α) :
    (remainder m f M J a)ᴴ = remainder m f M J a := by
  simp only [remainder, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_smul, conjTranspose_add, Em_star, linear_star, quadratic_star,
    star_div₀, star_ofNat, Matrix.mul_assoc]

open scoped ComplexOrder MatrixOrder in
/-- The norm bound implies the actual necessary Schur inequality with its genuine remainder. -/
theorem necessary_order (m : ℕ) (f M J : α → Big m) (a : α) (ell : ℝ)
    (hb : ‖f a‖ ^ 2 ≤ ell) :
    Em m * linear m (M a) * Em m + quadratic m (M a) (J a) ≤
      ((ell - 27 / 13 : ℝ) : ℂ) • ((test m (M a))ᴴ * test m (M a)) +
        algebraMap ℝ (Big m) ‖remainder m f M J a‖ := by
  have ht := LowerSchur.test_gram_le (f a) (test m (M a)) ell hb
  have hr : -remainder m f M J a ≤ algebraMap ℝ (Big m) ‖remainder m f M J a‖ := by
    have hs : IsSelfAdjoint (-remainder m f M J a) := by
      change (-remainder m f M J a)ᴴ = -remainder m f M J a
      rw [conjTranspose_neg, remainder_star]
    simpa only [norm_neg] using IsSelfAdjoint.le_algebraMap_norm_self (-remainder m f M J a) hs
  calc Em m * linear m (M a) * Em m + quadratic m (M a) (J a) =
         ((test m (M a))ᴴ * ((f a)ᴴ * f a) * test m (M a) -
           (27 / 13 : ℂ) • ((test m (M a))ᴴ * test m (M a))) + -remainder m f M J a := by
           unfold remainder
           module
       _ ≤ ((ell : ℂ) • ((test m (M a))ᴴ * test m (M a)) -
           (27 / 13 : ℂ) • ((test m (M a))ᴴ * test m (M a))) +
             algebraMap ℝ (Big m) ‖remainder m f M J a‖ :=
           add_le_add (sub_le_sub_right ht _) hr
       _ = _ := by
         push_cast
         module
end Proof.LowerCompression
