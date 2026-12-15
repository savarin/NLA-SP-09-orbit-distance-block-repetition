/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerObstruction
/-! Uniform second-order expansions before any quadratic rate is known. -/
@[expose] public section
namespace Proof.LowerTaylor
open Matrix Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
noncomputable def jet (A₀ : M) (A₁ A₂ : α → M) (a : α) := A₀ + A₁ a + A₂ a

theorem jet_tendsto (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (A₀ : M) (A₁ A₂ : α → M) (h₁ : A₁ =O[l] u) (h₂ : A₂ =O[l] fun a => u a ^ 2) :
    Tendsto (jet A₀ A₁ A₂) l (𝓝 A₀) := by
  have ht₁ := h₁.trans_tendsto hu
  have ht₂ := h₂.trans_tendsto (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hu.pow 2)
  change Tendsto (fun a => A₀ + A₁ a + A₂ a) l (𝓝 A₀)
  simpa only [add_zero] using (tendsto_const_nhds.add ht₁).add ht₂

theorem jet_mul_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (A₀ B₀ : M) (A₁ A₂ B₁ B₂ : α → M)
    (ha₁ : A₁ =O[l] u) (ha₂ : A₂ =O[l] fun a => u a ^ 2)
    (hb₁ : B₁ =O[l] u) (hb₂ : B₂ =O[l] fun a => u a ^ 2) :
    (fun a => jet A₀ A₁ A₂ a * jet B₀ B₁ B₂ a -
      jet (A₀ * B₀) (fun a => A₀ * B₁ a + A₁ a * B₀)
        (fun a => A₀ * B₂ a + A₁ a * B₁ a + A₂ a * B₀) a) =O[l] (fun a => u a ^ 3) := by
  have h₁ : (fun a => A₁ a * B₂ a) =O[l] (fun a => u a ^ 3) := by
    simpa only [← pow_succ'] using ha₁.mul hb₂
  have h₂ : (fun a => A₂ a * B₁ a) =O[l] (fun a => u a ^ 3) := by
    simpa only [← pow_succ] using ha₂.mul hb₁
  have h₄₃ : (fun a => u a ^ 4) =O[l] (fun a => u a ^ 3) := by
    obtain ⟨C, hc⟩ := isBigO_iff.mp (hu.isBigO_one ℝ)
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hc] with a ha
    simp only [norm_one, mul_one] at ha
    calc ‖u a ^ 4‖ = ‖u a ^ 3‖ * ‖u a‖ := by rw [pow_succ, norm_mul]
         _ ≤ ‖u a ^ 3‖ * C := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
         _ = C * ‖u a ^ 3‖ := mul_comm _ _
  have h₃ : (fun a => A₂ a * B₂ a) =O[l] (fun a => u a ^ 3) := by
    have hh : (fun a => A₂ a * B₂ a) =O[l] (fun a => u a ^ 4) := by
      simpa only [← pow_add] using ha₂.mul hb₂
    exact hh.trans h₄₃
  have he (a : α) : jet A₀ A₁ A₂ a * jet B₀ B₁ B₂ a -
      jet (A₀ * B₀) (fun a => A₀ * B₁ a + A₁ a * B₀)
        (fun a => A₀ * B₂ a + A₁ a * B₁ a + A₂ a * B₀) a =
      A₁ a * B₂ a + A₂ a * B₁ a + A₂ a * B₂ a := by
    unfold jet
    noncomm_ring
  simp_rw [he]
  exact (h₁.add h₂).add h₃

theorem mul_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (f g : α → M) (A₀ B₀ : M) (A₁ A₂ B₁ B₂ : α → M)
    (ha₁ : A₁ =O[l] u) (ha₂ : A₂ =O[l] fun a => u a ^ 2)
    (hb₁ : B₁ =O[l] u) (hb₂ : B₂ =O[l] fun a => u a ^ 2)
    (hf : (fun a => f a - jet A₀ A₁ A₂ a) =O[l] fun a => u a ^ 3)
    (hg : (fun a => g a - jet B₀ B₁ B₂ a) =O[l] fun a => u a ^ 3)
    (hgb : g =O[l] (fun _ : α => (1 : ℝ))) :
    (fun a => f a * g a - jet (A₀ * B₀) (fun a => A₀ * B₁ a + A₁ a * B₀)
      (fun a => A₀ * B₂ a + A₁ a * B₁ a + A₂ a * B₀) a) =O[l] fun a => u a ^ 3 := by
  have hfb := (jet_tendsto l u hu A₀ A₁ A₂ ha₁ ha₂).isBigO_one ℝ
  have h₁ : (fun a => (f a - jet A₀ A₁ A₂ a) * g a) =O[l] fun a => u a ^ 3 := by
    simpa only [mul_one] using hf.mul hgb
  have h₂ : (fun a => jet A₀ A₁ A₂ a * (g a - jet B₀ B₁ B₂ a)) =O[l] fun a => u a ^ 3 := by
    simpa only [one_mul] using hfb.mul hg
  have h₃ := jet_mul_error l u hu A₀ B₀ A₁ A₂ B₁ B₂ ha₁ ha₂ hb₁ hb₂
  have he (a : α) : f a * g a -
      jet (A₀ * B₀) (fun a => A₀ * B₁ a + A₁ a * B₀)
        (fun a => A₀ * B₂ a + A₁ a * B₁ a + A₂ a * B₀) a =
      ((f a - jet A₀ A₁ A₂ a) * g a + jet A₀ A₁ A₂ a * (g a - jet B₀ B₁ B₂ a)) +
        (jet A₀ A₁ A₂ a * jet B₀ B₁ B₂ a -
          jet (A₀ * B₀) (fun a => A₀ * B₁ a + A₁ a * B₀)
            (fun a => A₀ * B₂ a + A₁ a * B₁ a + A₂ a * B₀) a) := by noncomm_ring
  simp_rw [he]
  exact (h₁.add h₂).add h₃

theorem zero_error (l : Filter α) (u : α → ℝ) : (fun _ : α => (0 : M)) =O[l] u := by
  refine isBigO_iff.mpr ⟨0, Eventually.of_forall ?_⟩
  intro a
  simp

theorem exp_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (X : α → M) (hX : X =O[l] u) :
    (fun a => NormedSpace.exp (X a) - jet 1 X (fun a => (1 / 2 : ℂ) • X a ^ 2) a)
      =O[l] fun a => u a ^ 3 := by
  have hh := (UpperExpansion.exp_quadratic_error (ι := ι)).comp_tendsto (hX.trans_tendsto hu)
  have hp := hX.norm_left.pow 3
  simpa only [jet, Function.comp_def] using hh.trans hp

/-- The exponential residual has its genuine cubic remainder for arbitrary small X and N. -/
theorem residual_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (A₀ C : M) (L N X : α → M) (hX : X =O[l] u) (hN : N =O[l] u) :
    (fun a => A₀ + L a + NormedSpace.exp (X a) * (C + N a) * NormedSpace.exp (-X a) -
      (A₀ + C + (L a + N a + (X a * C - C * X a)) +
        ((X a * N a - N a * X a) + (1 / 2 : ℂ) •
          (X a * (X a * C - C * X a) - (X a * C - C * X a) * X a))))
      =O[l] fun a => u a ^ 3 := by
  let : NormedAlgebra ℚ M := .restrictScalars ℚ ℂ _
  have hxlim := hX.trans_tendsto hu
  have hnlim := hN.trans_tendsto hu
  have hs : (fun a => (1 / 2 : ℂ) • X a ^ 2) =O[l] (fun a => u a ^ 2) :=
    (hX.pow 2).const_smul_left (1 / 2 : ℂ)
  have hz : (fun _ : α => (0 : M)) =O[l] fun a => u a ^ 2 := zero_error l _
  have hg : (fun a => C + N a - jet C N (fun _ => 0) a) =O[l] fun a => u a ^ 3 := by
    simpa only [jet, add_zero, sub_self] using (zero_error (ι := ι) l (fun a => u a ^ 3))
  have hgb : (fun a => C + N a) =O[l] (fun _ : α => (1 : ℝ)) :=
    (tendsto_const_nhds.add hnlim).isBigO_one ℝ
  have hfirst := mul_error l u hu (fun a => NormedSpace.exp (X a)) (fun a => C + N a)
    1 C X (fun a => (1 / 2 : ℂ) • X a ^ 2) N (fun _ => 0)
    hX hs hN hz (exp_error l u hu X hX) hg hgb
  simp only [Matrix.one_mul, Matrix.mul_zero, zero_add] at hfirst
  have hcb : (fun _ : α => C) =O[l] (fun _ : α => (1 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : α => C) l (𝓝 C)).isBigO_one ℝ
  have hcX : (fun a => X a * C) =O[l] u := by simpa only [mul_one] using hX.mul hcb
  have hcX2 : (fun a => ((1 / 2 : ℂ) • X a ^ 2) * C) =O[l] fun a => u a ^ 2 := by
    simpa only [mul_one] using hs.mul hcb
  have hXN : (fun a => X a * N a) =O[l] (fun a => u a ^ 2) := by
    simpa only [← pow_two] using hX.mul hN
  have hminus := exp_error l u hu (fun a => -X a) hX.neg_left
  simp only [neg_sq] at hminus
  have hmb : (fun a => NormedSpace.exp (-X a)) =O[l] (fun _ : α => (1 : ℝ)) :=
    hxlim.neg.exp.isBigO_one ℝ
  have hfull := mul_error l u hu
    (fun a => NormedSpace.exp (X a) * (C + N a)) (fun a => NormedSpace.exp (-X a))
    C 1 (fun a => N a + X a * C)
    (fun a => X a * N a + ((1 / 2 : ℂ) • X a ^ 2) * C)
    (fun a => -X a) (fun a => (1 / 2 : ℂ) • X a ^ 2)
    (hN.add hcX) (hXN.add hcX2) hX.neg_left hs hfirst hminus hmb
  have he₁ (a : α) : C * -X a + (N a + X a * C) =
      N a + (X a * C - C * X a) := by noncomm_ring
  have he₂ (a : α) : C * ((1 / 2 : ℂ) • X a ^ 2) +
      (N a + X a * C) * -X a + (X a * N a + ((1 / 2 : ℂ) • X a ^ 2) * C) =
      (X a * N a - N a * X a) + (1 / 2 : ℂ) •
        (X a * (X a * C - C * X a) - (X a * C - C * X a) * X a) := by
    simp only [Matrix.add_mul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      smul_sub, pow_two, Matrix.mul_assoc]
    module
  simp only [Matrix.mul_one, he₁, he₂] at hfull
  have he (a : α) : A₀ + L a +
      NormedSpace.exp (X a) * (C + N a) * NormedSpace.exp (-X a) -
      (A₀ + C + (L a + N a + (X a * C - C * X a)) +
        ((X a * N a - N a * X a) + (1 / 2 : ℂ) •
          (X a * (X a * C - C * X a) - (X a * C - C * X a) * X a))) =
      NormedSpace.exp (X a) * (C + N a) * NormedSpace.exp (-X a) -
        jet C (fun a => N a + (X a * C - C * X a))
          (fun a => (X a * N a - N a * X a) + (1 / 2 : ℂ) •
            (X a * (X a * C - C * X a) - (X a * C - C * X a) * X a)) a := by
    unfold jet
    module
  simp_rw [he]
  exact hfull

omit [Fintype ι] [DecidableEq ι] in
theorem jet_star (A₀ : M) (A₁ A₂ : α → M) (a : α) :
    (jet A₀ A₁ A₂ a)ᴴ = jet A₀ᴴ (fun a => (A₁ a)ᴴ) (fun a => (A₂ a)ᴴ) a := by
  simp only [jet, conjTranspose_add]

theorem error_star (l : Filter α) (u : α → ℝ) (f : α → M)
    (D : M) (M₁ J₂ : α → M)
    (hf : (fun a => f a - jet D M₁ J₂ a) =O[l] u) :
    (fun a => (f a)ᴴ - jet Dᴴ (fun a => (M₁ a)ᴴ) (fun a => (J₂ a)ᴴ) a) =O[l] u := by
  obtain ⟨C, hc⟩ := isBigO_iff.mp hf
  refine isBigO_iff.mpr ⟨C, hc.mono ?_⟩
  intro a ha
  rw [← jet_star, ← conjTranspose_sub, l2_opNorm_conjTranspose]
  exact ha

theorem bounded_of_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (f : α → M) (D : M) (M₁ J₂ : α → M)
    (hm : M₁ =O[l] u) (hj : J₂ =O[l] fun a => u a ^ 2)
    (hf : (fun a => f a - jet D M₁ J₂ a) =O[l] fun a => u a ^ 3) :
    f =O[l] (fun _ : α => (1 : ℝ)) := by
  have he := hf.trans_tendsto_nhds ℝ
    (show Tendsto (fun a => u a ^ 3) l (𝓝 0) by
      simpa only [zero_pow (by decide : 3 ≠ 0)] using hu.pow 3)
  have hp := (jet_tendsto l u hu D M₁ J₂ hm hj).isBigO_one ℝ
  simpa only [sub_add_cancel] using he.add hp

theorem bigO_star (l : Filter α) (u : α → ℝ) (f : α → M) (hf : f =O[l] u) :
    (fun a => (f a)ᴴ) =O[l] u := by
  obtain ⟨C, hc⟩ := isBigO_iff.mp hf
  refine isBigO_iff.mpr ⟨C, hc.mono ?_⟩
  intro a ha
  simpa only [l2_opNorm_conjTranspose] using ha

/-- The residual's Gram expansion, still before any quadratic rate assumption. -/
theorem gram_error (l : Filter α) (u : α → ℝ) (hu : Tendsto u l (𝓝 0))
    (f : α → M) (D : M) (M₁ J₂ : α → M)
    (hm : M₁ =O[l] u) (hj : J₂ =O[l] fun a => u a ^ 2)
    (hf : (fun a => f a - jet D M₁ J₂ a) =O[l] fun a => u a ^ 3) :
    (fun a => (f a)ᴴ * f a - jet (Dᴴ * D)
      (fun a => Dᴴ * M₁ a + (M₁ a)ᴴ * D)
      (fun a => (M₁ a)ᴴ * M₁ a + (Dᴴ * J₂ a + (J₂ a)ᴴ * D)) a)
      =O[l] fun a => u a ^ 3 := by
  have hmstar : (fun a => (M₁ a)ᴴ) =O[l] u := bigO_star l u M₁ hm
  have hjstar : (fun a => (J₂ a)ᴴ) =O[l] fun a => u a ^ 2 := bigO_star l _ J₂ hj
  have h := mul_error l u hu (fun a => (f a)ᴴ) f Dᴴ D
    (fun a => (M₁ a)ᴴ) (fun a => (J₂ a)ᴴ) M₁ J₂ hmstar hjstar hm hj
    (error_star l (fun a => u a ^ 3) f D M₁ J₂ hf) hf (bounded_of_error l u hu f D M₁ J₂ hm hj hf)
  have he (a : α) : Dᴴ * J₂ a + (M₁ a)ᴴ * M₁ a + (J₂ a)ᴴ * D =
      (M₁ a)ᴴ * M₁ a + (Dᴴ * J₂ a + (J₂ a)ᴴ * D) := by abel
  simpa only [he] using h
end Proof.LowerTaylor
