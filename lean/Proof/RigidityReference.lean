/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
import Proof.RigidityOptimizerRelations

/-! Reference reflection geometry, separated from the optimizer classification. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### The value from above: `R` attains `27/13`

Write `q₂ = √2`, `q₃ = √3`, `q₅ = √5` in `ℂ` and `s = i q₃`. Then `R` and the residual
`D = A₀ - Rᴴ (-A₀) R = A₀ + R A₀ R` have entries in `ℚ(q₂, q₅, s)`, and with
`z = (1, (1 - s)/√10, (-6 + s)/√5)` one has `Dᴴ D + (5/26) z zᴴ = (27/13) I`. -/

theorem sqrt_five_eighths : Real.sqrt (5 / 8) = Real.sqrt 2 * Real.sqrt 5 / 4 := by
  rw [show (5 / 8 : ℝ) = (Real.sqrt 2 * Real.sqrt 5 / 4) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem sqrt_one_eighth : Real.sqrt (1 / 8) = Real.sqrt 2 / 4 := by
  rw [show (1 / 8 : ℝ) = (Real.sqrt 2 / 4) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

theorem ofReal_sqrt_sq (x : ℝ) (hx : 0 ≤ x) : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = (x : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]

/-- `R`, entry by entry. -/
theorem refR_eq : refR =
    !![-1 / 4, -((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) / 4,
        -((Real.sqrt 5 : ℝ) : ℂ) / 4;
      -((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) / 4, 1 / 2, -((Real.sqrt 2 : ℝ) : ℂ) / 4;
      -((Real.sqrt 5 : ℝ) : ℂ) / 4, -((Real.sqrt 2 : ℝ) : ℂ) / 4, 3 / 4] := by
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h5
  ext i j
  rw [refR, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply]
  simp only [refV, sqrt_five_eighths, sqrt_one_eighth]
  fin_cases i <;> fin_cases j <;>
    simp <;>
    ring_nf <;> simp only [h2, h5] <;> ring_nf

/-- `R` is unitary. -/
theorem refR_unitary : refRᴴ * refR = 1 := by
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h5
  rw [refR_eq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.conj_ofReal] <;>
    ring_nf <;> simp only [h2, h5] <;> ring_nf

/-- The residual `D = A₀ - Rᴴ (-A₀) R`, entry by entry. -/
theorem refD_eq : refA - refRᴴ * (-refA) * refR =
    !![16 / 13 + 15 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 52,
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) *
          (1 - 2 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))) / 52,
        ((Real.sqrt 5 : ℝ) : ℂ) * (6 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 52;
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) *
          (1 - 2 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))) / 52,
        1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2,
        ((Real.sqrt 2 : ℝ) : ℂ) * (15 - 4 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))) / 52;
      ((Real.sqrt 5 : ℝ) : ℂ) * (6 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 52,
        ((Real.sqrt 2 : ℝ) : ℂ) * (15 - 4 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))) / 52,
        3 / 13 + 15 * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 52] := by
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h5
  rw [refR_eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
    Matrix.neg_apply, refA, diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [centre, iSqrt3, Complex.conj_ofReal] <;>
    ring_nf <;> simp only [h2, h5] <;> ring_nf

/-- The row `zᴴ` padded to a `3 × 3` matrix. -/
noncomputable def refN : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, (1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) *
      ((Real.sqrt 5 : ℝ) : ℂ) / 10,
      (-6 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) * ((Real.sqrt 5 : ℝ) : ℂ) / 5;
    0, 0, 0;
    0, 0, 0]

/-- **The Gram identity at the reference pair**: `Dᴴ D + (5/26) z zᴴ = (27/13) I`. -/
theorem refD_gram :
    (refA - refRᴴ * (-refA) * refR)ᴴ * (refA - refRᴴ * (-refA) * refR) +
      ((5 / 26 : ℝ) : ℂ) • (refNᴴ * refN) = ((27 / 13 : ℝ) : ℂ) • 1 := by
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h3 := ofReal_sqrt_sq 3 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h3 h5
  rw [refD_eq]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [refN, Complex.conj_ofReal] <;>
    ring_nf <;> simp only [h2, h3, h5, Complex.I_sq] <;> ring_nf

end Proof
