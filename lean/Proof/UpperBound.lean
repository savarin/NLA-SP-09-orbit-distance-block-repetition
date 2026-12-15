/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Matching
public import Proof.UpperExpansion
public import Proof.UpperGeometry
public import Proof.UpperNorm
public import Proof.UpperInputs
public import Proof.UpperJets
public import Proof.UpperWitness
public import Proof.UpperResidual
public import Proof.UpperAssembly
public import Proof.TraceObstruction
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.Rigidity

/-!
# Upper bound (paper, Proposition 5.1)

After doubling, the lists split into twelve zero-sum triples (`matching_double`). For each
triple the paper builds one unitary of order 3: its order-2 term is tangent to a level set, its
order-3 term cancels because the triple sums to zero, and its order-4 term cancels by the scalar
case of the trace obstruction. The direct sum of the twelve gives
`δ(A(t)^{(2)}, B(t)^{(2)})² ≤ γ + C₀ t⁵` for small `t > 0`.

The upper support modules check the exponential jet and its operator-norm remainder.
Project-computed matrices supply explicit generators and Gram factors for the twelve triples;
their skew, Taylor and Gram equations are checked in separate bounded compilation modules.
`UpperAssembly` gives the two regrouping isometries and the global unitary path.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Topology

/-- The matrix `K = (39/98) [[1058, 50, 43], [50, -580, 295], [43, 295, 1058]]` of Section 2. -/
def kMat : Matrix (Fin 3) (Fin 3) ℚ :=
  (39 / 98 : ℚ) • !![1058, 50, 43; 50, -580, 295; 43, 295, 1058]

/-- `K_jj` is `kDiag j`, and `K_ij b_i b_j = κ` for `i ≠ j`. -/
theorem kMat_spec (i j : Fin 3) :
    (i = j → kMat i j = kDiag j) ∧ (i ≠ j → kMat i j * bCoeff i * bCoeff j = kappa) := by
  fin_cases i <;> fin_cases j <;> norm_num [kMat, kDiag, bCoeff, kappa]

/-- **The order-four cancellation of the upper bound** (paper, proof of Proposition 5.1): for a
zero-sum triple `x₁ + x₂ + x₃ = 0`, `Σ K_ij b_i b_j x_i² x_j² + Σ e_j x_j⁴ = 0`. -/
theorem order_four_cancel (x : Fin 3 → ℚ) (hx : x 0 + x 1 + x 2 = 0) :
    ∑ i, ∑ j, kMat i j * bCoeff i * bCoeff j * x i ^ 2 * x j ^ 2 + ∑ j, eCoeff j * x j ^ 4 = 0 := by
  have h2 : x 2 = -(x 0 + x 1) := by linear_combination hx
  simp only [Fin.sum_univ_three, eCoeff]
  rw [h2]
  norm_num [kMat, kDiag, bCoeff, kappa]
  ring

/-- **Upper bound.** For some `C₀`, every small `t > 0` gives
`δ(A(t)^{(2)}, B(t)^{(2)})² ≤ 27/13 + C₀ t⁵`. -/
theorem doubled_upper_bound : ∃ C₀ : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    orbitDist (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t)) ^ 2 ≤ 27 / 13 + C₀ * t ^ 5 := by
  exact UpperAssembly.doubled_bound

end Proof
