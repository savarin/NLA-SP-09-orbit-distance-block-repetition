/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Matching
public import Proof.Rigidity
public import Proof.TraceObstruction
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.LowerContradiction

/-!
# Lower bound (paper, Proposition 6.1)

Suppose `δ(A(t), B(t))² ≤ γ + C t⁵` along a sequence `t → 0⁺`. A limit of the unitaries is
optimal at `t = 0`, so `rigidity_optimizers` puts it in the explicit orbit, and local
coordinates near that orbit apply. The paper derives the flat coordinate as `O(t²)`.
The three Hermitian
representatives `Y_j` are forced to sum to zero in the limit, and the order-4 trace inequality
leaves `κ tr([Y₁, Y₂]ᴴ [Y₁, Y₂]) ≤ 0`. So the `Y_j` commute, which `matching_single` forbids.

The energy inequality is derived from the actual residual bound before obtaining the quadratic rate.
The cubic transverse correction, full Gram identity and normalized fourth-order limit
close the contradiction.

The Lean statement holds every real `C`; the paper states it for a fixed `C₀ > 0`, and smaller
`C` follow because `t⁵ > 0`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Topology

/-- **Lower bound.** For every `C`, every small `t > 0` gives
`27/13 + C t⁵ < δ(A(t), B(t))²`. -/
theorem single_lower_bound (C : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    27 / 13 + C * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2 := by
  classical
  by_contra hfail
  obtain ⟨s⟩ := LowerCompetitors.exists_of_failure C hfail
  exact s.impossible

end Proof
