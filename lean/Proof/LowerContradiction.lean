/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerFourthLimit
/-! The fourth-order contradiction for every actual compact competitor. -/
@[expose] public section
namespace Proof.LowerCompetitors.Competitor
open Filter
open scoped Topology
variable {C₀ : ℝ}
/-- No positive countersequence can satisfy the actual order-five residual bound. -/
theorem impossible (s : Competitor C₀) : False := by
  obtain ⟨φ,Y₀,T₀,hφ,hy,hl,ht,hT,hsum⟩ := s.compact_limits
  have hn := LowerFourthLimit.limiting_inequality s φ hφ.tendsto_atTop Y₀ hl T₀ ht
  have hp := LowerGramPositive.positive Y₀ T₀ hy hT hsum
  exact (not_lt_of_ge hn) hp
end Proof.LowerCompetitors.Competitor
