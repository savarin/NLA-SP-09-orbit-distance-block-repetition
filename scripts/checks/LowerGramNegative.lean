/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
import Proof.LowerGramPositive
/-! Changed off-diagonal Gram data are rejected by the checked scalar expansion. -/
namespace Proof.LowerGramNegative
open LowerGramLift LowerGramTable
private theorem changed_flat_cross_rejected :
    (coefficient 0 3 + coefficient 3 0) / 2 ≠ (2 / 28 : ℂ) := by
  rw [symmetrized]
  norm_num [G]
private theorem changed_spectral_cross_rejected :
    (coefficient 1 2 + coefficient 2 1) / 2 ≠ (11660 / 56 : ℂ) := by
  rw [symmetrized]
  norm_num [G]
#print axioms changed_flat_cross_rejected
#print axioms changed_spectral_cross_rejected
end Proof.LowerGramNegative
