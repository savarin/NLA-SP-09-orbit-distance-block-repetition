/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

import Proof.Rigidity
import Proof.RigidityKernel
import Proof.UpperBound
import Proof.LowerContradiction
import Proof.LowerBound

/-! Axiom audit for the completed rigidity value, relation forcing and its certificate. -/

#print axioms Proof.rigidity_value_ge
#print axioms Proof.rigidity_value
#print axioms Proof.RigidityCertificate.Kernel.relations_span
#print axioms Proof.RigidityCertificate.TraceIdentity.trace_identity
#print axioms Proof.RigidityCertificate.Lower.reference_norm_sq_ge

#print axioms Proof.RigidityCertificate.OptimizerRelations.columns_vanish
#print axioms Proof.RigidityCertificate.OptimizerRelations.all_model_relations_vanish
#print axioms Proof.RigidityCertificate.Model.reference_relations_vanish

#print axioms Proof.RigidityCertificate.Representation.reference_words_linearIndependent
#print axioms Proof.RigidityCertificate.Representation.reconstruct_coordinates
#print axioms Proof.RigidityCertificate.Representation.represented_word
#print axioms Proof.RigidityCertificate.Representation.represented_mul
#print axioms Proof.RigidityCertificate.Representation.represented_star

#print axioms Proof.RigidityCertificate.MatrixUnits.intertwiner_unitary
#print axioms Proof.RigidityCertificate.MatrixUnits.classification_positive
#print axioms Proof.rigidity_optimizers

#print axioms Proof.UpperExpansion.exp_path_error
#print axioms Proof.UpperGeometry.input_linear_zero
#print axioms Proof.UpperNorm.eventual_upper_of_gram_error
#print axioms Proof.UpperJets.upper_of_weighted_gram_coefficients
#print axioms Proof.UpperWitness.gram_coefficients
#print axioms Proof.UpperResidual.residual_error
#print axioms Proof.UpperAssembly.doubled_bound
#print axioms Proof.doubled_upper_bound

#print axioms Proof.LowerLimit.unitary_limit
#print axioms Proof.LowerLimit.near_optimizer_limit

#print axioms Proof.LowerCompactness.countersequence
#print axioms Proof.LowerCompactness.limit_factorization
#print axioms Proof.LowerSlice.localLog_skew
#print axioms Proof.LowerTangent.decomposition
#print axioms Proof.LowerGauge.slice_at_optimizer
#print axioms Proof.LowerSequence.countersequence_in_slice
#print axioms Proof.LowerRate.absorb_flat
#print axioms Proof.LowerAmplified.pure_flat_trace
#print axioms Proof.LowerFamilies.representatives_subseq
#print axioms Proof.LowerObstruction.matching_obstruction_pos
#print axioms Proof.LowerTaylor.residual_error
#print axioms Proof.LowerTaylor.gram_error
#print axioms Proof.LowerCompression.remainder_order
#print axioms Proof.LowerCompression.necessary_order
#print axioms Proof.LowerPartialTrace.compressed_linear_zero
#print axioms Proof.LowerEnergy.trace_coercive
#print axioms Proof.LowerEnergy.rate_of_trace_energy

#print axioms Proof.LowerBridge.countersequence_residual
#print axioms Proof.LowerBridge.residual_norm_le
#print axioms Proof.LowerBridge.polynomial_conjugate

#print axioms Proof.LowerWeighted.one_sided
#print axioms Proof.LowerWeighted.trace_lower
#print axioms Proof.LowerTransverse.slice_norm_bound
#print axioms Proof.LowerTransverse.flat_zero

#print axioms Proof.LowerPhi.Phi_nonneg
#print axioms Proof.LowerFamilyJets.Phi_family
#print axioms Proof.LowerFamilyJets.psi_family_order
#print axioms Proof.LowerSchurFamily.necessary
#print axioms Proof.LowerSchurFamily.error_order
#print axioms Proof.LowerSchurFamily.upper_order
#print axioms Proof.LowerPreRate.transverse_order

#print axioms Proof.LowerCompetitors.exists_of_failure
#print axioms Proof.LowerQuadraticError.quad_error_order
#print axioms Proof.LowerCompetitors.Competitor.energy_inequality
#print axioms Proof.LowerCompetitors.Competitor.T_order
#print axioms Proof.LowerCompetitors.Competitor.X_order

#print axioms Proof.LowerNormalization.divide_tendsto
#print axioms Proof.LowerLeadingInputs.leading_cancel
#print axioms Proof.LowerCompetitors.Competitor.forced_sum
#print axioms Proof.LowerCompetitors.Competitor.transverseError_order
#print axioms Proof.LowerCompetitors.Competitor.compact_limits

#print axioms Proof.LowerGramTable.symmetrized
#print axioms Proof.LowerGramLift.expansion
#print axioms Proof.LowerCompletedSquare.trace_identity
#print axioms Proof.LowerGramPositive.positive

#print axioms Proof.LowerNormalizedInputs.normalized_X
#print axioms Proof.LowerCompetitors.Competitor.rhs_fifth
#print axioms Proof.LowerFourthLimit.limiting_inequality
#print axioms Proof.LowerCompetitors.Competitor.impossible
#print axioms Proof.single_lower_bound
