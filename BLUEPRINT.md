# Blueprint

The plan for the Lean proof, updated once it was complete. Each numbered result of the paper maps to one Lean file;
supporting facts have files of their own.

## Target

`lean/Challenge.lean`, unchanged since the statement was written: there are diagonal matrices of order 18 whose
operator-norm unitary-orbit distance strictly decreases after doubling
(`NLA.SP09.doubling_decreases_orbit_distance`), so the catalog's question has a negative answer
(`NLA.SP09.block_repetition_question_false`). Source: OpenProblemsInNLA, SP-09.

## Proof route

A rigid three-point minimum (Theorem 3.1) is split at three orders: t² moves tangentially, t³ forces three Hermitian
matrices to sum to zero, and t⁴ charges their squared commutator. A commuting solution exists after doubling
(Proposition 5.1) but not before (Proposition 6.6), so for small t > 0 the doubled distance is smaller (Theorem 1.2).

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 2.1, Matching | `lean/Proof/Matching.lean` | `matching_single`, `matching_double` | proved |
| Theorem 3.1, Rigidity: value (m > 0) and optimizers (m ≥ 0) | `lean/Proof/Rigidity.lean` | `rigidity_value`, `rigidity_optimizers` | proved, with the certificate |
| Lemma 4.1, Traced Gram lift | `lean/Proof/LowerCompletedSquare.lean`; ordered lift in `lean/Proof/LowerGramLift.lean` | `trace_identity`; `expansion` | proved |
| Proposition 5.1, Upper bound | `lean/Proof/UpperBound.lean` | `doubled_upper_bound` | proved |
| Lemma 6.1, Tested Schur inequality | `lean/Proof/LowerSchurFamily.lean` | `necessary` | proved |
| Lemma 6.2, One-sided control | `lean/Proof/LowerTransverse.lean`, `lean/Proof/LowerWeighted.lean` | `slice_norm_bound`, `one_sided` | proved |
| Lemma 6.3, Rate from the actual energy | `lean/Proof/LowerActualEnergy.lean` | `energy_inequality` | proved |
| Lemma 6.4, Correction and forced sum | `lean/Proof/LowerCompactInputs.lean`, `lean/Proof/LowerCorrection.lean` | `compact_limits`, `correction_necessary` | proved |
| Lemma 6.5, Fourth-order limit | `lean/Proof/LowerFourthLimit.lean` | `limiting_inequality` | proved |
| Proposition 6.6, Lower bound | `lean/Proof/LowerBound.lean` | `single_lower_bound` | proved |
| Trace obstruction (proof of 6.6) | `lean/Proof/TraceObstruction.lean`, `lean/Proof/LowerObstruction.lean` | `trace_obstruction_identity`, `matching_obstruction_pos` | proved |
| Theorem 1.2 | `lean/Proof/Main.lean`, `lean/Solution.lean` | `main_theorem`; `doubling_decreases_orbit_distance`, `block_repetition_question_false` | proved, in existence form |

## Pitfalls

- The lower bound needs the actual energy inequality first; assuming the quadratic rate would be circular.
- Use the actual Schur remainder and test matrix, not a model: the order bound comes before the rate (paper change C7).
- Slice the adjoint competitor to match the paper's residual; explicit permutations check the finite index order.

## Code mapping

**Rigidity.** `RigidityCertificate.lean`, `RigidityWords.lean`, `RigidityTrace*.lean`: finite arithmetic and word
checks. `RigidityPositivity*.lean`, `RigidityGram*.lean`, `RigidityKernel.lean`: positivity and relation kernels.
`RigidityProjections.lean`, `RigidityPolynomial.lean`, `RigidityMomentIdentity.lean`: matrix interpretation.
`RigidityLowerCertificate.lean`, `RigidityOptimizerRelations.lean`: value and forced optimizer relations.
`RigidityReference.lean`, `RigidityModel.lean`, `RigidityRepresentation.lean`, `RigidityMatrixUnits.lean`:
classification.

**Upper bound.** `UpperExpansion.lean`, `UpperJets.lean`, `UpperResidual.lean`, `UpperNorm.lean`: operator-norm jet
estimates. `UpperGeometry.lean`, `UpperInputs.lean`, `UpperWitnessDefs.lean`: reference face and matching
coefficients. `UpperWitness.lean`, `UpperAssembly.lean`: aggregate identities and the global unitary.

**Lower bound.** `LowerLimit.lean`, `LowerCompactness.lean`, `LowerSequence.lean`, `LowerBridge.lean`:
countersequence and exact residual. `LowerSlice.lean`, `LowerTangent.lean`, `LowerSliceIFT.lean`, `LowerGauge.lean`:
explicit local slice, without a rate. `LowerTaylor.lean`, `LowerSchur*.lean`, `LowerCompression.lean`: necessary
Schur expansions. `LowerStationarity.lean`, `LowerPartialTrace.lean`, `LowerPhi.lean`: weighted stationarity and
positive partial trace. `LowerSecondVariation.lean`, `LowerAmplified.lean`: the exact flat coefficient (1/52)tr(T²).
`LowerRate.lean`, `LowerEnergy.lean`: scalar absorption and trace coercivity. `LowerFamilies.lean`,
`LowerFamilyJets.lean`: exact jets and compact spectra. `LowerPreRate.lean`, `LowerCompetitors.lean`: compact
competitors and transverse control. `LowerQuadraticError.lean`, `LowerEnergyScale.lean`: the energy inequality.
`LowerNormalization.lean`, `LowerLeadingInputs.lean`, `LowerForcedSum.lean`: normalization and forced sum.
`LowerHomogeneous.lean`, `LowerGramPositive.lean`, `LowerGramTable.lean`: quadratic form and positivity.
`LowerNormalizedInputs.lean`, `LowerFourth*.lean`, `LowerContradiction.lean`: limits and contradiction.

## Proof data

Generated here and checked by Lean, never trusted: `RigidityData{0,1,2}.lean`, `RigidityGramData{0,1,2}.lean`,
`RigidityTraceData{0,1,2}.lean` and `RigidityKernelData.lean`, from `support/own_certificate.json` (SHA-256
`14b9d411…`); `UpperWitnessData.lean`, 108 matrices checked by `UpperSkew`, `UpperCoeff` and `UpperGram{2,3,4}.lean`;
`LowerGramData{0..9}.lean`, the full ordered-word Gram; seven hints in `LowerSecondVariation.lean` and
`LowerStationarity.lean` from `support/export_lower_hints.py`, and nine in `LowerTransverseData.lean` from
`support/export_transverse_hints.py`.

## Build

All 118 proof modules form one import chain after the Mathlib barrier, so the build stays under 7 GiB. Earlier runs and
their records: `support/validation.json` and `support/public-validation.json`; the README's
Verification table lists each run.
