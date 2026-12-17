# Reasoning changes from the initial paper

C1. Section 1: add the direct zero/identity example and repetition schematic; name the selected Lean scope.
C2. Section 1 Context: credit Marcoux–Zhang, the adapted geometry/coordinates and the original certificate method.
C3. Theorem 3.1: require m ≥ 1 for the positive minimum; explain the separate empty classification.
C4. Section 3: specify arithmetic similarity versus physical norms, the real trace functional, positivity of Phi,
and why Phi annihilates every lifted skew variation, rather than only scalar inputs.
C5. Section 4: name the actual Schur remainder and require positivity of its complementary inverse.
C6. Lemma 4.1: expand ordered quadratic coefficients before symmetrizing inside the trace; prove the full Gram lift
and completed square without commuting Hermitian coefficients. This incorporates lower-gram-details.md.
C7. Lemma 6.1: use the explicit test matrix and actual remainder to derive the necessary order bound before a rate.
C8. Lemma 6.2: prove the two-sided norm bound from positive weighted trace; reconstruct full Hermitian coefficient
matrices in the displayed similarity coordinates with its inverse; physical norms differ by fixed constants.
C9. Section 6 jets: state exact second, third and fourth jets, the matrix partial-trace identity and zero scalar cubic.
C10. Lemma 6.3: derive transverse control, expand every mixed quadratic error, prove the actual energy inequality,
then absorb it to derive the quadratic rate. This incorporates lower-energy-details.md.
C11. Lemma 6.4: obtain the cubic transverse correction, preserve Hermitian slice membership, force the zero sum,
and extract eventually bounded normalized limits together. This incorporates lower-normalization-details.md.
C12. Lemma 6.5: prove the genuine right side is O(t^5), normalize by exact quadratic homogeneity and continuity,
and identify the full fourth-order coefficient. This incorporates lower-limit-details.md.
C13. Proposition 6.6: spell out compact countersequence, optimizer limit and rate-free slice, then the fourth-order
trace obstruction and spectral contradiction. It does not assume an O(t^2) rate.
C14. Main theorem assembly: choose a positive constant dominating the upper-bound constant before comparison.
C15. Section 7: replace reliance on outside numbers with the project-generated artifact, exact positivity and
trace checks, relation transfer, matrix-unit conjugator, and the noncircular deduction of the reference minimum.
C16. Scope remark and supplement dependency: distinguish kernel-checked existence from the paper-only supplement.

C17. Section 3: spell out gauge commutators, real tensor independence, the block stabilizer and slice dimensions.
C18. Section 4 residual: identify the three independent outer blocks giving the orbit representatives.
C19. Section 5: display the actual compressed cubic and quartic coefficients before choosing corrections.
C20. Proposition 6.6: expand all cyclic classes of the fourth power before deriving the commutator identity.
C21. Section 7: clear the common factor 169, derive row-dominance positivity, prove moment positivity,
and define the nine-word evaluation map with its product, adjoint and unit relations.
C22. Section 8: display the five base-P relation coefficients, segment coefficient bounds and principal-minor test.
C23. Section 8: prove root-multiset continuity, exclude compensating gcd changes and induct through quantifiers.
C24. Lemma 2.1 and Section 4: spell out cycle-forcing and the residual Gram expansion.

These are expository expansions of completed Lean proofs, not a new proof-search route.
After reader 3, the disclosure and model attribution were corrected; no mathematics changed.
The PDF was rebuilt. Frozen review copies preserve the wording read at the time; no author fields were added.
Reader results and exact revisions are in ../reviews/README.md. Numbers above refer to this revision.
