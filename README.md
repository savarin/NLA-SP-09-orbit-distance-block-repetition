# NLA-SP-09: Unitary-orbit distance under finite block repetition

For complex matrices A and B of order n, let δₙ(A, B) be the least operator-norm distance ‖A − UBU*‖ over unitary U.
There are diagonal complex matrices A and B of order 18 with δ₃₆(A ⊕ A, B ⊕ B) < δ₁₈(A, B): once both are repeated,
a larger unitary can mix the copies and bring the orbits closer. This answers problem SP-09 of OpenProblemsInNLA, a
question of Marcoux and Zhang, in the negative: block repetition need not preserve the orbit distance of normal
matrices. Repetition never increases it, and for A = 0 and B = I it stays 1 at every order, since every unitary
conjugate of I is I.

## Status

| Part | State |
|---|---|
| Paper | final, 17 pages (`paper/preprint.tex`, SHA-256 `c5de99cb…`). No human review. AI checks only; the last read `fb3aad12…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | two theorems; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |
| Proof data | an exact certificate generated here, `support/own_certificate.json`, checked by exact arithmetic and in Lean: [support/](support/README.md) |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Matching | `lean/Proof/Matching.lean` | proved |
| Theorem 3.1, Rigidity | `lean/Proof/Rigidity.lean` | proved, with the certificate |
| Lemma 4.1, Traced Gram lift | `lean/Proof/LowerCompletedSquare.lean` | proved |
| Proposition 5.1, Upper bound | `lean/Proof/UpperBound.lean` | proved |
| Lemma 6.1, Tested Schur inequality | `lean/Proof/LowerSchurFamily.lean` | proved |
| Lemma 6.2, One-sided control | `lean/Proof/LowerTransverse.lean` | proved |
| Lemma 6.3, Rate from the actual energy | `lean/Proof/LowerActualEnergy.lean` | proved |
| Lemma 6.4, Correction and forced sum | `lean/Proof/LowerCompactInputs.lean` | proved |
| Lemma 6.5, Fourth-order limit | `lean/Proof/LowerFourthLimit.lean` | proved |
| Proposition 6.6, Lower bound | `lean/Proof/LowerBound.lean` | proved |
| Theorem 1.4, Prescribed repetition count | none | paper only |
| Theorem 1.2, in existence form | `lean/Solution.lean`, proved in `lean/Proof/Main.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md). The paper proves more than the
Lean states: an explicit family A(t), B(t) that works for every small t > 0
(Theorem 1.2), and a supplement (Theorem 1.4) on which repetition counts lower the distance. The Lean checks that
one such pair of order 18 exists, and that the catalog's question therefore has a negative answer.

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `NLA.SP09`; one line for each theorem Comparator checks.

- `doubling_decreases_orbit_distance`: there are `a b : Fin 18 → ℂ` with
  `orbitDist (blockRepeat 2 (diagonal a)) (blockRepeat 2 (diagonal b)) < orbitDist (diagonal a) (diagonal b)`.
- `block_repetition_question_false`: it is not true that for every `n ≥ 3`, every `k ≥ 2` and all normal `A`, `B`
  of order `n`, `orbitDist (blockRepeat k A) (blockRepeat k B) = orbitDist A B`.

`orbitDist` is an infimum over unitaries, equal to the catalog's minimum by compactness. `blockRepeat k A` is
`I_k ⊗ A` with rows indexed by (copy, index) pairs, a relabelling that changes no distance.

## How to check it

`lean/Challenge.lean` is the only file to trust: 22 lines of Lean code (67 with comments) that define the orbit
distance and block repetition, and state the two theorems. Everything else is checked by machine:

    lake exe cache get && lake build         # about 48 min for the project after the cache
    uv run scripts/check_boundary.py         # the two targets, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject one copy in place of two
    python3 support/rigidity_check.py support/own_certificate.json             # the certificate, exactly

The 118 proof files build one after another, which keeps memory under 7 GiB. Further controls, which reject
altered data or a weakened step: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| f2a5770 | v4.37.0-rc1 | 7,749 jobs, 2,876 s; peak 6.8 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 1,699 s; peak 7.7 GiB | baseline accepted; one copy in place of two rejected, 1,744 s | 2026-12-16 |
| 157fdf9 | v4.37.0-rc1 | 7,749 jobs, 3,063 s; peak 6.7 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 2,201 s; peak 7.6 GiB | baseline accepted; one copy in place of two rejected, 2,329 s | 2026-12-24 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since 157fdf9, so its runs
cover every later commit. The same Lean files passed earlier checks on 2026-12-15: a clean rebuild and Comparator
with both kernels ([public-validation.json](support/public-validation.json)), and a replay of the whole
exported proof in both kernels with 17 altered certificates rejected ([validation.json](support/validation.json)).

## Novelty and audience

Before this proof the catalog listed SP-09 as partially resolved; it now lists it as Lean verified (pull request
#454). Equality was known in special cases, from Marcoux and Zhang, Marcoux, Sarkowicz and Zhang, and Holden.
The proof builds on Holden's report and an earlier three-point manuscript, both in the catalog and cited in the
paper; it makes no priority claim and uses none of the earlier certificate's data.
GPT 6.3 Astra constructs the proof. Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean. The author directs the
research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of
its ideas has not been established. It has been checked by AI agents; see [reviews/](reviews/README.md).
The paper is for readers who know the spectral theorem, Schur complements and the inverse function theorem.

## License

Apache-2.0; see [LICENSE](LICENSE).
