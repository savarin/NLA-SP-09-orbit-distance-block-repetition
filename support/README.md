# Support

What the result needs beyond the paper, the Lean and the run records: certificate data and its checker, the
provenance of a vendored library, records of earlier checks. Each file is named here with what it is. A file that
must differ from the template is listed under "Differences from the template", with the reason.

All code and generated data here use the repository LICENSE. The original trace-certificate method is credited in the
paper; our own generator uses no original numbers or reconstruction code.

## The rigidity certificate (Theorem 3.1)

- `own_certificate.json`: the exact certificate, generated here from the three-dimensional model. SHA-256
  `14b9d4119d0ae1918aeda915e8aa54bae540e44b3fb05a520ed21fd7ae29c8c9`; 244,507 bytes; exact kernel dimensions
  52, 26, 26; 109 trace groups, rational rank 107. Neither Lean nor the exact checker trusts floating arithmetic.
- `generate_own.py`: the generator. No original reconstruction code, old coefficient entries or numerical warm
  start is an input.
- `OWN_FORMAT.md`: the certificate's format and normalization.
- `rigidity_check.py`: the exact checker. `rigidity_negative.py`: 17 altered certificates, all rejected.
- `export_lean.py`: derives the ten Lean rigidity data files and reduction hints, which the kernel checks;
  `--check` confirms the committed files match without writing.

      python3 -I -B support/rigidity_check.py support/own_certificate.json
      python3 -I -B support/rigidity_negative.py support/own_certificate.json
      python3 -I -B support/export_lean.py support/own_certificate.json --check

A changed certificate needs a reviewed pin first. Do not regenerate sources during a build.

## Perturbation hints (Sections 5 and 6)

- `generate_upper_witness.py`: computes 108 exact matrices for the twelve doubled matching triples;
  `upper_witness.json` records them with their provenance. The upper skew, Taylor and Gram modules check each
  equation.
- `export_upper_hints.py`: the eight staged upper input hints. `export_lower_hints.py`: five flat hints in
  `LowerSecondVariation.lean` and two stationary hints in `LowerStationarity.lean`. `export_transverse_hints.py`:
  nine transverse hints and an exact inverse. `export_gram_hints.py`: the staged Gram products and scalar traces.
  Lean checks every defining equation and coefficient.
- `coefficients_check.py`: our exact paper arithmetic, the only input these generators read besides our matrix
  renderer.

      python3 -B support/export_upper_hints.py --check
      python3 -B support/export_lower_hints.py --check
      python3 -B support/export_lower_hints.py --check --linear
      python3 -B support/export_transverse_hints.py --check
      python3 -B support/export_gram_hints.py --check

## Records of earlier checks

- `validation.json`: on the identical proof sources, a full kernel replay, a cold build, the axiom audit and the
  controls, with 17 altered certificates rejected (2026-12-15).
- `public-validation.json`: a clean rebuild and a Comparator run with both kernels (2026-12-15).
- `excluded-data-blobs.json`: the 20 earlier versions of the Lean data files (19 distinct git blobs), made before
  this repository's own generator.
- `history-validation.json`: none of those 19 blobs is reachable in this repository's history.

## Earlier paths

Until 2026-12-19 these files sat in `certificates/`, and the three validation records in `verification/`; records
written before then name those paths. Six files still name `certificates/` inside them and are kept byte for byte,
because a hash of each is recorded elsewhere: `own_certificate.json` and `rigidity_check.py` (read by reader test 1),
`generate_own.py` (its SHA-256 is in the certificate), `generate_upper_witness.py`, `coefficients_check.py` and
`lean/Proof/UpperWitnessData.lean` (their SHA-256s are in `upper_witness.json`). To run either generator again, run it
from a checkout made before 2026-12-19.

## Differences from the template

- `.github/workflows/build.yml`: a 300-minute timeout in place of 120, for the 118-file import chain, and a step
  that checks the memory-safe import order (`scripts/order_builds.py --check`).
- `.github/workflows/palomar-preflight.yml`: the same import-order check, run before the preflight job.
