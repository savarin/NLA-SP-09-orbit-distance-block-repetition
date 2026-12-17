# Project certificate contract

`own_certificate.json` is generated from the three-dimensional model by `generate_own.py`.
It uses the projection algebra, cyclic trace equations and localizers described in the permitted FORMAT.md.
No original certificate entries or original reconstruction code are generation inputs.
All new generator code and generated data are covered by this repository's LICENSE.

## Mathematical data

Coefficients are integer pairs a+b s, with s²=-3 and conjugation sending s to -s.
The words are the alternating projection words of degree at most four (61) and three (29).
The model is the exact rational similarity of the reference reflection; its adjoint uses diag(5,2,1).
K₀ is the kernel of word evaluation. K₁,K₂ are kernels of left multiplication by the two model localizers.
Exact elimination chooses pivot columns and clears denominators; no supplied basis is an input.
The first nine K₀ evaluation columns are independent. Its free-coordinate scale is derived, not assumed.

Z blocks have sizes 52,26,26. Integer S blocks witness positive definiteness by strict row dominance of S*ZS.
Only that exact integer test is trusted; floating eigenvalues guide discovery but prove nothing.
The checker recomputes all products and all 109 cyclic trace groups and verifies K₀'s full kernel.

## New distinguished polynomial

Choose a fresh K₁ column supported on the first five words, with nonzero normalized trace.
Phase and scale that column to get integer q_num with positive real normalized trace T.
The recorded T is independently checked by the Lean distinguished-trace theorem.
The normalized polynomial is q=q_num/T, so its normalized trace is one.
For positive integer N, the Gram blocks before the common factor T²N are
K₀Z₀K₀*, K₁Z₁K₁*+N q_num q_num*, K₂Z₂K₂*.
The denominator is immaterial to the cleared zero identity replayed by the checker.

Discovery solves a homogeneous identity for strictly positive blocks, with total trace one.
After rounding and exact projection, clear denominators to get integer positive A blocks.
Write q_num=K₁c, choose integer t so tA₁-cc* is positive, and use N=1:
Z₀=tA₀, Z₁=tA₁-cc*, Z₂=tA₂. The resulting middle Gram is exactly tK₁A₁K₁*.
The three cleared Gram trace terms therefore still sum to zero.
The nonzero distinguished trace gives the same strict contradiction below the rigidity norm bound.

## Reproduction

Run the generator locally, pin its output, run `rigidity_check.py`, then `rigidity_negative.py`.
Only after both pass, use `export_lean.py` and rebuild through the required bounded helper.
The artifact's provenance retains versions, settings and exact hashes; raw discovery output stays local.
`../verification/validation.json` summarizes the exact checks and corrupted-input controls.
