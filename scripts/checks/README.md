# Further checks

Scripts beyond the four in the README: controls that must reject a changed statement or altered data,
and numerical checks of a claim (a constant, a sign, an example), which are evidence, never proof. Each
script says in its docstring what it tests, prints what it checked, and exits with a nonzero status if a
check fails. The paper cites a numerical check only as evidence, by its path. Give every file here, and
every extra file in `scripts/` (such as a build helper CI needs), one line below: its name and what it
does.

Run each Lean control from the repository root with `lake env lean scripts/checks/<file>.lean`; it must
compile, and every altered input it states must be rejected.

- `CertificateNegative.lean`: altered coefficient and product data and a changed trace constant are rejected.
- `CertificateAxioms.lean`: the completed value, kernel spanning, relation forcing and representation map use
  only the three standard axioms.
- `UpperNegative.lean`: rejects a changed Taylor coefficient and a non-skew generator.
- `LowerNegative.lean`: rejects an omitted flat direction, a changed flat trace and a changed stationary hint;
  constant T = 1 satisfies the cubic inequality at t = 0 but is not O(t²), so the absorption needs convergence.
- `LowerBridgeNegative.lean`: rejects a deleted cubic term and the wrong reference residual sign.
- `LowerTransverseNegative.lean`: rejects an altered rank entry and omission of the zero weighted-trace condition.
- `LowerPreRateNegative.lean`: rejects a changed total trace and exhibits a nonzero invisible flat direction.
- `LowerGramNegative.lean`: rejects changed flat and spectral off-diagonal entries in the full Gram matrix.
- `replay_certificate.py`: replays the certificate modules one by one in Lean's own kernel checker.
- `order_builds.py` and `build_order.json`, in `scripts/`: keep the proof files in one import chain so a build
  stays under 7 GiB; CI runs `python3 scripts/order_builds.py --check`.
