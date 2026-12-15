# Local checks and controls

Lean files check exact proof objects and reject altered mathematical data. Numerical searches
produce candidates; they provide evidence until exact arithmetic and the kernel validate them.

The numerical generator discovers candidates; the exact checker and exporter live in `certificates/`.
`CertificateNegative.lean` proves that altered coefficient/product data and a changed trace constant
are rejected; `CertificateAxioms.lean` audits the completed value, kernel spanning, relation forcing
and representation map.
Run both via `scripts/lean_local.py lake env lean scripts/checks/<file>.lean`.
The live mathematical proofs remain under `lean/Proof/`; these are diagnostics of their trust boundary.

`UpperNegative.lean` rejects a changed Taylor coefficient and a non-skew generator.

`LowerNegative.lean` rejects an omitted flat direction, changed flat trace and changed stationary hint.
It also shows why the absorption estimate needs convergence: constant T=1 satisfies the cubic inequality
when t=0, but it is not O(t²). All four controls use only the three permitted axioms.

`LowerBridgeNegative.lean` rejects a deleted cubic term and the wrong reference residual sign.

`LowerTransverseNegative.lean` rejects an altered rank entry and omission of the zero weighted-trace condition.

`LowerPreRateNegative.lean` rejects a changed total trace and exhibits a nonzero invisible flat direction.

`LowerGramNegative.lean` rejects changed flat and spectral off-diagonal entries in the full Gram.

`scripts/check_negative_local.py --out <fresh directory>` runs the real Comparator and statement mutation.
Run it through `scripts/lean_local.py lake env python3 -B`; it restores Challenge and writes no .log files.
