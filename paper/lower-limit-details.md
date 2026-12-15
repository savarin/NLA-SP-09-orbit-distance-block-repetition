# The normalized fourth-order inequality

Source: paper.tex Section 6, final paragraph; expand its limiting step before formalization.
After the actual rate proof, X,L,N=O(t²), M=O(t²), J=O(t⁴), Q=O(t⁴) and error=O(t⁶).
The actual test matrix is bounded. Hence rhs=C_0 t⁵ test*test+norm(error) I=O(t⁵), not merely O(t⁴).
This sharper bound is needed: division by t⁴ then makes psi(rhs) tend to zero.

Define the homogeneous quadratic form F(X,L,N)=Q(L+N+[X,C],[X,N]+(1/2)[X,[X,C]]).
It is continuous in the three matrix arguments and satisfies F(aX,aL,aN)=a²F(X,L,N) for real a.
For positive t, therefore t^(-4)Q=F(t^(-2)X,t^(-2)L,t^(-2)N) exactly.
No expansion of an unknown order-three correction is needed at this point.

On the common subsequence from lower-normalization-details.md, let the limits be Y_j and T_0.
The O(t³) transverse correction and exact generator split give
X/t² → sum_j X_j⊗b_jY_j²+X_*⊗T_0.
Exact polynomial jets give L/t² → sum_j inputL_j⊗b_jY_j² and N/t² → sum_j inputN_j⊗b_jY_j².
Here inputL_j=eta_j Lpos_j and inputN_j=eta_j Npos_j already include the perturbation coefficient.
For example L-t²L^[2]=t³L^[3]+t⁴L^[4]=O(t³); divide by t² and use continuity of L^[2].
The same normalization lemma applies to the transverse correction and to the genuine error.

Apply positive psi to the necessary Schur inequality. The X-linear trace is identically zero.
The exact family identity, including the total zero trace of the three lists, leaves
psi(Q)+t⁴ Re tr(fourth(Y(t))) ≤ psi(rhs).
Divide by positive t⁴. Continuity, homogeneity and the preceding limits give
psi(F(limit inputs))+sum_j e_j Re tr(Y_j⁴) ≤ 0.

The complete four-input Gram and its completed square identify the left side as
kappa Re obstruction(Y)+(1/52)Re tr(T_0+52 sum_j G_3j b_jY_j²)².
The square is nonnegative because its matrix is Hermitian. The forced sum is zero and spectra are retained,
so LowerObstruction.matching_obstruction_pos makes the first term strictly positive, with kappa>0.
This is the contradiction; no commutation is assumed in the Gram lifting or the normalized limit.

Finally failure of single_lower_bound constructs a Competitor by the checked compactness bridge.
The contradiction rules out that failure, closes the sole hole, and makes the assembled Solution sorry-free.

Status: implemented in Lean; this note expands the written argument prepared before formalization.
Validation: certificates/validation.json; full Lean/NanoDa replay passes; paper reader scope is in reviews/.
