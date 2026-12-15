# The forced sum and normalized compactness

Source: paper.tex Section 6, second paragraph. Write out the implicit steps before formalization.
This step starts only after the actual energy inequality has given T,X=O(t²).
Let Z_j=b_j Y_j² and P=sum_j X_j⊗Z_j, with the three already checked input directions X_j.
The exact input cancellations imply LL(P)+E h(L^[2]+N^[2])E=0.
Define D=S-t²P. The actual necessary Schur inequality then gives
LL(D)≤rhs-Q-t³E h(L^[3]+N^[3])E-t⁴E h(L^[4]+N^[4])E.
The right side is O(t³): the jets are bounded, Q=O(t⁴), and the genuine remainder is O(t⁶).

D is still in the transverse slice. Explicitly its real-coordinate coefficients are
H_1-t²((156/5)Z_1+26Z_2), H_2-t²(26Z_0-(104/5)Z_1), H_3, with zero flat coordinate.
Here the spectral index is zero-based: j=0,1,2, matching the Lean definitions.
These coefficients are Hermitian. Apply the same weighted one-sided bound and transverse inverse to obtain D=O(t³).
No coefficient of the unknown cubic correction is selected or assumed to converge.

Apply the positive map Phi to the actual necessary inequality. Phi(LL(X))=0, and exact jets give
t³ sum_j Y_j ≤ Phi(rhs)-t⁴ fourth(Y)-Phi(Q)=:B, where B=O(t⁴).
For every positive t, multiplication by t^(-3) preserves order, so sum_j Y_j≤t^(-3)B.
The right side tends to zero. Thus every simultaneous limit of the three Y_j has sum≤0.
Their traces always sum to zero, so the limiting sum has zero trace. A negative semidefinite matrix
of zero trace is zero: factor its negative as W*W and use trace(W*W)=0 iff W=0.

The exact normalization lemma is: F=O(t^(p+q)), t≠0 ⇒ t^(-p)F=O(t^q).
It follows by multiplying the Big-O inequality by |t|^(-p), with no lower bound on t assumed.
It makes D/t² tend to zero and T/t² bounded, and later makes the cubic Schur remainder/t⁴ tend to zero.

Extract simultaneous Y_j limits by their compact orbits. Along that subsequence T/t² is eventually bounded.
Replace its finite exceptional values by zero inside a fixed closed ball, extract a further subsequence,
and use eventual equality to recover a limit for the original T/t². The Y_j limits and all inequalities persist.
This avoids assuming a global bound from an eventual one. The limit of T/t² is Hermitian.
The generator split and D/t²→0 now give the limit of X/t² as sum_j X_j⊗b_j(Y_j^infinity)²+X_*⊗T^infinity.
Exact polynomial jets give the corresponding limits of L/t² and N/t² on the same subsequence.

After these limits, take the normalized fourth-order scalar inequality and use the full four-input Gram.
The linear trace of every skew correction vanishes identically, including the unknown O(t³) correction.

Status: implemented in Lean; this note expands the written argument prepared before formalization.
Validation: certificates/validation.json; full Lean/NanoDa replay passes; paper reader scope is in reviews/.
