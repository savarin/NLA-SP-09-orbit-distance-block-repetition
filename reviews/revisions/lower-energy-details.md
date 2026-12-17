# The mixed quadratic error before a rate is known

Source: paper.tex Section 6, the sentence bounding the other quadratic terms.
Fix m=6 and put A=X_*⊗T, B=S, r=‖T‖, s=‖S‖. L,N=O(t²) on the compact list orbits.
Write M_0=[A,C], deltaM=L+N+[B,C], and J_0=(1/2)[A,[A,C]].
The exact difference from J=[A+B,N]+(1/2)[A+B,[A+B,C]] is
deltaJ=[A,N]+[B,N]+(1/2)([A,[B,C]]+[B,[A,C]]+[B,[B,C]]).
These are algebraic identities for arbitrary matrices and require no convergence assumption.

The exact quadratic difference Q(M_0+deltaM,J_0+deltaJ)-Q(M_0,J_0) is
E(M_0† deltaM+deltaM† M_0+deltaM† deltaM+h(deltaJ)
 +(13/23)(h(M_0)Fh(deltaM)+h(deltaM)Fh(M_0)+h(deltaM)Fh(deltaM)))E,
Here † denotes adjoint; multiplication is in the displayed order.

Use ‖[U,V]‖≤2‖U‖‖V‖ and ‖h(V)‖≤2‖D‖‖V‖.
Fixed lifts give ‖A‖≤c_A r and ‖M_0‖≤2‖C‖c_A r.
Compactness gives ‖deltaM‖≤c_M(s+t²).
The displayed deltaJ has norm at most
2‖A‖‖N‖+2s‖N‖+4‖C‖‖A‖s+2‖C‖s²,
and hence at most c_J(r(s+t²)+(s+t²)²).
Submultiplicativity in the exact quadratic difference gives that same bound with another fixed constant.
The bounded real-linear functional psi preserves this norm bound.
The pure-flat term is exactly (1/52) Re tr(T²), by LowerAmplified.pure_flat_trace.

After the transverse estimate s=O(t²+r²), put f=t²+r². The mixed bound is O(rf+f²).
Since t,r→0, eventually |t|,r≤1. Then
rf+f²=t²r+r³+t⁴+2t²r²+r⁴≤t⁴+3t²r+2r³.
The full generator satisfies X=O(r+t²), so the cubic Schur remainder is O((r+t²)³).
For nonnegative a,b, (a+b)³≤4(a³+b³); thus this is O(r³+t⁶)=O(r³+t⁴).
The test matrix tends to E, making the lambda-gamma contribution O(t⁵)=O(t⁴).
All lower linear traces vanish identically at orders two and three; the remaining linear term is O(t⁴).
Applying positive psi to the actual necessary Schur bound therefore yields the actual energy inequality
Re tr(T²)≤C(t⁴+t²r+r³), C≥0, before invoking rate_of_trace_energy.


Status: implemented in Lean; this note expands the written argument prepared before formalization.
Validation: certificates/validation.json; full Lean/NanoDa replay passes; paper reader scope is in reviews/.
