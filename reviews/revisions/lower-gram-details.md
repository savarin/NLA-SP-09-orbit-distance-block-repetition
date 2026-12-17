# Checking and lifting the whole four-input Gram

Source: paper.tex Section 4 and the final paragraph of Section 6.
This note expands scalar polarization before formalization; no commutativity of the Hermitian coefficients is assumed.
Let p_i=(X_i,L_i,N_i), i=0,1,2,3, be the four already checked small inputs.
Set C_i=[X_i,C], M_i=L_i+N_i+C_i, and H_i=h(M_i).
For X=sum_i X_i⊗Z_i, L=sum_i L_i⊗Z_i and N=sum_i N_i⊗Z_i, with every Z_i Hermitian,
the first coefficient is sum_i M_i⊗Z_i. The second coefficient is sum_ij U_ij⊗Z_i Z_j, where
U_ij=X_i N_j-N_i X_j+(1/2)(X_i C_j-C_i X_j).
Its adjoint has coefficient U_ji* at the same ordered word Z_i Z_j.

After the weighted trace, the quadratic coefficient is sum_ij q_ij tr(Z_i Z_j), with
q_ij=tr(rho(M_i* M_j+D* U_ij+U_ji* D+(13/23)H_i F H_j)).
Support of rho removes the two outer E projections by trace cyclicity.
Ordinary trace cyclicity gives tr(Z_i Z_j)=tr(Z_j Z_i), even when the matrices do not commute.
Reindexing the double sum therefore replaces q_ij by (q_ij+q_ji)/2 without changing it.
Lean must check all entries of (q_ij+q_ji)/2 against the paper's rational four-by-four G.
Equivalently, take the trace of h(U_ij⊗Z_i Z_j) termwise: trace(Z_j Z_i)=trace(Z_i Z_j)
replaces its adjoint word by the same trace. Its scalar is zU_ij+conj(zU_ij).
This alternative has the same symmetrization; neither version asserts equality of the matrix words.

To keep exact arithmetic small, stage the products rho M_i*, rho H_i F, and
(rho D*)X_i, (rho D*)N_i, (rho D*)C_i as separately checked project-generated hints.
Then every scalar q_ij uses only traces of products of two explicit small matrices.
All hints are computed by our Q(i sqrt(3)) arithmetic and renderer; no external certificate inputs are used.
Lean checks every defining equality, including the symmetrization and the full four-by-four table.

For the leading limits put Z_j=b_j Y_j², j<3, and Z_3=T. The identity
K_ij=G_ij-52G_i3 G_3j gives the exact completed square
sum_ij G_ij tr(Z_i Z_j)=sum_i,j<3 K_ij tr(Z_i Z_j)
 +(1/52)tr(T+52 sum_j<3 G_3j Z_j)².
The matrix inside the square is Hermitian, so its squared trace is nonnegative.
The exact coefficient identities K_ij b_i b_j=kappa for i≠j and K_ii b_i²+e_i=-kappa
then turn the remaining traced coefficient into kappa times LowerObstruction.obstruction(Y).
The forced zero sum makes that obstruction strictly positive by the checked matching theorem.

The normalized fourth-order inequality says this same coefficient is nonpositive, a contradiction.
Every identity involving noncommuting products is used only inside the trace or as an exact ordered-word expansion.

Status: implemented in Lean; this note expands the written argument prepared before formalization.
Validation: certificates/validation.json; full Lean/NanoDa replay passes; paper reader scope is in reviews/.
