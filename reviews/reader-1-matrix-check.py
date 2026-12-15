import sympy as S
r=S.Rational
s=S.I*S.sqrt(3)
simp=lambda x:S.simplify(S.expand(x))
sm=lambda M:M.applyfunc(simp)
I=S.eye(3)
W=S.diag(r(5,8),r(1,4),r(1,8))
one=S.ones(3,1)
ad=lambda M:sm(W.inv()*S.conjugate(M).T*W)
R=I-2*one*one.T*W
A=S.diag(1,(4+5*s)/13,(-1+2*s)/13)
C=sm(R*A*R);D=sm(A+C)
E=sm((13*ad(D)*D-4*I)/23); F=I-E
vv=one*one.T*W
rho=sm(r(5,28)*vv+r(23,28)*(E-vv))
h=lambda M:sm(ad(D)*M+ad(M)*D)
comm=lambda U,V:sm(U*V-V*U)
LL=lambda X:sm(E*h(comm(X,C))*E)
tr=lambda M:simp(S.trace(M))
P=[S.diag(*[int(i==j) for i in range(3)]) for j in range(3)]
J=lambda i,j: W[j,j]*S.eye(3)[:,i]*S.eye(3)[j,:]-W[i,i]*S.eye(3)[:,j]*S.eye(3)[i,:]
Kp=lambda i,j:s*(W[j,j]*S.eye(3)[:,i]*S.eye(3)[j,:]+W[i,i]*S.eye(3)[:,j]*S.eye(3)[i,:])
Xs=-r(3,5)*J(0,1)+r(2,5)*J(0,2)+J(1,2)
X=[26*J(0,2),r(156,5)*J(0,1)-r(104,5)*J(0,2),26*J(0,1),Xs]
L=[P[0],P[1],S.zeros(3),S.zeros(3)]
N=[S.zeros(3),S.zeros(3),sm(R*P[0]*R),S.zeros(3)]
eta=[-15+17*s,-9+5*s,-15+17*s]
V=[eta[i]*L[i] if i<3 else L[i] for i in range(4)]
WW=[eta[i]*N[i] if i<3 else N[i] for i in range(4)]
M=[sm(V[i]+WW[i]+comm(X[i],C)) for i in range(4)]
H=[h(m) for m in M]
G=S.zeros(4)
for i in range(4):
 for j in range(4):
  J2=sm(comm(X[i],WW[j])+comm(X[j],WW[i])+r(1,2)*(comm(X[i],comm(X[j],C))+comm(X[j],comm(X[i],C))))
  G[i,j]=simp(tr(rho*(ad(M[i])*M[j]+ad(M[j])*M[i]+h(J2)+r(13,23)*(H[i]*F*H[j]+H[j]*F*H[i])))/2)
print('E',E)
print('projection, vv contained, rank, trace rho',sm(E*E-E)==S.zeros(3),sm(E*vv-vv)==S.zeros(3),E.rank(),tr(rho))
print('rho eig poly',rho.charpoly().as_expr().factor())
base=[s*P[i] for i in range(3)]+[J(i,j) for i in range(3) for j in range(i+1,3)]+[Kp(i,j) for i in range(3) for j in range(i+1,3)]
print('linear traces',[tr(rho*LL(B)) for B in base])
print('pert triples',[tr(rho*ad(D)*(L[i]+N[i])) for i in range(3)])
print('flat killed',LL(Xs)==S.zeros(3))
BB=[J(0,1),J(0,2),Kp(0,1)]
T=S.Matrix([[simp(S.re(LL(B)[0,a])) for B in BB] for a in range(3)])
print('transverse table',T,'det',T.det())
print('linear cancellation',[sm(E*h(M[i])*E)==S.zeros(3) for i in range(4)])
print('G',G)
KK=G[:3,:3]-52*G[:3,3]*G[3,:3]
print('K',KK)
print('9basis det',S.Matrix.hstack(*[q.reshape(9,1) for q in [I,P[0],P[1],R*P[0]*R,R*P[1]*R,P[0]*R*P[0]*R,P[0]*R*P[1]*R,P[1]*R*P[0]*R,P[1]*R*P[1]*R]]).det().factor())
