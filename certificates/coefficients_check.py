"""Exact replay of the displayed calculations in Sections 2-4 of paper/paper.tex.

Checks the matching table of Lemma 2.1, the projection E, the coefficients (3.2)-(3.3), the
rank-three matrix, the Gram matrix (4.3), the matrix K and kappa, in exact arithmetic over
Q(i sqrt 3). No search and no optimization. These are calculations the paper states as "direct
calculation"; this script replays them. Usage: python3 -I -S -B certificates/coefficients_check.py
Pure Python, one thread, under a second. Needs assertions, so do not run it with -O.
"""
import signal
signal.alarm(30)
from fractions import Fraction as r
from itertools import permutations, combinations
if not __debug__:
    raise RuntimeError('The check needs assertions')
ix = range(3)

class Q:
    """a + bs, s squared is -3."""
    def __init__(self, a=0, b=0):
        self.a, self.b = (a.a, a.b) if isinstance(a, Q) else (r(a), r(b))
    def __add__(self, z):
        z = Q(z)
        return Q(self.a+z.a, self.b+z.b)
    __radd__ = __add__
    def __neg__(self):
        return Q(-self.a, -self.b)
    def __sub__(self, z):
        return self + (-z)
    def __mul__(self, z):
        z = Q(z)
        return Q(self.a*z.a-3*self.b*z.b, self.a*z.b+self.b*z.a)
    __rmul__ = __mul__
    def __eq__(self, z):
        z = Q(z)
        return self.a == z.a and self.b == z.b
    def __repr__(self):
        return str(self.a) + ((' + ' + str(self.b)+'s') if self.b else '')
    def conj(self):
        return Q(self.a, -self.b)

class M(tuple):
    def __new__(cls, f):
        return super().__new__(cls, tuple(tuple(Q(f(i,j)) for j in ix) for i in ix))
    def __add__(self, z):
        return M(lambda i,j: self[i][j]+z[i][j])
    def __sub__(self, z):
        return M(lambda i,j: self[i][j]-z[i][j])
    def __matmul__(self, z):
        return M(lambda i,j: sum(self[i][k]*z[k][j] for k in ix))
    def __mul__(self, z):
        return M(lambda i,j: self[i][j]*z)
    @property
    def adj(self):
        return M(lambda i,j: self[j][i].conj() * (w[j]/w[i]))
    def trace(self):
        return sum(self[i][i] for i in ix)

def tab(t):
    return M(lambda i,j: t[i][j])

x,y,z = (0,34,69,60,55,30), (0,-34,-68,-59,-50,-25), (34,0,-1,-5,-10,-30)
edge = [(i,j) for i,a in enumerate(x) for j,b in enumerate(y) if -a-b in z]
assert set(edge) == {(i,j%6) for i in range(6) for j in (i,i+1)}
assert sum(x+y+z) == 0
assert not any(sorted(-u-v for u,v in zip(x,p))==sorted(z) for p in permutations(y))
assert sorted(-x[i]-y[j] for i,j in edge)==sorted(z+z)
print('Allowed sums:', [x[i]+y[j] for i,j in edge])

w = tuple(r(i,8) for i in (5,2,1))
s = Q(0,1)
I = M(lambda i,j: i==j)
O = I*0
P = [M(lambda i,j: i==j==k) for k in ix]
A = M(lambda i,j: (Q(13),Q(4,5),Q(-1,2))[i]*(i==j))*r(1,13)
V = M(lambda i,j: w[j])
R = I-V*2
C = R@A@R
D = A+C
E = (D.adj@D*13-I*4)*r(1,23)
assert E*92 == tab(((82,Q(-2,-2),Q(12,2)),(Q(-5,5),88,Q(9,-5)),(Q(60,-10),Q(18,10),14)))
assert E@E==E==E.adj and E.trace()==2 and E@V==V
F = I-E
rho = (E*23-V*18)*r(1,28)
assert rho.trace()==1 and rho.adj==rho
def measure(Y):
    return (rho@Y).trace()

def J(u,v,imag=False):
    return M(lambda i,j: w[j] * ((i,j)==(u,v)) + w[j]*((i,j)==(v,u))*(1 if imag else -1))*(s if imag else 1)
J12,J13,J23 = real = [J(i,j) for i,j in combinations(ix,2)]
imag = [J(i,j,True) for i,j in combinations(ix,2)]
Xstar = J12*r(-3,5)+J13*r(2,5)+J23
surface = [J12,J13,imag[0]]
eta = [Q(-15,17),Q(-9,5),Q(-15,17)]
left,right = [P[0],P[1],O], [O,O,R@P[0]@R]
coeff = [measure(D.adj@(L+N)) for L,N in zip(left,right)]
assert [q*364 for q in coeff]==[Q(153,-45),Q(225,-135),Q(153,-45)]
assert [q.a*364 for q in coeff]==[153,225,153]
assert all((q*e).a==0 for q,e in zip(coeff,eta))
print('Perturbation coefficients:',coeff)

def taylor(U,L,N):
    """Direct truncated series e^(tU)(C+tN)e^(-tU) + A+tL, then square and reduce."""
    assert U+U.adj==O
    UU = U@U*r(1,2)
    D1 = (U@C+N)-C@U+L
    D2 = UU@C+U@N-(U@C+N)@U+C@UU
    H1 = D1.adj@D+D.adj@D1
    H2 = D2.adj@D+D.adj@D2+D1.adj@D1
    reduction = E@H2@E+(E@H1@F@H1@E)*r(13,23)
    return E@H1@E,measure(reduction)
def first(U):
    return taylor(U,O,O)[0]
for U in [p*s for p in P]+real+imag:
    assert measure(first(U))==0
for p in P:
    assert first(p*s)==first((R@p@R)*s)==O
Z = [[first(U)[0][i].a*55016 for U in surface] for i in ix]
assert Z==[[10395,16605,3105],[8289,6426,-2484],[2637,3258,1863]]
det = sum(Z[0][j]*(Z[1][(j+1)%3]*Z[2][(j+2)%3]-Z[2][(j+1)%3]*Z[1][(j+2)%3]) for j in ix)
assert det
print('Scaled transverse determinant:',det)
Xs = [J13*26,J12*r(156,5)-J13*r(104,5),J12*26]
p = [(Xs[i],left[i]*eta[i],right[i]*eta[i]) for i in ix]+[(Xstar,O,O)]
def quad(p):
    q,h = taylor(*p)
    assert q==O and h.b==0
    return h.a
diags = list(map(quad,p))
G = [[(quad(tuple(a+b for a,b in zip(u,v)))-diags[i]-diags[j])/2
      for j,v in enumerate(p)] for i,u in enumerate(p)]
for row in G:
    print('Gram',*(str(e) for e in row))
assert G==[[r(11791,28),r(403,28),r(897,56),r(1,28)],
           [r(403,28),r(6331,28),r(11661,56),r(-83,28)],
           [r(897,56),r(11661,56),r(49179,112),r(-33,56)],
           [r(1,28),r(-83,28),r(-33,56),r(1,52)]]
K = [[G[i][j]-G[i][3]*G[3][j]/G[3][3] for j in ix] for i in ix]
assert [[k*r(98,39) for k in row] for row in K]==[[1058,50,43],[50,-580,295],[43,295,1058]]
b = [295,43,50]
kappa = r(39,98)*295*43*50
assert all(K[i][j]*b[i]*b[j]==kappa for i,j in combinations(ix,2))
print('Common off-diagonal coefficient:', kappa)
