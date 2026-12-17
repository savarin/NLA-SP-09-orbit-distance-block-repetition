"""Independent reader replay: SymPy integer matrices, separately reduced cyclic words."""
import json, copy, sys
from pathlib import Path
import sympy as S
path=Path(sys.argv[1])  # Pass the frozen own_certificate.json as the only argument.
data=json.loads(path.read_text())
def pair(block,key): return S.Matrix(block[key+'_real']).applyfunc(int),S.Matrix(block[key+'_s']).applyfunc(int)
def plus(A,B): return A[0]+B[0],A[1]+B[1]
def mul(A,B): return A[0]*B[0]-3*A[1]*B[1],A[0]*B[1]+A[1]*B[0]
def adj(A): return A[0].T,-A[1].T

def cyclic(w):
 w=list(w)
 while len(w)>1:
  found=False
  for i in range(len(w)):
   j=(i+1)%len(w)
   if w[i]//2==w[j]//2:
    if w[i]!=w[j]:return None
    w.pop(i)
    found=True;break
  if not found:break
 w=tuple(w)
 return min((w[i:]+w[:i] for i in range(len(w))),default=())

def scalar_mul(x,y):return x[0]*y[0]-3*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
words=[()]
for n in range(1,5):
 from itertools import product
 words.extend(w for w in product(range(4),repeat=n) if all(w[i]//2!=w[i+1]//2 for i in range(n-1)))
R=S.eye(3)-S.ones(3,1)*S.Matrix([[5,2,1]])/4
units=[S.diag(1,0,0),S.diag(0,1,0)]
letters=units+[R*P*R for P in units]
values=[]
for w in words:
 v=S.eye(3)
 for a in w:v=v*letters[a]
 values.append(v)
s=S.I*S.sqrt(3);A=S.diag(1,(4+5*s)/13,(-1+2*s)/13);DD=A+R*A*R
W=S.diag(5,2,1)
star=lambda M:W.inv()*S.conjugate(M).T*W
localizers=[S.eye(3),S.Rational(27,13)*S.eye(3)-star(DD)*DD,S.Rational(27,13)*S.eye(3)-DD*star(DD)]

def replay(d,verbose=False):
 grams=[]; margins=[]
 for b,rows,cols in zip(d['blocks'],[61,29,29],[52,26,26]):
  K,H,U=(pair(b,k) for k in ['kernel','matrix','preconditioner'])
  assert K[0].shape==(rows,cols) and H[0].shape==U[0].shape==(cols,cols)
  assert H==adj(H)
  F=mul(adj(U),mul(H,U))
  assert F==adj(F)
  mg=[F[0][i,i]-sum(abs(F[0][i,j])+2*abs(F[1][i,j]) for j in range(cols) if j!=i) for i in range(cols)]
  assert min(mg)>0
  margins.append(min(mg)); grams.append(mul(K,mul(H,adj(K))))
 Q=(S.Matrix(d['q_real']).applyfunc(int),S.Matrix(d['q_s']).applyfunc(int))
 grams[1]=plus(grams[1],tuple(int(d['coordinate_denominator'])*x for x in mul(Q,adj(Q))))
 D={():(-2,4),(0,):(14,-2),(1,):(5,3),(2,):(14,-2),(3,):(5,3)}
 hs=[{():(169,0)},{():(351,0)},{():(351,0)}]
 for w,x in D.items():
  for v,y in D.items():
   for j,coeff in [(1,scalar_mul((x[0],-x[1]),y)),(2,scalar_mul(x,(y[0],-y[1])))]:
    old=hs[j].get(w+v,(0,0));hs[j][w+v]=(old[0]-coeff[0],old[1]-coeff[1])
 result={}
 for j,B in enumerate(grams):
  for a in range(B[0].rows):
   for b in range(B[0].cols):
    coeff=int(B[0][b,a]),int(B[1][b,a])
    for w,c in hs[j].items():
     key=cyclic(tuple(reversed(words[a]))+w+words[b])
     if key is None:continue
     factor=1 if len(key)==1 else 3
     if len(key)==1:key=()
     z=scalar_mul(coeff,c);old=result.get(key,(0,0));result[key]=(old[0]+factor*z[0],old[1]+factor*z[1])
 assert all(z==(0,0) for z in result.values())
 # Full model kernel: exact relation vanishing and a free-coordinate minor.
 evalmat=S.Matrix.hstack(*[v.reshape(9,1) for v in values])
 assert evalmat[:,:9].det()==S.Rational(75,32768)
 K0=pair(d['blocks'][0],'kernel')
 assert K0[1]==S.zeros(61,52)
 assert evalmat*K0[0]==S.zeros(9,52)
 assert K0[0][9:,:].det()!=0
 if verbose:print('Independent replay:',len(result),'zero trace groups; positivity margins',margins,'; kernel determinant',K0[0][9:,:].det())
 return True
replay(data,True)
# The nonzero distinguished trace and model localizer kernel assertions are separate exact checks.
for j,bl in enumerate(data['blocks']):
 K=pair(bl,'kernel');coeff=K[0]+s*K[1]
 polynomials=[sum((values[i]*coeff[i,c] for i in range(coeff.rows)),S.zeros(3)) for c in range(coeff.cols)]
 free=data['provenance']['kernels'][j]['free']
 scale=int(data['provenance']['kernels'][j]['tail_scale'])
 assert K[0].extract(free,range(coeff.cols))==scale*S.eye(coeff.cols)
 assert K[1].extract(free,range(coeff.cols))==S.zeros(coeff.cols)
 if j:
  assert localizers[j].applyfunc(S.simplify).rank()==1
  pivotmap=S.Matrix.hstack(*[(localizers[j]*values[i]).reshape(9,1) for i in range(3)])
  assert pivotmap.applyfunc(S.simplify).rank()==3
 assert all((localizers[j]*p).applyfunc(S.simplify)==S.zeros(3) for p in polynomials)
print('All three model-kernel vanishings checked exactly.')
q=sum((values[i]*(int(data['q_real'][i])+s*int(data['q_s'][i])) for i in range(29)),S.zeros(3))
print('Distinguished normalized model trace:',S.simplify(S.trace(q)/3))
assert S.simplify(S.trace(q)/3)==96844800
assert (localizers[1]*q).applyfunc(S.simplify)==S.zeros(3)
for name,change in [
 ('coefficient',lambda d:d['blocks'][0]['matrix_real'][0].__setitem__(0,str(int(d['blocks'][0]['matrix_real'][0][0])+1))),
 ('kernel',lambda d:d['blocks'][0]['kernel_real'][0].__setitem__(0,str(int(d['blocks'][0]['kernel_real'][0][0])+1))),
 ('distinguished',lambda d:d['q_real'].__setitem__(0,str(int(d['q_real'][0])+1)))]:
 corrupt=copy.deepcopy(data);change(corrupt)
 try:replay(corrupt)
 except AssertionError:print('Rejected altered',name,'without consulting a hash.')
 else:raise AssertionError('corruption accepted')
