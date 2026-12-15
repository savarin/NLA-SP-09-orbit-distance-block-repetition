"""Exact replay of the certificate behind Theorem 3.1 (Rigidity) of paper/paper.tex.

Part of the proof, not evidence: the paper's lower bound depends on this certificate. The script
checks the SHA-256 pin, the positivity of the three coefficient matrices (strict row dominance
after an exact congruence), the cyclic trace identity (109 coefficients, all zero), and the
52-dimensional relation kernel at the reference model. Pure integer arithmetic, standard
library, one thread, under a second. Any failed check raises ArithmeticError("certificate
mismatch") and exits nonzero.

Usage: python3 -I -B certificates/rigidity_check.py [path/to/own_certificate.json]
The default path is certificates/own_certificate.json; see certificates/README.md for where
to get the file. Only the source pin/default path changed; the arithmetic is the permitted reviewed replay.
"""
import hashlib, json, signal, sys
from pathlib import Path
from collections import defaultdict
signal.alarm(45)
path = (Path(sys.argv[1]) if len(sys.argv) > 1
        else Path(__file__).resolve().with_name("own_certificate.json"))
if not path.is_file():
    raise SystemExit(f"{path} not found; see certificates/README.md for where to get it")
expected = "14b9d4119d0ae1918aeda915e8aa54bae540e44b3fb05a520ed21fd7ae29c8c9"
def check(cond):
    if not cond:
        raise ArithmeticError("certificate mismatch")
raw = path.read_bytes()
check(hashlib.sha256(raw).hexdigest()==expected)
print("SHA-256", expected)
data = json.loads(raw)

# Arithmetic in Z[s], s^2 = -3. Matrix entries are pairs.
def adj(p):
    return (p[0],-p[1])
def product(p,q):
    x,y=p
    a,b=q
    return x*a-3*y*b,x*b+y*a
def dagger(M):
    return [list(map(adj, col)) for col in zip(*M)]
def matmul(X,Y):
    cols=list(zip(*Y))
    check(len(X[0])==len(Y))
    def dot(row,col):
        u=v=0
        for (x,y),(a,b) in zip(row,col):
            u+=x*a-3*y*b
            v+=y*a+x*b
        return u,v
    return [[dot(row,col) for col in cols] for row in X]
def load(M,key):
    return [[(int(a),int(b)) for a,b in zip(row,col,strict=True)] for row,col in
             zip(M[key+"_real"],M[key+"_s"],strict=True)]
grams=[]
check(len(data["blocks"])==3)
for block,(n,k) in zip(data["blocks"],[(61,52),(29,26),(29,26)],strict=True):
    T,H,U=(load(block,k) for k in ("kernel","matrix","preconditioner"))
    for M,rows,cols in ((T,n,k),(H,k,k),(U,k,k)):
        check(len(M)==rows and all(len(row)==cols for row in M))
    check(H==dagger(H) and len(U)==len(H)==len(U[0]))
    F=matmul(dagger(U),matmul(H,U))
    margins=[row[i][0]-sum(abs(a)+2*abs(b) for j,(a,b) in enumerate(row) if i!=j)
             for i,row in enumerate(F)]
    check(min(margins)>0)
    print("Positive pivots by strict row dominance after congruence:",len(F),min(margins))
    grams.append(matmul(T,matmul(H,dagger(T))))
    if len(grams)==1:
        kernel=T
check(len(data["q_real"])==len(data["q_s"])==29)
q=list(zip(map(int,data["q_real"]),map(int,data["q_s"])))
for i,u in enumerate(q):
    for j,v in enumerate(q):
        a,b=product(u,adj(v))
        x,y=grams[1][i][j]
        d=int(data["coordinate_denominator"])
        check(d>0)
        grams[1][i][j]=x+d*a,y+d*b

# Words in alternating pairs of projection letters, in the order of the certificate.
W=[()]
for length in range(1,5):
    W += [w+(x,) for w in W if len(w)==length-1 for x in range(4)
          if not w or (w[-1]^x)>=2]
check(len(W)==61)
def reduce_cyclic(word):
    # Collapse each maximal run in one alphabet, starting at an alphabet change.
    if not word: return ()
    k=next((j for j,x in enumerate(word) if (x^word[j-1])>=2),0)
    reduced=[]
    for x in word[k:]+word[:k]:
        if not reduced or (reduced[-1]^x)>=2: reduced.append(x)
        elif reduced[-1]!=x: return None
    t=tuple(reduced)
    return min(t[j:]+t[:j] for j in range(len(t)))
D=[((),(-2,4)),((0,),(14,-2)),((1,),(5,3)),((2,),(14,-2)),((3,),(5,3))]
out=defaultdict(lambda:[0,0])
for a,gram in enumerate(grams):
    P=[((),(169 if a==0 else 351,0))]
    if a:
        for u,x in D:
            for v,y in D:
                z=product(adj(x),y)
                P.append((u+v,(-z[0],-z[1]) if a==1 else (-z[0],z[1])))
    for i,row in enumerate(gram):
        for j,c in enumerate(row):
            for w,d in P:
                t=reduce_cyclic(W[j][::-1]+w+W[i])
                if t is None: continue
                x,y=product(c,d)
                target=out[t if len(t)>1 else ()]
                weight=1 if len(t)==1 else 3
                target[0]+=weight*x
                target[1]+=weight*y
check(all(z==[0,0] for z in out.values()))
print("All trace coefficients vanish, including the constant. Groups:",len(out))

# Evaluate words in rational similarity coordinates. Factor 64 clears
# all letter denominators. A rank lower bound over a prime suffices.
def mm(X,Y):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
I=[[int(i==j) for j in range(3)] for i in range(3)]
R=[[8*I[i][j]-2*w for j,w in enumerate((5,2,1))] for i in range(3)]
units=[[[int(i==j==k) for j in range(3)] for i in range(3)] for k in (0,1)]
letters=[[[64*x for x in row] for row in U] for U in units]+[mm(R,mm(U,R)) for U in units]
def evaluate(w):
    A=I
    for letter in w:
        A=mm(A,letters[letter])
    return [x*64**(4-len(w)) for row in A for x in row]
def rank(M,p=1009):
    rows=[row[:] for row in M]
    basis={}
    for row in rows:
        for j in range(len(row)):
            r=row[j]%p
            if not r:continue
            if j in basis:row=[(a-r*b)%p for a,b in zip(row,basis[j])]
            else:
                basis[j]=[(a*pow(r,-1,p))%p for a in row]
                break
    return len(basis)
evals=list(map(evaluate,W))
check(rank(evals[:9])==9)
check(all(y==0 for row in kernel for x,y in row))
K=[[x for x,y in row] for row in kernel]
check(len(K)==61 and len(K[0])==52 and rank(K)==52)
check(not any(any(row) for row in mm(list(zip(*evals)),K)))
print("Nine basis evaluations independent. Full kernel dimension 52, exact vanishing.")

