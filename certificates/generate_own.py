#!/usr/bin/env python3
"""Generate a new SP-09 certificate from the model, never from an existing certificate.

Input mathematics: FORMAT.md and the permitted exact replay contract. No original
reconstruction code or certificate entries are read. All discovery starts at identity.
"""
import os
for key in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key] = '4'
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import hashlib
import json
import time
import numpy as np
from scipy import linalg as la
import sympy as sp
from sympy.polys.matrices import DomainMatrix

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'.build-slot'/'own-cert'
OUT.mkdir(parents=True,exist_ok=True)
ZERO=(F(0),F(0)); ONE=(F(1),F(0))
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def sub(x,y): return add(x,neg(y))
def mul(x,y): return x[0]*y[0]-3*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def conj(x): return x[0],-x[1]
def inv(x):
    d=x[0]*x[0]+3*x[1]*x[1]
    return x[0]/d,-x[1]/d

def ident(n): return [[ONE if i==j else ZERO for j in range(n)] for i in range(n)]
def mm(A,B):
    return [[reduce(add,(mul(x,y) for x,y in zip(row,col)),ZERO) for col in zip(*B)] for row in A]
def star(A): return [[conj(x) for x in col] for col in zip(*A)]
def scale(c,A): return [[mul(c,x) for x in row] for row in A]
def plus(A,B): return [[add(x,y) for x,y in zip(a,b)] for a,b in zip(A,B)]
def embed(A): return np.array([[float(a)+1j*np.sqrt(3)*float(b) for a,b in row] for row in A])
def words(degree):
    result=[()]
    for n in range(1,degree+1):
        result += [w+(x,) for w in result if len(w)==n-1 for x in range(4)
                   if not w or w[-1]//2 != x//2]
    return result

def null_basis(A):
    A=[[tuple(x) for x in row] for row in A]
    m,n=len(A),len(A[0]); piv=[]; r=0
    for j in range(n):
        at=next((i for i in range(r,m) if A[i][j]!=ZERO),None)
        if at is None: continue
        A[r],A[at]=A[at],A[r]
        c=inv(A[r][j]); A[r]=[mul(c,x) for x in A[r]]
        for i in range(m):
            if i!=r and A[i][j]!=ZERO:
                c=A[i][j];A[i]=[sub(x,mul(c,y)) for x,y in zip(A[i],A[r])]
        piv.append(j);r+=1
        if r==m:break
    free=[j for j in range(n) if j not in piv]
    K=[[ZERO for _ in free] for _ in range(n)]
    for t,j in enumerate(free):
        K[j][t]=ONE
        for i,p in enumerate(piv):K[p][t]=neg(A[i][j])
    d=lcm(*(v.denominator for row in K for x in row for v in x))
    K=[[(int(a*d),int(b*d)) for a,b in row] for row in K]
    g=reduce(gcd,(abs(v) for row in K for x in row for v in x))
    K=[[(a//g,b//g) for a,b in row] for row in K]
    return K,piv,free,d//g

def model():
    I=ident(3)
    w=[F(5,8),F(1,4),F(1,8)]
    R=[[(F(i==j)-2*w[j],F(0)) for j in range(3)] for i in range(3)]
    P=[[[ONE if i==j==k else ZERO for j in range(3)] for i in range(3)] for k in range(2)]
    X=P+[mm(mm(R,p),R) for p in P]
    D=[((),(-2,4)),((0,),(14,-2)),((1,),(5,3)),((2,),(14,-2)),((3,),(5,3))]
    T=scale(D[0][1],I)
    for (x,),c in D[1:]: T=plus(T,scale(c,X[x]))
    metric=[F(5),F(2),F(1)]
    Tsharp=[[mul((metric[j]/metric[i],F(0)),conj(T[j][i])) for j in range(3)] for i in range(3)]
    H=[plus(scale((F(351),F(0)),I),scale((-F(1),F(0)),mm(Tsharp,T))),
       plus(scale((F(351),F(0)),I),scale((-F(1),F(0)),mm(T,Tsharp)))]
    W=words(4); evals=[]
    for word in W:
        A=I
        for letter in word:A=mm(A,X[letter])
        evals.append(A)
    Es=[[[evals[j][a][b] for j in range(61)] for a in range(3) for b in range(3)]]
    for h in H:
        localized=[mm(h,A) for A in evals[:29]]
        Es.append([[localized[j][a][b] for j in range(29)] for a in range(3) for b in range(3)])
    kernels=[]; meta=[]
    for E,rank in zip(Es,[9,3,3]):
        K,piv,free,d=null_basis(E)
        assert len(piv)==rank
        assert piv==list(range(rank))
        assert all(x==ZERO for row in mm(E,K) for x in row)
        kernels.append(K);meta.append(dict(pivots=piv,free=free,tail_scale=d))
    return W,D,kernels,meta

def cyclic(word):
    w=list(word)
    while len(w)>1:
        for i in range(len(w)):
            j=(i+1)%len(w)
            if w[i]//2==w[j]//2:
                if w[i]!=w[j]:return None
                del w[j]
                break
        else:break
    if not w:return ()
    return min(tuple(w[i:]+w[:i]) for i in range(len(w)))

def trace_system(W,D,kernels):
    tables=[];groups=set()
    for block,n in enumerate([61,29,29]):
        terms=[((),(169 if block==0 else 351,0))]
        if block:
            for u,x in D:
                for v,y in D:
                    c=mul(conj(x),y) if block==1 else mul(x,conj(y))
                    terms.append((u+v,neg(c)))
        table=defaultdict(lambda:np.zeros((n,n,2),dtype=np.int64))
        for i in range(n):
            for j in range(n):
                for word,c in terms:
                    key=cyclic(W[j][::-1]+word+W[i])
                    if key is None:continue
                    weight=1 if len(key)==1 else 3
                    if len(key)==1:key=()
                    table[key][i,j,0]+=int(weight*c[0]);table[key][i,j,1]+=int(weight*c[1])
        groups.update(table);tables.append(table)
    keys=sorted(groups,key=lambda w:(len(w),w));assert len(keys)==109,len(keys)
    exact_parts=[];numeric_parts=[];Rs=[]
    for K,tab,n in zip(kernels,tables,[61,29,29]):
        Kr=np.array([[a for a,b in row] for row in K],dtype=np.int64)
        Ki=np.array([[b for a,b in row] for row in K],dtype=np.int64)
        C=np.stack([tab.get(key,np.zeros((n,n,2),dtype=np.int64)) for key in keys])
        Cr,Ci=C[:,:,:,0],C[:,:,:,1]
        bound=32*int(max(np.abs(Kr).max(),np.abs(Ki).max()))**2*int(np.abs(C).max())*n*n
        assert bound<2**62,('integer multiplication overflow bound',bound)
        Xr=Kr.T@Cr-3*(Ki.T@Ci); Xi=Kr.T@Ci+Ki.T@Cr
        Br=Xr@Kr+3*(Xi@Ki);Bi=Xi@Kr-Xr@Ki
        k=Kr.shape[1];a,b=np.triu_indices(k,1)
        er=np.concatenate([Br[:,np.arange(k),np.arange(k)],Br[:,a,b]+Br[:,b,a],-3*(Bi[:,a,b]-Bi[:,b,a])],axis=1)
        ei=np.concatenate([Bi[:,np.arange(k),np.arange(k)],Bi[:,a,b]+Bi[:,b,a],Br[:,a,b]-Br[:,b,a]],axis=1)
        exact_parts.append(np.concatenate([er,ei],axis=0))
        Q,R=la.qr(Kr+1j*np.sqrt(3)*Ki,mode='economic');Rs.append(R)
        B=Q.T@(Cr+1j*np.sqrt(3)*Ci)@Q.conj()
        co=np.concatenate([B[:,np.arange(k),np.arange(k)],(B[:,a,b]+B[:,b,a])/np.sqrt(2),1j*(B[:,a,b]-B[:,b,a])/np.sqrt(2)],axis=1)
        numeric_parts.append(np.concatenate([co.real,co.imag],axis=0))
    return np.concatenate(exact_parts,axis=1),np.concatenate(numeric_parts,axis=1),Rs,keys

SIZES=[52,26,26]
def pack(M):
    k=len(M);i,j=np.triu_indices(k,1)
    return np.r_[M.diagonal().real,np.sqrt(2)*M[i,j].real,np.sqrt(2)*M[i,j].imag]
def unpack(v,k):
    i,j=np.triu_indices(k,1);n=len(i)
    M=np.diag(v[:k].astype(complex));M[i,j]=(v[k:k+n]+1j*v[k+n:k+2*n])/np.sqrt(2)
    M[j,i]=M[i,j].conj();return M

def feasibility(A):
    trace=np.concatenate([pack(np.eye(k)) for k in SIZES])
    M=np.vstack([A,trace]);rhs=np.r_[np.zeros(len(A)),1.]
    norms=la.norm(M,axis=1);keep=norms>1e-12;M=M[keep]/norms[keep,None];rhs=rhs[keep]/norms[keep]
    U,s,Vh=la.svd(M,full_matrices=False)
    rank=int(np.sum(s>1e-10*s[0]));V=Vh[:rank];target=(U[:,:rank].T@rhs)/s[:rank]
    print('numerical affine rank',rank,'smallest kept singular value',s[rank-1],flush=True)
    assert la.norm(rhs-U[:,:rank]@(U[:,:rank].T@rhs))<1e-8
    cuts=np.cumsum([0]+[k*k for k in SIZES]);x=trace/sum(SIZES)
    best=-1.;started=time.monotonic()
    for epsilon in [1e-5,1e-6,1e-7,1e-8]:
        for it in range(15000):
            parts=[]
            for k,a,b in zip(SIZES,cuts[:-1],cuts[1:]):
                d,Q=la.eigh(unpack(x[a:b],k),check_finite=False)
                parts.append(pack((Q*np.maximum(d,epsilon))@Q.conj().T))
            y=np.concatenate(parts);v=2*y-x;z=v+V.T@(target-V@v);x+=z-y
            if it%100==0:
                mineig=min(la.eigvalsh(unpack(z[a:b],k),check_finite=False)[0] for k,a,b in zip(SIZES,cuts[:-1],cuts[1:]))
                err=float(la.norm(M@z-rhs));best=max(best,mineig)
                print('feasible search',epsilon,it,'min eig',mineig,'affine residual',err,'seconds',time.monotonic()-started,flush=True)
                np.save(OUT/'numerical-latest.npy',z)
                if mineig>1e-9 and err<1e-8:return z,dict(rank=rank,epsilon=epsilon,iteration=it,min_eigenvalue=float(mineig),residual=err)
        if time.monotonic()-started>900:break
    raise RuntimeError('No strictly feasible numerical point; best minimum eigenvalue '+str(best))

def sparse_pivots(A):
    unique={}
    for i,row in enumerate(A):
        g=reduce(gcd,(abs(int(x)) for x in row));
        if not g:continue
        d={j:int(x)//g for j,x in enumerate(row) if x}
        if next(iter(d.values()))<0:d={j:-v for j,v in d.items()}
        key=tuple(d.items())
        if key not in unique:unique[key]=(i,d)
    active=list(unique.values());pivrows=[];pivcols=[]
    print('primitive unique constraint rows',len(active),flush=True)
    while active:
        counts=Counter(j for _,d in active for j in d)
        candidates=[]
        for t,(origin,d) in enumerate(active):
            for j,v in d.items():
                candidates.append((abs(v).bit_length(),(len(d)-1)*(counts[j]-1),abs(v),t,j))
        if not candidates:break
        _,_,_,t,j=min(candidates);origin,pivot=active.pop(t);p=pivot[j]
        pivrows.append(origin);pivcols.append(j)
        updated=[]
        for orig,row in active:
            a=row.get(j,0)
            if a:
                div=gcd(abs(p),abs(a));u=p//div;v=a//div
                new={c:u*row.get(c,0)-v*pivot.get(c,0) for c in row.keys()|pivot.keys()}
                new={c:w for c,w in new.items() if w}
                if new:
                    g=reduce(gcd,(abs(w) for w in new.values()))
                    row={c:w//g for c,w in new.items()}
                else:row={}
            if row:updated.append((orig,row))
        active=updated
        if len(pivcols)%10==0:print('exact pivots',len(pivcols),'last',p,'remaining rows',len(active),flush=True)
    return pivrows,pivcols

def coordinate_vector(z,Rs):
    values=[];cut=0
    for k,R in zip(SIZES,Rs):
        H=unpack(z[cut:cut+k*k],k);cut+=k*k
        Ri=la.inv(R);Z=Ri@H@Ri.conj().T;i,j=np.triu_indices(k,1)
        values.extend(np.r_[Z.diagonal().real,Z[i,j].real,Z[i,j].imag/np.sqrt(3)].tolist())
    return np.array(values)

def exact_round_project(A,values):
    rows,cols=sparse_pivots(A)
    P=sp.Matrix(A[np.ix_(rows,cols)].tolist())
    print('inverting exact pivot matrix',P.shape,flush=True)
    ni,de=DomainMatrix.from_Matrix(P).inv_den()
    ni=ni.to_Matrix();den=int(de)
    if den<0:ni=-ni;den=-den
    print('pivot inverse denominator digits',len(str(den)),flush=True)
    AA=A.astype(object)
    for grid in [10**12,10**16,10**20,10**24]:
        nums=[int(round(v*grid)) for v in values]
        residual=AA@np.array(nums,dtype=object)
        correction=ni*sp.Matrix([-int(residual[i]) for i in rows])
        rat=[F(v,grid) for v in nums]
        for j,c in zip(cols,correction):rat[j]+=F(int(c),grid*den)
        check=AA@np.array(rat,dtype=object)
        assert all(x==0 for x in check),'Exact projection did not satisfy all equations'
        matrices=field_matrices(rat)
        minimum=min(la.eigvalsh(embed(M),check_finite=False)[0] for M in matrices)
        print('exact projected grid',grid,'min eigenvalue',minimum,flush=True)
        if minimum>0:
            common=lcm(*(v.denominator for v in rat))
            matrices=[[[ (int(a*common),int(b*common)) for a,b in row] for row in M] for M in matrices]
            return matrices,dict(grid=grid,pivot_rank=len(rows),inverse_denominator=str(den),common_denominator=str(common),float_min_eigenvalue=float(minimum))
    raise RuntimeError('Exact projection lost positivity at every precision')

def field_matrices(v):
    matrices=[];cut=0
    for k in SIZES:
        block=v[cut:cut+k*k];cut+=k*k;n=k*(k-1)//2
        M=[[ZERO for _ in range(k)] for _ in range(k)]
        for i in range(k):M[i][i]=(block[i],F(0))
        for t,(i,j) in enumerate(zip(*np.triu_indices(k,1))):
            M[i][j]=(block[k+t],block[k+n+t]);M[j][i]=conj(M[i][j])
        matrices.append(M)
    return matrices

def fresh_q(K):
    for j in range(len(K[0])):
        column=[row[j] for row in K]
        if any(x!=(0,0) for x in column[5:]):continue
        trace_num=add(mul((3,0),column[0]),reduce(add,column[1:5],(0,0)))
        if trace_num!=(0,0):
            c=mul((3,0),conj(trace_num));q=[mul(x,c) for x in column]
            tau=mul(trace_num,conj(trace_num))
            assert tau[1]==0 and tau[0]>0
            return q,j,c,tau[0]
    raise RuntimeError('No fresh low-degree column with nonzero trace')

def positivity_witness(Z):
    Zc=embed(Z);normal=float(np.max(np.abs(Zc)))
    L=la.cholesky(Zc/normal,lower=True)
    C=la.solve_triangular(L.conj().T,np.eye(len(Z)),lower=False)
    for grid in [10**3,10**5,10**7,10**9,10**11,10**13]:
        S=[[(int(round(z.real*grid)),int(round(z.imag/np.sqrt(3)*grid))) for z in row] for row in C]
        G=mm(star(S),mm(Z,S))
        margins=[row[i][0]-sum(abs(a)+2*abs(b) for j,(a,b) in enumerate(row) if j!=i) for i,row in enumerate(G)]
        print('witness',len(Z),'grid',grid,'minimum margin',min(margins),flush=True)
        if min(margins)>0:return S,grid,min(margins)
    raise RuntimeError('Integer positivity witness failed')

def save_parts(out,prefix,M):
    out[prefix+'_real']=[[str(a) for a,b in row] for row in M]
    out[prefix+'_s']=[[str(b) for a,b in row] for row in M]

def main():
    started=time.monotonic();W,D,Ks,km=model()
    print('Fresh exact kernels:',km,flush=True)
    (OUT/'kernels.json').write_text(json.dumps(dict(kernels=Ks,metadata=km)))
    A,Af,Rs,keys=trace_system(W,D,Ks)
    np.savez(OUT/'trace-system.npz',exact=A,numeric=Af,**{'R'+str(i):R for i,R in enumerate(Rs)})
    z,discovery=feasibility(Af)
    np.save(OUT/'strict-point.npy',z)
    Zs,rounding=exact_round_project(A,coordinate_vector(z,Rs))
    q,j,c,qtrace=fresh_q(Ks[1]);subtract=mul(c,conj(c));assert subtract[1]==0
    t=1
    while True:
        candidate=[[[mul((t,0),v) for v in row] for row in Z] for Z in Zs]
        candidate[1][j][j]=sub(candidate[1][j][j],subtract)
        if min(la.eigvalsh(embed(M),check_finite=False)[0] for M in candidate)>0:break
        t*=2
    data={'coordinate_denominator':'1','q_real':[str(a) for a,b in q],'q_s':[str(b) for a,b in q],'blocks':[],
          'provenance':{'generator':'certificates/generate_own.py','generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'inputs':'FORMAT.md mathematics and permitted replay contract; no old coefficient data or reconstruction scripts',
          'discovery':discovery,'rounding':rounding,'kernels':km,'homogeneous_scale':str(t),'q_column':j,'q_multiplier':[str(x) for x in c],'q_trace':str(qtrace),
          'numpy':np.__version__,'sympy':sp.__version__}}
    for K,Z in zip(Ks,candidate):
        S,grid,margin=positivity_witness(Z);block={'preconditioner_scale':str(grid),'minimum_margin':str(margin)}
        for key,M in [('kernel',K),('matrix',Z),('preconditioner',S)]:save_parts(block,key,M)
        data['blocks'].append(block)
    raw=(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()
    target=ROOT/'certificates'/'own_certificate.json';target.write_bytes(raw)
    receipt={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'seconds':time.monotonic()-started,'q_trace':str(qtrace),'kernel_metadata':km,'discovery':discovery,'rounding':rounding}
    (OUT/'generation-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('GENERATED',json.dumps(receipt),flush=True)
if __name__=='__main__':main()
