"""Exact checks of the welfare bound. Python 3, no packages required.

These checks exercise the constructions, independently of any LP or Lean.
They are not a proof of the general statements.
"""
from fractions import Fraction as R
from itertools import product
from collections import defaultdict
from math import floor

H=R(1,2)

def dot(a,b): return sum(x*y for x,y in zip(a,b,strict=True))
def norm(a): return sum(map(abs,a))
def move(a,b,s): return tuple(u+s*(v-u) for u,v in zip(a,b,strict=True))
def diff(a,b): return tuple(u-v for u,v in zip(a,b,strict=True))
def push(S,p): return tuple(dot(row,p) for row in S)
def scale(v,c): return tuple(c*z for z in v)
def join(row,w): return tuple(x*y for x in row for y in w)
def P(t): return (t,(1-t)/2,(1-t)/2)
def normerr(a,b): return norm(diff(a,b))
def zero(n): return [R(0)]*n

def complete(rows,cols,f):
    """Greedy completion of fractional matching, including partially filled cells."""
    i=j=0
    while i<len(rows) and j<len(cols):
        if not rows[i]: i+=1; continue
        if not cols[j]: j+=1; continue
        rate=min(rows[i],cols[j])
        f[i,j]+=rate
        rows[i]-=rate;cols[j]-=rate
    assert sum(rows)==sum(cols)==0

def transport(S,q,N):
    Q=push(S,q)
    m=len(q)*N
    assert len(Q)==len(q) and min(q)>0 and min(Q)>0
    rows=[R(1)]*m
    cols=[R(1)]*m
    f=defaultdict(lambda:R(0))
    for i,r in enumerate(q):
        for j,c in enumerate(Q):
            weight=r*S[j][i]
            if not weight:continue
            u=R(0)
            while u<N:
                k,l=floor(u*r),floor(u*c)
                a,b=i*N+k,j*N+l
                v=min(R(N),(k+1)/r,(l+1)/c)
                assert v>u
                amount=weight*(v-u)
                f[a,b]+=amount
                rows[a]-=amount;cols[b]-=amount
                u=v
    assert min(rows)>=0 and min(cols)>=0
    complete(rows,cols,f)
    return dict(f)

def decompose(m,f):
    """Birkhoff decomposition with rational arithmetic, for small sizes."""
    f=f.copy()
    while f:
        nbr=[[] for _ in range(m)]
        for i,j in f:nbr[i].append(j)
        match={}
        def path(i,visited):
            for j in nbr[i]:
                if j in visited: continue
                visited.add(j)
                if j not in match or path(match[j],visited):
                    match[j]=i
                    return True
            return False
        for i in range(m):assert path(i,set())
        perm=tuple(match[j] for j in range(m))
        assert set(perm)==set(range(m))
        t=min(f[i,j] for j,i in enumerate(perm))
        for j,i in enumerate(perm):
            f[i,j]-=t
            if f[i,j]==0: del f[i,j]
        yield t,perm

def square(a,b):
    d=normerr(a,b)/2
    w=[(1 if p>q else H if p==q else 0) for p,q in zip(a,b,strict=True)]
    mid=(dot(a,w)+dot(b,w))/2
    return tuple(H+d*(r-mid) for r in w)

def top(a):
    t=max(a)
    return tuple(R(x==t,a.count(t)) for x in a)

def score(a,b):
    """Discontinuous truthful rule, even at some unequal report pairs."""
    return tuple((1+u-v)/2 for u,v in zip(top(a),top(b),strict=True))

def check_matching(p,q,S,N,lam):
    Q=push(S,q)
    f=transport(S,q,N)
    m=len(q)*N
    harmonic=sum(R(1,j) for j in range(1,N+1))
    w=[R(1,j)/harmonic for j in range(1,N+1)]
    a,b,A,B=(join(t,w) for t in [p,q,push(S,p),Q])
    est=zero(m)
    delta_q=R(0)
    rows=zero(m);cols=zero(m)
    for (i,j),v in f.items():
        delta_q+=v*abs(b[i]-B[j])
        est[j]+=v*a[i]
        rows[i]+=v;cols[j]+=v
    assert all(r==1 for r in rows+cols)
    delta_p=normerr(A,est)
    if m<=45:
        mix=list(decompose(m,f))
        assert sum(u for u,perm in mix)==1
        assert all(est[j]==sum(u*a[perm[j]] for u,perm in mix) for j in range(m))
        assert delta_q==sum(u*normerr([b[i] for i in perm],B) for u,perm in mix)
        if lam:
            out=move(b,a,-lam)
            assert min(out)>0
            for rule in [square,score]:
                X=rule(A,B)
                rhs=dot(a,rule(a,out))
                for u,perm in mix:
                    c,e,o=(tuple(t[i] for i in perm) for t in (a,b,out))
                    Y=rule(c,B);Z=rule(c,o)
                    assert dot(c,X)<=dot(c,Y)
                    assert dot(B,diff(Y,Z))<=0<=dot(o,diff(Y,Z))
                    assert dot(c,Y)-rhs <= (1+1/lam)*normerr(e,B)
                assert dot(A,X)<=rhs+delta_p+(1+1/lam)*delta_q
    return float(delta_p),float(delta_q)

def transfers(t,s,k):
    h=t+s-1
    a=(1-s,h,1-t)
    b0=(s*(1-s)/t,s*h/t,1-s)
    width=(h-b0[1])/k
    assert 0<s<t<1 and h>0
    assert a[0]+a[1]==t and b0[0]+b0[1]==s and b0[0]*a[1]==a[0]*b0[1]
    for j in range(k):
        b=(b0[0]-j*width,b0[1]+j*width,b0[2])
        bp=(b[0]-width,b[1]+width,b[2])
        den=a[0]*bp[1]-a[1]*bp[0]
        assert den>=width*t
        x=width*(a[1]-bp[1])/den
        y=width*(a[0]-bp[0])/den
        S=((1-x,y,R(0)),(x,1-y,R(0)),(R(0),R(0),R(1)))
        assert min(x,y,1-x,1-y)>=0
        assert push(S,bp)==b
        assert push(S,a)==(a[0]+width,a[1]-width,a[2])
        yield a,bp,S
    assert bp==a[::-1]

def test():
    for n in [5,9,13]:
        for i,j in product(range(1,n), repeat=2):
            if i>j and i+j>n:
                list(transfers(R(i,n),R(j,n),7))
    a,b,T=list(transfers(R(4,5),R(7,20),5))[2]
    rho=R(1,10);sigma=R(1,12)
    lam=rho*sigma/(1+rho+sigma)
    p=move(a,b,-rho)
    q=move(b,p,lam/(1+lam))
    c=move(b,a,-sigma)
    gamma=(1+lam)/(1+rho)
    S=tuple(tuple(v*gamma+(1-gamma)*dot(row,c) for v in row) for row in T)
    assert move(q,p,-lam)==b and push(S,p)==push(T,a) and push(S,q)==push(T,b)
    assert min(p+q+c)>0
    for n in (1,4,10,64,256):
        dp,dq=check_matching(p,q,S,n,lam)
        print(f"pieces per label {n:4}   error in mean {dp:.6g}   mean error {dq:.6g}")
    for d in [R(2,5),R(12,29),R(41,99)]:
        D=R(9,10)
        for n in [1,3,10,100]:
            eta=(D-d)/n
            acc=R(1)
            for k in range(n):
                acc*=1+2*eta/(d+k*eta)
            assert acc==D*(D+eta)/(d*(d+eta))
    print("All rational comparisons passed.")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Please run without -O")
    test()
