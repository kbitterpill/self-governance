"""Exact all-remainder master-square and cube routing checks on finite instances."""
from itertools import product, combinations
from check_cube import verify
if not __debug__: raise RuntimeError("Use standard checks")

def square(s,t):
    n=s+t; table={}
    for i in range(t):
        for j in range(t):table[s+i,s+j]=s+(i+j)%t
        for j in range(s):table[s+i,j]=(i+j)%s
    for i in range(s):
        allowed=[set(range(n))-{v for (_,c),v in table.items() if c==j} for j in range(n)]
        match={}
        def dfs(j,seen):
            for v in sorted(allowed[j]-seen):
                if v in seen:continue
                seen.add(v)
                if v not in match or dfs(match[v],seen):
                    match[v]=j
                    return True
            return False
        for j in range(n):assert dfs(j,set())
        for v,j in match.items():table[i,j]=v
    return table

def master(s,t,d):
    # GF(4) over x^2+x+1 with lambda=x.
    lam=(0,2,3,1);n=4*s+t;E=4*s
    local=square(s,t); op={}
    def mp(a,i):return a*s+i if i<s else E+(i-s)
    for a,b in product(range(4),repeat=2):
        c=a^b
        if b!=lam[a]:
            for i,j in product(range(s),repeat=2):op[mp(a,i),mp(b,j)]=mp(c,(i+j)%s)
        else:
            for (i,j),v in local.items():
                k=mp(a,i),mp(b,j)
                assert k not in op or op[k]==mp(c,v)
                op[k]=mp(c,v)
    arr={};sub={}
    for row in product(range(n),repeat=d-1):
        a=row[0]
        for b in row[1:]:a=op[a,b]
        key=row+(a,);arr[key]=1
        g=tuple(v//s for v in key)
        if max(g)>=4:continue
        v=g[0]
        for u in g[1:-1]:
            if u==lam[v]:break
            v^=u
        else:
            assert v==g[-1]
            sub.setdefault(g,{})[tuple(x%s for x in key)]=1
    assert len(sub)==4*3**(d-2)
    verify(arr,n,d,1)
    for z in sub.values():verify(z,s,d,1)

def even(d):
    return [frozenset(S) for i in range(2,d+1,2) for S in combinations(range(d),i)]
def directions(d):
    # F_8 or F_16, a_i = 2^i. Check all subset ratios used for directions.
    poly=11 if d==3 else 19
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x>=2**d:x^=poly
        return z
    Q=2**d
    sets=even(d)
    b={S:sum(2**i for i in S) for S in sets}
    for S in sets:
        for U in sets:
            c=b[S]^b[U]
            image={mul(c,x) for x in range(Q)}
            assert image==({0} if S==U else set(range(Q)))
    print("Direction equations:",d,"axes,",len(sets),"distinct nonzero subset coefficients")

def connectivity(d):
    full=set(product(range(2),repeat=d))
    T=(1,1)+(0,)*(d-2)
    left=full-{T,(0,)*d}
    q=[next(iter(left))]
    while q:
        p=q.pop()
        if p not in left:continue
        left.remove(p)
        for i in range(d):
            q.append(p[:i]+(1-p[i],)+p[i+1:])
    assert not left

if __name__=="__main__":
    for d in (3,4):
        directions(d)
        for t in range(4):master(3,t,d)
    for d in range(3,13):connectivity(d)
    print("All GF(4) remainders passed in dimensions 3 and 4. Cube connectivity passed through dimension 12.")
