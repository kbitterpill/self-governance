"""Build the full square basis for several diagonal sweeps and check its circuit.

The finite binary blocks below have large entries in their inverses. They need
not be extremal. The asymptotic theorem uses Alon and Vu for that purpose.
"""
from fractions import Fraction as Q
from check_switches import cycle, switch, circuit, verify_cycle

if not __debug__:
    raise RuntimeError("Run without -O")

def sweep(m,r,L):
    assert 8<=L<=min(m,r)
    z={}
    system=[]
    def fix(e,v):
        assert e not in z
        z[e]=v
        system.append(switch(e[0],0,e[1],0))
    last=(1,r-3)
    fix(last,1)
    for i in range(1,m):
        for j in range(1,r):
            if i==m-1 or j>=r-2: fix((i,j),0)
    def evaluate(q):
        return sum(v*z[i,j] for (i,j),v in q.items() if i and j)
    lower=Q(1)
    nblocks=0
    for t in range(1-(r-3)+1,m-2):
        cells=[]
        for j in range(1,r-2):
            i=j+t
            if not 1<=i<=m-2:continue
            if i==last[0] or j==last[1]:fix((i,j),0)
            else:cells.append((i,j))
        left=(len(cells)+L-4)//(L-3)
        while left:
            b=len(cells)//left
            active,cells=cells[:b],cells[b:]
            assert 1<=b<=L-3
            left-=1
            nblocks+=1
            def eq(k,opt=None):
                # Invertible upper triangular binary matrix. In row k
                # keep k and all larger indices of opposite parity.
                positive=[active[k]]+active[k+1::2]
                if opt is not None:
                    a,c=last
                    positive=([e for e in positive if e[1]<c]+
                              [(m-1,r-2),(a,c if opt else r-1)]+
                              [e for e in positive if e[1]>c])
                q=cycle(positive+[(0,0)])
                assert len(q)<=2*L
                for u,e in enumerate(active):
                    assert q.get(e,0)==int(u==k or (u>k and (u-k)%2))
                assert all(e in z or e in active for e in q if all(e))
                return q
            i,j=last
            choices=[]
            for opt in (True,False):
                rows=[eq(k,opt if k==b-1 else None) for k in range(b)]
                for k in reversed(range(b)):
                    u=active[k]
                    z[u]=0
                    z[u]=-evaluate(rows[k])
                assert all(evaluate(q)==0 for q in rows)
                choices.append((z[active[0]],rows,[z.pop(e) for e in active]))
            diff=choices[0][0]-choices[1][0]
            x=[0]*b
            x[-1]=1
            for k in reversed(range(b-1)):x[k]=-sum(x[k+1::2])
            assert diff==-z[last]*x[0]
            lower*=Q(abs(x[0]),2)
            best,selected,vals=max(choices,key=lambda s:abs(s[0]))
            assert abs(best)>=lower
            system+=selected
            z.update(zip(active,vals))
            last=active[0]
    assert len(system)==len(z)==(m-1)*(r-1)
    assert [evaluate(q) for q in system]==[1]+[0]*(len(system)-1)
    system.append(switch(last[0],0,last[1],0))
    for q in system: verify_cycle(q)
    co=circuit(system)
    assert abs(co.get(0,0))==abs(z[last])>=lower
    print("Sweep",m,r,L,"batches",nblocks,"final magnitude",abs(z[last]))

if __name__=="__main__":
    for case in ((11,9,8),(16,18,12),(19,22,19),(14,34,10)):
        sweep(*case)
