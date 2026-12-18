"""Build the manuscript's tristochastic anchors in integer units of 1/q.
All integral exterior entries are individually forced. We rank the nonintegral core.
"""
from collections import defaultdict
from itertools import product
from check_cube import rankmod,verify
if not __debug__: raise RuntimeError("Run with ordinary checks enabled")

def core(p,q):
    assert 0<p<q
    # Equation literals are (variable, complemented).
    eq=[[(i,False) for i in range(q)]]+[[(i,False),(i+1,True)] for i in range(q-1)]
    val=[1]*q
    if p>1:
        eq.append([(i,False) for i in range(p)]+[(q,True)])
        val.append(p)
    # Split every occurrence of every variable, including equalities.
    system=[[] for _ in eq]
    nxt=0; values=[]; target=None
    for i,u in enumerate(val):
        copies=[]
        for j,e in enumerate(eq):
            for z,c in e:
                if z!=i:continue
                system[j].append((nxt,c)); copies.append(nxt); values.append(u)
                if u==p:target=nxt
                nxt+=1
        system.extend([[(a,False),(b,True)] for a,b in zip(copies,copies[1:])])
    pts=0
    def fresh():
        nonlocal pts
        pts+=1
        return (pts-1,pts-1)
    boxes=[]
    def box(x,y,z):
        assert x[0]!=y[0] and x[1]!=y[1]
        a,b=x;c,d=y
        B={(a,b):z,(a,d):q-z,(c,b):q-z,(c,d):z}
        boxes.append(B)
        return B
    for u in values:box(fresh(),fresh(),u)
    anchor=next(iter(boxes[target]))+(target,)
    free=[list(B) for B in boxes]
    for eqn in system:
        end=fresh()
        for v,c in eqn:
            P=free[v].pop()
            assert free[v]
            w=boxes[v][P]; needed=q-values[v] if c else values[v]
            U,V=fresh(),fresh()
            box(P,U,q-w)
            mid=box(U,V,w)
            start_negative=list(boxes[v]).index(P) in (1,2)
            R=V if start_negative!=c else (U[0],V[1])
            final=box(R,end,q-mid[R])
            assert final[end]==needed
    layers=defaultdict(list)
    for j,B in enumerate(boxes):
        for p0,w in B.items():layers[p0].append((j,w))
    assert all(any(len(layers[p0])==1 for p0 in B) for B in boxes)
    assert all(len(pairs)==1 or sum(w for j,w in pairs)==q for pairs in layers.values())
    t={}
    def put(r,c,z,w):
        assert (r,c,z) not in t and 0<w<=q
        t[r,c,z]=w
    ri={}; ci={}
    for j,B in enumerate(boxes):
        for (a,b),w in B.items():
            put(a,b,j,w)
            ri.setdefault((j,b),pts+len(ri))
            ci.setdefault((j,a),pts+len(ci))
    for l,((a,b),pairs) in enumerate(layers.items(),start=len(boxes)):
        if len(pairs)==1:put(a,b,l,q-pairs[0][1])
        for j,w in pairs:
            r=ri[j,b]; c=ci[j,a]
            put(r,b,l,w);put(a,c,l,w);put(r,c,l,q-w)
            put(r,c,len(boxes)+len(layers)+j,w)
    occupied=[set() for _ in range(3)]
    for i in range(3):
        sums=defaultdict(int)
        for row,w in t.items():sums[row[:i]+row[i+1:]]+=w
        assert set(sums.values())=={q}
        occupied[i]=set(sums)
    assert t[anchor]==p
    assert rankmod(t)==len(t)
    return t,occupied,1+max(max(r) for r in t)

if __name__=="__main__":
    for p,q in ((1,2),(1,3),(1,4),(2,4),(2,5),(6,7),(5,11)):
        t,L,b=core(p,q)
        if p==1:assert set(t.values())=={1,q-1}
        assert set(t.values())<={1,q-1,p,q-p}
        print("Anchor",f"{p}/{q}","zero/one line totals, full rank",len(t),"order before exterior",b)
