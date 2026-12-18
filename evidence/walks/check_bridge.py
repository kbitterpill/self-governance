"""Structural checks of the sign proof, plus direct memory counts and first-hit chains.

Uses tuple-valued points for word enumeration, integer data for diagram incidences,
and a separate visit-time map for first hits.  Only the Python standard library.
"""
from collections import Counter,defaultdict

def cycle_check(r):
    path=[('f',j) for j in range(1,r)]
    extra=[('a',1),('b',r-1)]
    diag=[('g',j) for j in range(1,r-1)]
    edges={k:(j-1,j+(kind=='g')) for k in path+extra+diag for kind,j in [k]}
    adj=lambda j: ('f',j)
    g=lambda j: ('g',j)
    a,b=extra
    valid=[{a,adj(1)},{b,adj(r-1)}]+[{g(j),adj(j),adj(j+1)} for j in range(1,r-1)]
    def options(e):
        kind,j=e
        if r==2:
            return [{e,h} for h in edges if h!=e]
        if kind=='g':
            u={a} if j==1 else {adj(j-1),g(j-1)}
            v={b} if j==r-2 else {adj(j+2),g(j+1)}
            return [{e,adj(j),adj(j+1)}, {e}|u|v]
        if j==1:return [{adj(1),a},{e,g(1),adj(2)}]
        if j==r-1:return [{adj(r-1),b},{e,g(j-1),adj(j-1)}]
        return [{e,g(j-1),adj(j-1)},{e,g(j),adj(j+1)}]
    for marked in edges:
        A,B=options(marked)
        assert A&B=={marked} and (A in valid or B in valid)
        for S in (A,B):
            degree=Counter(i for e in S for i in edges[e])
            assert 2<=len(S)<=5 and all(v==2 for v in degree.values())
            lo,hi=min(degree),max(degree)
            assert set(degree)==set(range(lo,hi+1))
            assert all(g(i) in S for i in range(lo+1,hi))
            rest=set(edges)-S
            ears=[]
            def add(u,v):
                E={u,v}
                assert E<=rest and len(E)==2
                rest.difference_update(E)
                ends=set(edges[u])^set(edges[v])
                assert len(ends)==2 and max(ends)-min(ends)==1
                ears.append(E)
            while lo>0:
                add(adj(lo),g(lo))
                lo-=1
            while hi<r-1:
                add(adj(hi+1),g(hi))
                hi+=1
            for h in rest:
                i,j=edges[h];assert j-i==1
                ears.append({h})
            assert len(ears)==r-1
            assert all(any(e[0]!='g' for e in E) for E in ears)

def exact(d,M,n):
    q=2*d
    # The base exceeds twice every possible coordinate displacement.
    ds=[sign*pow(2*n+3,i) for i in range(d) for sign in (1,-1)]
    words=[1]+[0]*n
    history=[0,1]
    polygon=0
    def legal():
        nonlocal polygon
        j=len(history)
        words[j-1]+=q
        if j==n+1: return
        for e in ds:
            p=history[-1]+e
            if j==M and p==0:polygon+=q
            if p in history[max(0,j-M):]:continue
            history.append(p)
            legal()
            history.pop()
    legal()
    coeff=[0]+[words[j] for j in range(1,n+1)]
    for j in range(1,n+1):
        coeff[j]-=sum(coeff[i]*words[j-i] for i in range(1,j))
    hit_counts=Counter()
    special=Counter()
    def append(prev,base,r,lens,backs):
        rem=min(M-1,n-base)
        distance={v:i for i,v in enumerate(reversed(prev)) if i}
        outgoing=[prev[-1]]
        used={prev[-1]}
        def walk():
            j=len(outgoing)
            if j>rem:return
            for step in ds:
                p=outgoing[-1]+step
                if p in used:continue
                backward=distance.get(p,M+1)
                outgoing.append(p)
                if j+backward<=M:
                    total=base+j
                    hit_counts[total,r]+=q
                    if r==2 and total==M+1:
                        a,b,c=1+lens[0]-backward,backward,j
                        if sorted((a,b,c))==[1,1,M-1]:
                            special['r2', (a,b,c).index(M-1)]+=q
                    if r==3 and total==M+2:
                        a,b=1+lens[0]-backs[1],backs[1]
                        g,c,l=lens[1]-backward,backward,j
                        arcs=(a,b,c,l)
                        if g==0 and sorted(arcs)==[1,1,1,M-1]:
                            special['r3',arcs.index(M-1)]+=q
                        if g==M-2 and arcs==(1,1,1,1):
                            special['r3',4]+=q
                    if total<n:
                        append(outgoing,total,r+1,lens+[j],backs+[backward])
                elif j<rem:
                    used.add(p)
                    walk()
                    used.remove(p)
                outgoing.pop()
        walk()
    append([0,1],1,1,[],[])
    for j in range(2,n+1):
        assert coeff[j]==sum((-1)**r*hit_counts[j,r] for r in range(1,j)),(d,M,j)
    assert coeff[2]==-q and coeff[3]==q
    assert all((-1)**(j+1)*coeff[j]>0 for j in range(2,M+2))
    assert hit_counts[M,1]==polygon
    if M>=4:
        for i in range(3):assert special['r2',i]==polygon
        for i in range(5):assert special['r3',i]==polygon
    print("d=%d M=%d, p_M=%d, memory inverse last coefficients %s"%(d,M,polygon,coeff[M:]))
if __name__=='__main__':
    for r in range(2,101):cycle_check(r)
    print('Alternate-cycle incidences and nonzero-endpoint ears verified for 2 <= r <= 100')
    for d,M in [(2,2),(2,4),(2,6),(2,8),(2,10),(3,4),(3,6)]:
        exact(d,M,M+3)
