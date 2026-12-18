"""Independently reconstruct the two-table examples and a full routed circuit.

Use only exact integer/rational arithmetic. This tests the finite mechanisms and
does not prove the asymptotic induced-matching estimate or the transfer theorem.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Use Python without -O")

def figure_one():
    rows=[(1,0,1,0),(1,0,1,0),(0,1,2,0),(0,2,1,0),(2,1,1,2),
          (3,1,1,0),(2,3,2,0),(4,0,2,0),(4,3,1,2),(0,4,1,0)]
    feasible=[]
    for bits in product((0,1),repeat=10):
        counts=[[0]*3 for i in range(5)]
        for (a,b,u,v),bit in zip(rows,bits):
            if bit: a,b=b,a
            counts[a][u]+=1
            counts[b][v]+=1
        if counts==[[3,2,1],[2,2,1],[1,1,1],[1,1,1],[1,1,1]]:
            feasible.append(bits)
    assert feasible==[(0,)*10,(1,)*10]
    print("Figure 1: exactly two completions of 1024 matchings.")

def cycle(positive):
    assert len(positive)>=2
    a,b=zip(*positive)
    assert len(set(a))==len(set(b))==len(positive)
    v={p:1 for p in positive}
    v.update({p:-1 for p in zip(a,b[1:]+b[:1])})
    return v

def switch(a,b,u,v):
    return cycle([(a,u),(b,v)])

def verify_cycle(q,graph=None):
    assert all(abs(w)==1 for w in q.values())
    rows={a for a,b in q}
    cols={b for a,b in q}
    assert len(rows)==len(cols)==len(q)//2
    if graph is not None:
        assert {e for e in product(rows,cols) if e in graph}==set(q)
    for w in (1,-1):
        assert {a for (a,b),v in q.items() if v==w}==rows
        assert {b for (a,b),v in q.items() if v==w}==cols
    # Test connectedness of the signed cycle.
    right={a:b for (a,b),v in q.items() if v==1}
    left={b:a for (a,b),v in q.items() if v==-1}
    seen=set()
    a=next(iter(right))
    while a not in seen:
        seen.add(a)
        a=left[right[a]]
    assert seen==rows

def circuit(system):
    """Find the dependence directly on full signed edge vectors, roots included."""
    piv={}
    for j,q in enumerate(system):
        v=dict(q)
        tag={j:Q(1)}
        while v:
            i=max(v)
            d=Q(v[i])
            if i not in piv:
                piv[i]=tuple({a:c/d for a,c in w.items()} for w in (v,tag))
                break
            for w,b in zip((v,tag),piv[i]):
                for a,x in b.items():
                    u=w.get(a,0)-x*d
                    if u: w[a]=u
                    else: w.pop(a,None)
        assert bool(v)==(j<len(system)-1)
    scale=lcm(*(x.denominator for x in tag.values()))
    coeff={a:int(c*scale) for a,c in tag.items()}
    assert gcd(*coeff.values())==1
    total=Counter()
    for a,c in coeff.items():
        for e,sgn in system[a].items(): total[e]+=sgn*c
    assert not any(total.values())
    return coeff

def test_doubling(q,pairs):
    k=3*q+1
    order=list(range(1,k+1))
    rows=[]
    for j in range(pairs):
        x=2*j+1
        y=x+1
        a=order[0]
        rows.append(switch(a,0,x,x-2 if j else 0))
        rows.append(switch(a,0,y,0))
        for i in range(q):
            a,b,c,d=order[3*i:3*i+4]
            rows.extend((switch(b,0,x,0),switch(b,a,x,y),
                         switch(c,a,x,0),switch(c,b,y,0),
                         switch(d,0,y,0),switch(d,c,x,y)))
        order.reverse()
    rows.append(switch(d,0,x,0))
    for r in rows: verify_cycle(r)
    co=circuit(rows)
    assert len(rows)==2*pairs*k+1 and abs(co[0])==2**(q*pairs)
    print("Doubling",k+1,"rows",2*pairs+1,"columns, indispensable layers",sum(map(abs,co.values())))

class Network:
    def __init__(self,n,root=None):
        self.n=n
        if root is None:
            self.side={}
            self.adj={}
            root=self
        self.left=[root.node(0) for _ in range(n)]
        self.right=[root.node(1) for _ in range(n)]
        if n==1:
            root.join(self.left[0],self.right[0])
        else:
            assert n%2==0
            self.parts=[Network(n//2,root) for _ in range(2)]
            for p in self.parts:
                for i in range(n):
                    root.join(self.left[i],p.left[i//2])
                    root.join(p.right[i//2],self.right[i])

    def node(self,side):
        a=1+len(self.side)
        self.side[a]=side
        self.adj[a]=set()
        return a

    def join(self,x,y):
        self.adj[x].add(y)
        self.adj[y].add(x)

    def route(self,perm):
        assert sorted(perm)==list(range(self.n))
        if self.n==1:
            return [[self.left[0],self.right[0]]]
        colors={}
        inv={j:i for i,j in enumerate(perm)}
        for j in range(self.n):
            if j in colors: continue
            q=[(j,0)]
            while q:
                a,c=q.pop()
                if a in colors:
                    assert colors[a]==c
                    continue
                colors[a]=c
                q.extend(((a^1,c^1),(inv[perm[a]^1],c^1)))
        paths=[None]*self.n
        for c in range(2):
            active=[i for i in range(self.n) if colors[i]==c]
            part=self.parts[c].route([perm[i]//2 for i in active])
            for i in active:
                paths[i]=[self.left[i]]+part[i//2]+[self.right[perm[i]]]
        return paths

def test_routing(net):
    count=0
    for p in permutations(range(net.n)):
        paths=net.route(p)
        for i,path in enumerate(paths):
            assert path[0]==net.left[i] and path[-1]==net.right[p[i]]
            assert all(b in net.adj[a] for a,b in zip(path,path[1:]))
        seq=sum(paths,[])
        assert len(set(seq))==len(seq)
        count+=1
    print("Disjoint routings verified",count,"of",net.n,"terminals.")


def routed_example(net):
    edges=set()
    def join(x,y):
        assert net.side[x]!=net.side[y]
        edges.add((x,y) if net.side[x]==0 else (y,x))
    parts={}
    old=[(a,b) for a in net.adj for b in net.adj[a] if a<b]
    for i,j in old:
        sub=[net.node(1-net.side[i])]
        if net.side[i]!=net.side[j]: sub.append(net.node(net.side[i]))
        parts[i,j]=sub
        parts[j,i]=sub[::-1]
        path=[i]+sub+[j]
        for x,y in zip(path,path[1:]): join(x,y)
    color={}
    def terminal(s,c):
        z=net.node(s)
        color[z]=c
        join(z,(net.left if s==1 else net.right)[c])
        return z
    row=[[terminal(0,i) for i in range(4)] for a in range(2)]
    col=[[terminal(1,i) for i in range(4)] for a in range(2)]
    groups=[[(rr[j],cc[(j+t)%4]) for j in range(4)]
            for t,(rr,cc) in enumerate(product(row,col))]
    markers=[(terminal(0,4),terminal(1,4)) for _ in range(3)]
    def tocycle(selection):
        demand={color[e[1]]:color[f[0]] for e,f in zip(selection,selection[1:]+selection[:1])}
        unused=sorted(set(range(net.n))-set(demand.values()))
        paths=net.route([demand[i] if i in demand else unused.pop() for i in range(net.n)])
        # Walk in actual direction round the cycle.
        trail=[]
        for i,j in selection:
            path=paths[color[j]]
            trail+=[i,j,path[0]]
            for a,b in zip(path,path[1:]):
                trail+=parts[a,b]+[b]
        assert len(set(trail))==len(trail)
        signs={}
        for i,(x,y) in enumerate(zip(trail,trail[1:]+trail[:1])):
            assert net.side[x]==i%2 and net.side[y]!=i%2
            if i%2==0: signs[x,y]=1
            else: signs[y,x]=-1
        assert all(signs[p]==1 for p in selection)
        return signs
    system=[switch(a,0,b,0) for a,b in sorted(edges)]
    for t,group in enumerate(groups):
        edges.update(group)
        if t:
            a,b=markers[t-1]
            i,j=groups[t-1][0]
            c=net.node(1)
            edges.update({(i,c),(a,c),(a,b)})
            system+= [switch(i,0,j,c),switch(i,a,c,0),switch(a,0,c,b)]
        for p,U in enumerate(((0,1,2),(1,3),(2,3),(3,))):
            if p==3 and t==0: first=len(system)
            selection=[group[x] for x in U]
            if t and p==3:selection.append(markers[t-1])
            system.append(tocycle(selection))
    i,j=groups[-1][0]
    system.append(switch(i,0,j,0))
    assert len(system)==len(edges)+1
    G=edges|{(i,0) for i,j in edges}|{(0,j) for i,j in edges}|{(0,0)}
    for q in system: verify_cycle(q,G)
    co=circuit(system)
    assert abs(co[first])==2**len(groups)
    print("Full network",len(edges),"nonroot coordinates, source",co[first],"indispensable layers",sum(map(abs,co.values())))

if __name__=='__main__':
    figure_one()
    for q,pairs in ((1,1),(2,3),(5,7)):
        test_doubling(q,pairs)
    net=Network(8)
    test_routing(net)
    routed_example(net)
