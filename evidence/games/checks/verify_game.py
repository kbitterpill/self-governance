"""Standalone equilibrium verifier. No compiler imports or program semantics.
Every amount here is read from a full stage table or recomputed from it.
"""
from fractions import Fraction as R
from pathlib import Path
from itertools import product
import json,sys

if not __debug__:raise RuntimeError('Keep assertions enabled')
def solve(rows):
    """Gauss-Jordan with two payoff columns. Direct substitution checked below."""
    n=len(rows)
    a=[list(v) for v in rows]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[j],a[i]=a[i],a[j]
        a[i]=[x/a[i][i] for x in a[i]]
        for k in range(n):
            if k!=i:a[k]=[x-a[k][i]*y for x,y in zip(a[k],a[i])]
    return [tuple(row[n:]) for row in a]
def vector(x):
    r={int(k):R(v) for k,v in x.items()}
    assert min(r.values())>0 and sum(r.values())==1
    return r
def verify(game,change=False):
    d=R(game['discount']); assert 0<d<1
    grid=[[tuple(map(R,v)) for v in row] for row in game['stage']]
    n,m=len(grid),len(grid[0])
    assert all(len(row)==m for row in grid)
    assert [n,m]==list(map(len,game['roles']))
    if change:
        assert len(game['replacements_for_next_input'])==2
        for i,j,a in game['replacements_for_next_input']:
            assert R(a)!=grid[i][j][0]
            grid[i][j]=(R(a),grid[i][j][1])
    for i,j in product(range(n),range(m)):
        assert all(-10000<=(1-d)*v<=60 for v in grid[i][j])
        if i==0:assert grid[i][j][0]==0
        if j==0:assert grid[i][j][1]==0
    states=game['states']; N=len(states)
    plans=[]
    for s in states:
        p,q=vector(s['row']),vector(s['column'])
        t={int(i):j for i,j in s['regular_next_by_row'].items()}
        assert 0<=min(p)<=max(p)<n and 0<=min(q)<=max(q)<m
        assert t.keys()==p.keys() and all(0<=k<N for k in t.values())
        plans.append((p,q,t))
    default=game['unexpected']
    assert plans[default]==({0:1},{0:1},{0:default})
    def nextstate(k,i,j):
        p,q,t=plans[k]
        return t[i] if i in p and j in q else default
    eq=[]
    for k,(p,q,t) in enumerate(plans):
        row=[R(i==k) for i in range(N+2)]
        for (i,pi),(j,qj) in product(p.items(),q.items()):
            row[nextstate(k,i,j)]-=d*pi*qj
            for a in range(2):row[N+a]+=(1-d)*pi*qj*grid[i][j][a]
        eq.append(row)
    actual=solve(eq)
    assert actual==[tuple(map(R,s['value'])) for s in states]
    gains=[]
    for k,(p,q,t) in enumerate(plans):
        def choice(i,j,a):
            return (1-d)*grid[i][j][a]+d*actual[nextstate(k,i,j)][a]
        for i in range(n):
            g=sum(qj*choice(i,j,0) for j,qj in q.items())-actual[k][0]
            if i in p:assert g==0,(k,i,g)
            if g>0:gains.append((k,'row',i,g))
        for j in range(m):
            g=sum(pi*choice(i,j,1) for i,pi in p.items())-actual[k][1]
            if j in q:assert g==0,(k,j,g)
            if g>0:gains.append((k,'column',j,g))
        for i,j,_ in game['replacements_for_next_input']:
            assert i not in p or j not in q
    return actual[game['start']],gains

def main():
    data=json.loads((Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('two-people.json')).read_text())
    a,g=verify(data)
    assert a==(R(13,20),R(119,100)) and not g
    print('By direct discounting, opening values',*a,'and no profitable action after any instruction.')
    v,dev=verify(data,True)
    assert a==v and len(dev)>0
    print('Switch only the two payments. Fixed-rule values stay unchanged; profitable alternative:')
    for s,who,i,x in dev:
        print('instruction',s,'action',who,i,'gain',x)
if __name__=='__main__':main()
