"""Finite adversarial checks of The cheapest prize, independent of task_graph_check.
Run python3 -IB independent.py. Only the standard library is used.
A global forward reward sweep recomputes every decision from scratch.
No graph-building, SAT or response code is shared with the original checker.
"""
from fractions import Fraction as F
from math import lcm
from itertools import product

if not __debug__:
    raise ValueError('Use Python without -O')


def truth(formula, x):
    if type(formula) is int:
        return bool((x >> formula) & 1)
    return not any(truth(k, x) for k in formula)


def build(n, formula, b, eps):
    """Unroll the NOR tree, copy each suffix, and translate with a +1 offset."""
    a = 1 - 1 / b
    g = 1 + (b - 1) / (2*b + 2)
    N = 2 ** n
    A = F(1, 997) + max(F(4), b-1+1/a, (2*b-g)/(b-g), 8*b/eps)
    L = A*N/a**n
    edges = [()]
    level = [0]
    def link(*arcs):
        j = 1 + max(level[v] for v, price in arcs)
        level.append(j)
        edges.append(arcs)
        return len(edges)-1

    def sel(v, d):
        return link((v, 0), (0, d))

    d0, d1 = (L-2*N)/b, (L-N)/b**2
    scale = []
    while (g/b)**len(scale)/b**2 > min(1/(b+1), eps/(8*b)):
        scale.extend([d1*(g/b)**(len(scale)+1), d1*(g/b)**(len(scale)+2)])
    lo = scale[-1] if scale else d1
    def compile_nor(expr):
        if type(expr) is int:
            remaining = L
            v = 0
            for j in range(n - 1, expr - 1, -1):
                w = 1 << j
                direct = remaining/b - a*w
                detour = link((v, direct+w))
                remaining -= direct
                if j > expr:
                    v = link((detour, 0), (v, direct))
            v = sel(sel(detour, d0), d1)
            for price in scale:
                v = sel(v, price)
        else:
            children = [compile_nor(k) for k in expr]
            assert len(children) in [1,2]
            u = children[0] if len(children)==1 else link(*[(k,0) for k in children])
            v = link((sel(u, g*lo/b), (1-g/b)*lo))
        return v

    s = compile_nor(formula)
    K = 1
    while a**K > eps/(8*b):
        K += 1
    slack = min((g-1)*lo/(2*K), eps*L/(8*K))
    for i in range(1, K+1):
        price = a**(i-1)*(L-lo)/b
        C = L - a**i*(L-lo)
        D = b*C + (g-b)*lo - i*slack
        k = 1
        while D/(1-a**k) >= D+slack:
            k += 1
        walk = 0
        per = D/(1-a**k)
        for _ in range(k):
            walk = link((walk, per/b))
            per *= a
        s = link((walk,0), (s,price))
    assert s==len(edges)-1 and D+1 > (b-eps)*(L+N+1)
    # Count the original postorder separator. Include the sink in the count.
    left = [0]*len(edges)
    for row in edges:
        for v,c in row:
            left[v] += 1
    boundary=set()
    for vertex, row in enumerate(edges):
        for v,price in row:
            left[v] -= 1
            if not left[v]:
                boundary.remove(v)
        if left[vertex]:
            boundary.add(vertex)
        assert len(boundary) <= 5
    # Insert padding in reverse topological order and translate in rational units.
    lookup = {0:0}
    new = [()]
    def pad(child,rank):
        node = lookup[child]
        for place in range(level[child], rank-1):
            new.append(((node, a**place/b),))
            node=len(new)-1
        return node
    for j in range(1, len(edges)):
        row = tuple((pad(v,level[j]), w + a**(level[j]-1)/b) for v,w in edges[j])
        assert 1 <= len(row) <= 2
        new.append(row)
        lookup[j] = len(new)-1
    M = lcm(2, L.denominator, *(w.denominator for row in new for _,w in row))
    assert ((L+1)*M).denominator == 1
    assert ((D+1)*M).denominator == 1
    assert all(w>0 and (w*M).denominator==1 for row in new for _,w in row)
    graph = [[(child,int(w*M)) for child,w in row] for row in new]
    heights = [0]
    for row in graph[1:]:
        assert len(set(heights[v]+1 for v,w in row)) == 1
        heights.append(1+heights[row[0][0]])
    return graph, M, int((L+1)*M), int((D+1)*M)


def trial(graph, b, r, accept_at_equality=True):
    """Scores and r are in 1/q units. Costs are in integer units."""
    p,q = b.numerator,b.denominator
    cost = [0]
    change = None
    ties = 0
    for row in graph[1:]:
        target, chosen, unique = None, None, True
        for j,w in row:
            nxt = cost[j]
            if nxt is None:
                continue
            score = p*w + q*nxt
            if target is None or score<target:
                target = score
                chosen = w+nxt
            elif target == score:
                unique = False
                assert w+nxt == chosen, 'tie changes a continuation cost'
        if target is None:
            cost.append(None)
        elif target < r or (target == r and accept_at_equality):
            cost.append(chosen)
            ties += int(not unique)
        else:
            cost.append(None)
            if change is None or target<change:
                change = target
    return cost, change, ties


def check(n, formula, b, eps):
    graph, unit, baseline, loss = build(n, formula, b, eps)
    q = b.denominator
    right = (baseline+2**n*unit)*q
    assert loss*q > right
    r, pieces, ties, first, firstint = 0,0,0,None,None
    weight, grid_count = 0,0
    previous_cost = None
    while True:
        cost, nr, count = trial(graph,b,r)
        ties += count
        pieces += 1
        if r:
            assert trial(graph,b,r,False)[0] == previous_cost
        previous_cost = cost
        end = nr if nr is not None else max(loss*q+1,r+q+1)
        assert end>r
        works = cost[-1] is not None
        if works:
            if first is None:
                first=r
            if firstint is None and (r+q-1)//q*q < end:
                firstint = (r+q-1)//q
        if r<baseline*q:
            assert not works
        # Check every nonempty intersection with each assignment interval.
        for x in range(2**n):
            l = max(r,(baseline+x*unit)*q)
            h = min(end, (baseline+(x+1)*unit)*q)
            if l<h:
                assert works == truth(formula,x)
                if works:
                    weight += h-l
                    grid_count += (h+q-1)//q - (l+q-1)//q
        if end>right and r<loss*q:
            assert works == truth(formula,2**n-1)
        if nr is None:
            assert works
            break
        r = nr
    winners = [x for x in range(2**n) if truth(formula,x)]
    assert weight == len(winners)*unit*q and grid_count == len(winners)*unit
    if winners:
        assert first == (baseline+winners[0]*unit)*q == firstint*q
    else:
        assert first >= loss*q and firstint>=loss
    shortest = [0]
    for row in graph[1:]:
        shortest.append(min(shortest[v]+w for v,w in row))
    U = shortest[-1]*b.numerator
    assert first is not None and firstint is not None
    assert U>=first>=shortest[-1]*q
    assert trial(graph,b,U)[0][-1] is not None
    assert trial(graph,b,(U+q-1)//q*q)[0][-1] is not None
    assert (U+q-1)//q <= b*firstint
    return len(graph),pieces,ties


def run():
    # Repetitions, complementary copies, alternating assignments, and saturation.
    formulas = [(1,0), (1,(0,)), (1,(0, (0,))),
                (2,((0,), (1,))), (2,(0,1)), (2,((0,1),((0,),(1,)))),
                (3,((0, (1,)), ((1,), (2,)))),
                (3,(((0,),(1,)), ((2,),0))),
                (3,(((0,(0,)),),2))]
    for b,eps in [(F(12,11),F(1,12)), (F(29,17),F(1,32)),
                  (F(2),F(1,1000)), (F(13,3),F(10,3)-F(1,100)),
                  (F(9),F(4))]:
        vals=[check(n,formula,b,eps) for n,formula in formulas]
        print(f'b={b}, eps={eps}, largest graph={max(x[0] for x in vals)}, '
              f'reward intervals={sum(x[1] for x in vals)}, '
              f'continuing action ties={sum(x[2] for x in vals)}')
    # At b=2 and R=12, the middle self sees a tie at 10, actual 6 vs 7.
    # The earlier self sees 12 vs 13. This is outside the constructed instances.
    assert 2*4+2 == 2*3+4 == 10
    assert 2*3+4+2 <= 12 < 2*3+3+4
    for p,q in ((2,1),(3,2),(17,13)):
        b = F(p,q)
        # Exhaust positive 2-layer forks with 2 competing paths.
        for u,v,w,z in product(range(1,8),repeat=4):
            shortest=min(u+v,w+z)
            cap=(p*shortest+q-1)//q
            def feasible(reward):
                return min((p*a+q*c for a,c in ((u,v),(w,z))
                            if p*c<=q*reward),default=10**6) <= q*reward
            assert feasible(cap)
            assert cap <= b*next(r for r in range(cap+1) if feasible(r))
    print('Independent checks passed.')

if __name__=='__main__':
    run()
