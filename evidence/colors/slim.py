"""Verify the slim construction of the three-color paper using exact rational arithmetic.

Run python3 -B slim.py. Input literals are signed positive integers.
A negative index -k denotes the complement 1-x_k.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import pairwise
from math import lcm


def require(condition):
    if not condition:
        raise AssertionError("verification failed")


def rank(columns):
    """Sparse column elimination over the rationals."""
    pivots = {}
    for col in columns:
        vec = {j: F(x) for j, x in col.items() if x}
        while vec:
            p = min(vec)
            val = vec[p]
            if p not in pivots:
                pivots[p] = {j: x / val for j, x in vec.items()}
                break
            for j, x in pivots[p].items():
                t = vec.get(j, 0) - x * val
                if t:
                    vec[j] = t
                else:
                    vec.pop(j, None)
    return len(pivots)


cyclic = ((1, 2), (2, 3), (3, 1))


def prepare(v, equations):
    """Return a palette bipartite graph and an affine assignment by signed literals."""
    side = []
    palette = []
    allowed = {}

    def node(s, colors=(1, 2, 3)):
        side.append(s)
        palette.append(set(colors))
        return len(side) - 1

    def edge(i, j, forms):
        if side[i]:
            i, j = j, i
        require(side[i] == 0 and side[j] == 1 and (i, j) not in allowed)
        require(set(forms) == palette[i] & palette[j])
        allowed[i, j] = forms

    def wire(i, j, t, x):
        """The normalized value on the first port equals literal x."""
        source = x if side[i] == 0 else -x
        a, b = cyclic[t]
        chain = [i, node(1 - side[i], (a, b))]
        if side[i] != side[j]:
            chain.append(node(side[i], (a, b)))
        chain.append(j)
        for u, w in pairwise(chain):
            edge(u, w, {a: source, b: -source})
            source = -source
        normalized = -source if side[j] == 0 else source
        require(normalized == -x)

    ports = defaultdict(list)
    for x, y, z in equations:
        require(all(1 <= abs(k) <= v for k in (x, y, z)))
        pairs = []
        for s in [0, 1]:
            u = node(s)
            w = node(1 - s)
            edge(u, w, {1: z, 2: x, 3: y})
            pairs.append([(u, 0, x), (u, 2, -y), (w, 0, -z), (w, 1, y)])
        for left, right in zip(*pairs):
            a, t, lit = left
            b, t0, lit0 = right
            require(t == t0 and lit == lit0 and side[a] != side[b])
            if side[a]:
                a, b = b, a
            # normalized at a equals lit and at b equals its complement
            if lit < 0:
                a, b = b, a
            ports[abs(lit)].append((a, b, t))
    for x in range(1, v + 1):
        pos = node(0)
        neg = node(0)
        network = [[(pos, neg)] for t in cyclic]
        for a, b, t in ports[x]:
            plus = node(0)
            minus = node(0)
            wire(plus, b, t, x)
            wire(minus, a, t, -x)
            q, r = (t + 1) % 3, (t + 2) % 3
            network[r].append((plus, minus))
            i, j = network[q].pop()
            network[q].extend([(i, minus), (plus, j)])
        for t, links in enumerate(network):
            for i, j in links:
                wire(i, j, t, x)
    require(len(side) <= 8 * v + 44 * len(equations))
    return side, palette, allowed


def test(assignment, equations, name):
    v = len(assignment)

    def value(x):
        val = assignment[abs(x) - 1]
        return val if x > 0 else 1 - val

    A = []
    for terms in equations:
        require(len(terms) == 3 and sum(map(value, terms)) == 1)
        row = Counter()
        for k in terms:
            row[abs(k)] += 1 if k > 0 else -1
        A.append(row)
    dim = v - rank(A)
    side, palette, graph = prepare(v, equations)
    all_lines = {(i, c) for i, colors in enumerate(palette) for c in colors}
    all_lines |= {(i, j, 0) for i, j in graph}
    incidence = defaultdict(set)
    vals = []
    signed = defaultdict(list)
    columns = []
    deg = Counter()
    for i, j in graph:
        deg[i] += 1
        deg[j] += 1
        for c in sorted(palette[i] & palette[j]):
            index = len(vals)
            x = graph[i, j][c]
            signed[x].append(index)
            vals.append(value(x))
            lines = [(i, c), (j, c), (i, j, 0)]
            columns.append({u: 1 for u in lines})
            for u in lines:
                incidence[u].add(index)
    require(set(incidence) == all_lines)
    require(all(deg[i] == len(colors) for i, colors in enumerate(palette)))
    require(
        all(
            len(ids) <= 3 and sum(vals[i] for i in ids) == 1
            for ids in incidence.values()
        )
    )
    require(all(0 <= x <= 1 for x in vals))
    # Reconstruct the affine system from all triangles, independently of the proposed values.
    require(len(columns) - rank(columns) == dim)
    projection = {signed[x][0]: x for x in range(1, v + 1)}
    require(len(projection) == v)
    for j, x in projection.items():
        columns[j][(-1, x)] = 1
    require(rank(columns) == len(columns))
    den = lcm(*(x.denominator for x in assignment))
    require(lcm(*(x.denominator for x in vals)) == den)
    print(
        f"{name}: 3 x {side.count(0)} x {side.count(1)}, {len(vals)} triangles, rank {len(vals) - dim}, nullity {dim}, point denominator {den}",
        flush=True,
    )


def prescribed(p, q):
    bits = q.bit_length()
    values = [F(1, q), F(0)]
    equations = [(2, -2, 2)]

    def var(x):
        values.append(F(x, q))
        return len(values)

    for n in (p, q):
        prev = 2
        prefix = 0
        for b in f"{n:0{bits}b}":
            z = var(2 * prefix)
            equations.append((prev, prev, -z))
            prefix = prefix * 2 + int(b)
            prev = var(prefix)
            equations.append((z, 1 if b == "1" else 2, -prev))
        require(values[prev - 1] == F(n, q))
    equations.append((prev, 2, 2))
    test(values, equations, f"{p}/{q}")


if __name__ == "__main__":
    test([F(1, 7)], [], "free interval")
    test([F(1, 2), F(1, 3), F(1, 6)], [(1, 2, 3)], "simplex")
    test([F(1, 3)], [(1, 1, 1)], "repeated literal")
    test([F(0), F(1), F(1, 4)], [(1, -1, 1), (-2, 1, 2), (1, 3, -3)], "forced zero")
    test(
        [F(1, 5), F(3, 5), F(2, 5), F(2, 5)],
        [(1, 1, 2), (-2, 3, 1), (-4, 1, 1)],
        "signed",
    )
    for p, q in [(3, 7), (21, 55), (159, 317)]:
        prescribed(p, q)
