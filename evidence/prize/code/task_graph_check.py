"""Exact finite checks for The cheapest prize.

Run with python3 -I -B task_graph_check.py. No dependencies. Build actual
integer-cost DAGs and evaluate their whole reward response by backward
induction. Every comparison is exact. No sampling of rewards.
"""
from bisect import bisect_right
from fractions import Fraction as F
from math import lcm
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("This certificate requires assertions. Run without -O.")


class Circuit:
    """Input wires 0 to n-1, followed by one wire per NOR gate."""
    def __init__(self, n):
        self.n = n
        self.gates = []

    def nor(self, *inputs):
        j = self.n + len(self.gates)
        assert 1 <= len(inputs) <= 2 and all(0 <= i < j for i in inputs)
        self.gates.append(inputs)
        return j

    def evaluate(self, x):
        bits = [bool(x & (1 << i)) for i in range(self.n)]
        for inputs in self.gates:
            bits.append(not any(bits[i] for i in inputs))
        return bits


def truth_table(n, mask):
    """A disjunctive normal form, compiled to NOR. Mask bit x is f(x)."""
    cir = Circuit(n)
    negations = [cir.nor(i) for i in range(n)]
    answer = cir.nor(0, negations[0])
    for x in range(1 << n):
        if not mask & (1 << x):
            continue
        term = 0 if x & 1 else negations[0]
        for i in range(1, n):
            term = cir.nor(cir.nor(term), negations[i] if x & (1 << i) else i)
        answer = cir.nor(cir.nor(answer, term))
    assert all(cir.evaluate(x)[-1] == bool(mask & (1 << x))
               for x in range(1 << n))
    return cir


def parity(n):
    """An example with shared intermediate signals and exponential alternation."""
    cir, v = Circuit(n), 0
    for i in range(1, n):
        z = cir.nor(v, i)
        v = cir.nor(cir.nor(cir.nor(v, z), cir.nor(i, z)))
    assert all(cir.evaluate(x)[-1] == bool(x.bit_count() % 2)
               for x in range(1 << n))
    return cir


class Graph:
    """Vertex labels are reverse topological. Vertex zero is the goal."""
    def __init__(self, circuit, b, eps):
        assert 1 < b and 0 < eps < b-1
        self.nodes = [()]
        self.circuit = circuit
        self.b, self.eps = b, eps
        n = circuit.n
        alpha = (b-1)/b
        gamma = 1+(b-1)/(2*(b+1))
        assert 1 < gamma < 2*b/(b+1) and gamma**2 < b
        delta = 1 << n
        A = 1 + max(4, b-1+b/(b-1), (2*b-gamma)/(b-gamma), 8*b/eps)
        L = A*delta/alpha**n
        self.L = L
        self.gamma = gamma

        # Reverse the binary ladder.
        self.raw = [None]*n
        self.diamonds = {}
        B, v = F(0), 0
        for j in reversed(range(n)):
            w = 1 << j
            a = (L-B-(b-1)*w)/b
            assert (b-1)*a > delta
            u = self.add((a+w, v))
            v = self.add((a, v), (0, u))
            self.raw[j] = u
            self.diamonds[v] = u
            B += a

        d0, d1 = (L-2*delta)/b, (L-delta)/b**2
        wire = [self.selector(d1, self.selector(d0, u)) for u in self.raw]
        shrink = 1/b**2
        low = d1
        while shrink > min(1/(b+1), eps/(8*b)):
            for _ in range(2):
                shrink *= gamma/b
                low *= gamma/b
                wire = [self.selector(low, v) for v in wire]
        self.low = low
        d = gamma*low/b
        for gate in circuit.gates:
            selector = self.selector(d, *(wire[j] for j in gate))
            wire.append(self.add((low-d, selector)))
        self.wire = wire

        K = 1
        while alpha**K > eps/(8*b):
            K += 1
        C, D = low, gamma*low
        zeta = min((D-C)/(2*K), eps*L/(8*K))
        self.stage = [(wire[-1], C, D)]
        for _ in range(K):
            c = (L-C)/b
            C, D = C+c, D+b*c-zeta
            assert D > L > C
            k = 1
            while alpha**k >= zeta/(D+zeta):
                k += 1
            w = 0
            for j in reversed(range(1, k+1)):
                step = alpha**(k-j)*D/(b*(1-alpha**k))
                w = self.add((step, w))
            v = self.add((c, self.stage[-1][0]), (0, w))
            self.stage.append((v, C, D))
        self.source = self.stage[-1][0]
        assert D > (b-eps)*(L+delta)

        # Scale by a common integer. The actual evaluator sees integer costs.
        self.scale = lcm(L.denominator,
                         *(cost.denominator for node in self.nodes
                           for cost, _ in node))
        self.graph = [tuple((self.scaled(cost), vertex)
                            for cost, vertex in options)
                      for options in self.nodes]

    def add(self, *options):
        j = len(self.nodes)
        assert 1 <= len(options) <= 2
        assert all(cost >= 0 and 0 <= vertex < j for cost, vertex in options)
        self.nodes.append(tuple((F(cost), vertex) for cost, vertex in options))
        return j

    def selector(self, d, *inputs):
        if len(inputs) == 2 and inputs[0] != inputs[1]:
            v = self.add((0, inputs[0]), (0, inputs[1]))
        else:
            v = inputs[0]
        return self.add((d, 0), (0, v))

    def scaled(self, cost):
        a = cost*self.scale
        assert a.denominator == 1
        return int(a)


class Response:
    """Piecewise constant actual cost or None on half-open intervals."""
    def __init__(self):
        self.starts, self.values = [], []

    def append(self, start, value):
        assert not self.starts or start > self.starts[-1]
        if not self.values or self.values[-1] != value:
            self.starts.append(start)
            self.values.append(value)

    def at(self, r):
        return self.values[bisect_right(self.starts, r)-1]

    def on(self, start, stop):
        # Values encountered at any real reward in [start, stop).
        i = bisect_right(self.starts, start)-1
        assert i >= 0
        while i < len(self.starts) and (stop is None or self.starts[i] < stop):
            yield self.values[i]
            i += 1


def solve(graph, b):
    """Generic KOR evaluator. Units of reward are 1/b.denominator."""
    p, q = b.numerator, b.denominator
    goal = Response()
    goal.append(0, 0)
    curves = [goal]
    for options in graph[1:]:
        out = Response()
        starts = sorted({x for _, v in options for x in curves[v].starts})
        for i, start in enumerate(starts):
            end = starts[i+1] if i+1 < len(starts) else None
            pairs = []
            for cost, v in options:
                future = curves[v].at(start)
                if future is not None:
                    pairs.append((p*cost+q*future, cost+future))
            if not pairs:
                out.append(start, None)
                continue
            score, actual = min(pairs)
            if score > start:
                out.append(start, None)
            if end is None or score < end:
                # Comparisons among feasible actions cannot change a result
                # by choosing a different tie-breaking order.
                assert all(u != score or v == actual for u, v in pairs)
                out.append(max(start, score), actual)
        assert out.starts[0] == 0
        curves.append(out)
    return curves


def assert_series_parallel(graph, source):
    # Collapse parallel edges and suppress internal vertices with one
    # predecessor and one successor. A two-terminal network reduces to s -> t.
    succ = [{v for _, v in row} for row in graph]
    pred = [set() for _ in graph]
    for u, row in enumerate(succ):
        for v in row:
            pred[v].add(u)
    stack = list(range(len(graph)))
    while stack:
        v = stack.pop()
        if v == source or v == 0 or len(pred[v]) != 1 or len(succ[v]) != 1:
            continue
        u = pred[v].pop()
        w = succ[v].pop()
        succ[u].remove(v)
        pred[w].remove(v)
        succ[u].add(w)
        pred[w].add(u)
        stack.extend((u, w))
    assert succ[source] == {0} and sum(map(len, succ)) == 1


def check_formula(g, expected):
    # Copy every occurrence of a subformula. Keep just the intentional
    # ladder diamonds shared. Each subformula becomes a two-terminal graph.
    nodes = [()]

    def put(row):
        nodes.append(tuple(row))
        return len(nodes)-1

    def duplicate(v):
        if not v:
            return 0
        if v in g.diamonds:
            (cost, later), (zero, u) = g.graph[v]
            assert u == g.diamonds[v] and zero == 0
            ((delayed, again),) = g.graph[u]
            assert later == again
            suffix = duplicate(later)
            via = put([(delayed, suffix)])
            return put([(cost, suffix), (0, via)])
        return put([(cost, duplicate(w)) for cost, w in g.graph[v]])

    root = duplicate(g.source)
    assert_series_parallel(nodes, root)
    pending = [0]*len(nodes)
    for row in nodes:
        for _, v in row:
            pending[v] += 1
    frontier = set()
    for v, row in enumerate(nodes):
        for _, w in row:
            pending[w] -= 1
            if not pending[w]:
                frontier.remove(w)
        if pending[v]:
            frontier.add(v)
        assert len(frontier) <= 5
    h = SimpleNamespace(graph=nodes, source=root, b=g.b, eps=g.eps,
                        L=g.L, scale=g.scale, stage=g.stage, circuit=g.circuit)
    curves = solve(nodes, g.b)
    assert curves[root].starts == expected.starts
    assert curves[root].values == expected.values
    return check_positive_layering(h, curves, structured=True)


def check_positive_layering(g, curves, structured=False):
    # Retain only vertices reachable from the source.
    live = {g.source}
    for i in reversed(range(1, len(g.graph))):
        if i in live:
            live.update(v for _, v in g.graph[i])
    levels = [0]
    for row in g.graph[1:]:
        levels.append(1 + max(levels[v] for _, v in row))
    H = levels[g.source]
    p, q = g.b.numerator, g.b.denominator
    factor = p**H
    shifts = [0] + [g.scale*q*(p-q)**(j-1)*p**(H-j) for j in range(1, H+1)]
    index, graph, layer = {0: 0}, [()], [0]
    for i in sorted(live - {0}):
        row, j = [], levels[i]
        for cost, v in g.graph[i]:
            w = index[v]
            for rank in range(levels[v]+1, j):
                graph.append(((shifts[rank], w),))
                layer.append(rank)
                w = len(graph)-1
            row.append((cost*factor + shifts[j], w))
        index[i] = len(graph)
        graph.append(tuple(row))
        layer.append(j)
    assert all(len(row) <= 2 and all(
        c > 0 and layer[i] == layer[v]+1 for c, v in row)
        for i, row in enumerate(graph))

    if structured:
        assert_series_parallel(graph, index[g.source])

    # Compare every original live vertex's full response under the shift.
    normalized = solve(graph, g.b)
    for i in live - {0}:
        expected = Response()
        expected.append(0, None)
        delta = sum(shifts[:levels[i]+1])
        for r, value in zip(curves[i].starts, curves[i].values):
            expected.append((r+g.scale*q)*factor,
                            None if value is None else value*factor + delta)
        observed = normalized[index[i]]
        assert expected.starts == observed.starts
        assert expected.values == observed.values
    assert g.stage[-1][2]+1 > (g.b-g.eps)*(g.L+2**g.circuit.n+1)
    return len(graph)


def check(circuit, b, eps):
    g = Graph(circuit, b, eps)
    curves = solve(g.graph, b)
    first = min(r for r, v in zip(curves[g.source].starts, curves[g.source].values)
                if v is not None)
    unit = g.scale*b.denominator
    assert 1 <= first and first >= g.L*unit
    delta = 1 << circuit.n
    yes = []
    for x in range(delta):
        truth = circuit.evaluate(x)
        lo = g.scaled(g.L+x)*b.denominator
        hi = lo+unit if x+1 < delta else None  # all ones until infinity
        if truth[-1]:
            yes.append(x)
        for u, bit in zip(g.raw, truth[:circuit.n]):
            for value in curves[u].on(lo, hi):
                assert (value is not None) == bit
                if bit:
                    assert g.L/b <= F(value, g.scale) < g.L-2*delta
        for v, bit in zip(g.wire, truth):
            for value in curves[v].on(lo, hi):
                assert value is not None
                actual = F(value, g.scale)
                assert actual == g.low if bit else actual > g.gamma*g.low
        for v, C, D in g.stage[1:]:
            for value in curves[v].on(lo, hi):
                if truth[-1]:
                    assert value is not None and F(value, g.scale) == C
                else:
                    assert value is None or F(value, g.scale) == D
        if not truth[-1]:
            stop = min(lo+unit, g.stage[-1][2]*unit) if hi else g.stage[-1][2]*unit
            assert all(v is None for v in curves[g.source].on(lo, stop))
    if yes:
        assert first == (g.L+min(yes))*unit
    else:
        assert first >= g.stage[-1][2]*unit > (b-eps)*(g.L+delta)*unit
    shortest = [0]
    for options in g.graph[1:]:
        shortest.append(min(c+shortest[v] for c, v in options))
    assert shortest[g.source]*b.denominator <= first <= b.numerator*shortest[g.source]
    positive_size = check_positive_layering(g, curves)
    if circuit.n == 2:
        check_formula(g, curves[g.source])
    return len(g.graph), len(curves[g.source].starts), positive_size


if __name__ == '__main__':
    for b, eps in [(F(6, 5), F(1, 10)), (F(3, 2), F(1, 4)),
                   (F(2), F(1, 5)), (F(3), F(1, 2)), (F(11), F(1))]:
        tests = [truth_table(2, mask) for mask in range(16)]
        tests += [truth_table(3, mask) for mask in (0, 1, 77, 91, 128, 254, 255)]
        tests += [parity(8)]
        result = [check(circuit, b, eps) for circuit in tests]
        print(f'b={b}, eps={eps}: {len(tests)} graphs, '
              f'largest graph {max(n for n, _, _ in result)} vertices, '
              f'largest positive layered graph {max(s for _, _, s in result)} vertices, '
              f'maximal number of source response pieces {max(k for _, k, _ in result)}')
    print('All exact graph checks passed.')
