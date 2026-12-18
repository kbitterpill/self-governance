"""Finite checks of constants, omitted-return ordering, and chain cancellation.

Use stock Python 3.10+ in this directory. These checks are independent of the
asymptotic claims and cannot replace their proofs.
"""

from fractions import Fraction as F
from itertools import product
from math import comb


def representatives(n):
    """Lattice words modulo signed permutations, with exact multiplicities."""
    def visit(steps, axes, count):
        if len(steps) == n:
            yield steps, count
            return
        for axis in range(axes):
            for sign in (-1, 1):
                yield from visit(steps+((axis, sign),), axes, count)
        if axes < 4:
            yield from visit(steps+((axes, 1),), axes+1, count*2*(4-axes))
    yield from visit((), 0, 1)


def check_discarded():
    for k, m, r in [(2, 4, 1), (4, 2, 1), (8, 1, 0)]:
        n = k*m
        corners = list(range(m, n, m))
        total, true, hits, many = 0, 0, 0, 0
        for word, mult in representatives(n):
            v = [0]*4
            x = [tuple(v)]
            for axis, sign in word:
                v[axis] += sign
                x.append(tuple(v))
            total += mult
            repeated = [(j-i, i, j) for j in range(1, n+1) for i in range(j)
                        if x[i] == x[j]]
            if not repeated:
                true += mult
                continue
            if any(any(l*m <= i < j <= (l+1)*m for l in range(k))
                   or any(0 < c-i <= r and 0 < j-c <= r for c in corners)
                   for d, i, j in repeated):
                continue
            d, i, j = min(repeated)
            cuts = [c for c in corners if i < c < j]
            assert cuts and d > r
            for c in cuts:
                assert len(set(x[i:c+1])) == c-i+1
                assert len(set(x[c:j+1])) == j-c+1
            for axis in range(4):
                assert x[n][axis] == x[i][axis] + x[n][axis]-x[j][axis]
            hits += mult
            many += (len(cuts) >= 2)*mult
        assert total == 8**n and true > 0 and hits > 0
        if k >= 4:
            assert many > 0
        print("Pieces", k, "strict", true, "charged", hits,
              "crossing several cuts", many)


def matrix_product(left, right):
    return [[sum(left[i][a]*right[a][j] for a in range(2))
             for j in range(2)] for i in range(2)]


def determinant(m):
    return m[0][0]*m[1][1]-m[0][1]*m[1][0]


def check_chain():
    # Two states per window suffice for an independent determinant check
    # of the polynomial cancellation. Variable positions include all six
    # interior pieces. Link matrices may be non-symmetric.
    link = [[1, 1], [1, 0]]
    count = 0
    for h in (1, 2, 3):
        for ts in product((-1, 0, 2), repeat=6):
            H = link
            for i, t in enumerate(ts):
                p, q = i+2, h+i+3
                # Rank one at t = 0, perturbation with zero marginals.
                M = [[1+t, q-t], [p-t, p*q+t]]
                H = matrix_product(matrix_product(H, M), link)
            z = sum(map(sum, H))
            defect00 = z*H[0][0] - sum(H[0])*(H[0][0]+H[1][0])
            assert defect00 == determinant(H)
            assert (defect00 == 0) == (0 in ts)
            count += 1
    print("Chain determinants verified =", count)


if __name__ == "__main__":
    check_discarded()
    check_chain()
