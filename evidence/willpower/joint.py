"""Joint enforcement in the two-task example.

Recompute the individual and joint costs directly from the signal laws
by enumerating vertices of the full linear program, without symmetry.
"""
from fractions import Fraction as F
from itertools import product

from checks import INF, lp_min


def exclusive(a, b):
    x, y = F(1+a, 4), F(1+b, 4)
    return [x, y, 1-x-y]


def independent(a, b):
    x, y = F(1+a, 4), F(1+b, 4)
    return [(1-x)*(1-y), x*(1-y), (1-x)*y, x*y]


def solve(record, stake, jobs):
    comply = record(0, 0)
    rows, gains = [], []
    for a, b in product(range(2), repeat=2):
        deviate = record(a, b)
        assert sum(deviate) == 1 and min(deviate) >= 0
        if a+b == 0 or (a and 1 not in jobs) or (b and 2 not in jobs):
            continue
        rows.append([x-y for x, y in zip(deviate, comply)])
        gains.append(F(a+b))
    return lp_min(comply, rows, gains, U=stake)


def combined(r):
    if r < F(32, 5):
        return INF
    if r < 8:
        return 6-r/2
    if r < 16:
        return 3-r/8
    return F(1)


if __name__ == "__main__":
    grid = sorted({F(i, 10) for i in range(201)} |
                  {x+F(e, 10000) for x in (4, F(32, 5), 8, 16) for e in (-1, 1)})
    for r in grid:
        for record in (exclusive, independent):
            for job in (1, 2):
                assert solve(record, r, {job}) == (1 if r >= 4 else INF)
        a = solve(exclusive, r, {1, 2})
        b = solve(independent, r, {1, 2})
        assert a == (2 if r >= 4 else INF)
        assert b == combined(r)
        if r in (4, F(32, 5), 7, 8, 12, 16):
            print("Stake", r, "exclusive", a, "independent", b)
    print(len(grid), "stakes matched all six linear programs per stake.")
