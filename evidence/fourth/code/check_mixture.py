"""Exact checks of the sorted-mean comparison and of smoothing the probabilities.

The finite laws are nonnegative integer-mass vectors, with empty cells or a
rare very high value allowed. No external packages or random sampling.
"""

from fractions import Fraction as Q
from itertools import combinations_with_replacement

VALUES = (0, 1, 3, 17, 100000)
ROWS = (
    (8, 4, 3, 1, 0),
    (8, 5, 2, 1, 0),
    (8, 4, 2, 1, 1),
    (9, 4, 2, 1, 0),
    (8, 4, 3, 0, 1),
    (15, 1, 0, 0, 0),
    (16, 0, 0, 0, 0),
)
LAWS = tuple(tuple(Q(v, sum(row)) for v in row) for row in ROWS)


def require(ok):
    if not ok:
        raise ArithmeticError("finite market comparison failed")


def mean(p):
    return sum(x * y for x, y in zip(VALUES, p, strict=True))


def tail(p, i):
    return sum(p[i:])


def count(ps, k):
    dist = [Q(1)] + [Q(0)] * k
    for p in ps:
        for i in range(k, 0, -1):
            dist[i] = (dist[i] if i == k else (1 - p) * dist[i]) + p * dist[i - 1]
        dist[0] *= 1 - p
    return sum(i * p for i, p in enumerate(dist))


def test(seq, k):
    n = len(seq)
    mix = tuple(sum(col) / n for col in zip(*seq, strict=True))
    vals = [Q(0)] * (k + 1)
    policy = [Q(0)] * (k + 1)
    for row in sorted(seq, key=mean):
        for j in range(k, 0, -1):
            price = vals[j] - vals[j - 1]
            policy[j] = sum(
                p * (x + policy[j - 1] if x > price else policy[j])
                for x, p in zip(VALUES, row, strict=True)
            )
            vals[j] += sum(
                p * max(0, x - price) for x, p in zip(VALUES, mix, strict=True)
            )
    B = Bhat = variance = Q(0)
    delta = Q(0)
    for i in range(1, len(VALUES)):
        width = VALUES[i] - VALUES[i - 1]
        ps = [tail(r, i) for r in seq]
        base = tail(mix, i)
        delta = max(delta, max(ps) - min(ps))
        a = count(ps, k)
        b = count([base] * n, k)
        square = sum((p - base) ** 2 for p in ps)
        require(0 <= a - b <= square / 2)
        B += width * a
        Bhat += width * b
        variance += width * square / 2
    require(0 <= B - Bhat <= variance <= n * delta * B / k)
    require(policy[-1] >= (1 - n * delta) * vals[-1])
    return int(B > 0 and delta > 0 and n * delta < 1)


if __name__ == "__main__":
    for k in (2, 3):
        nontrivial = 0
        for seq in combinations_with_replacement(LAWS, 4):
            nontrivial += test(seq, k)
        require(nontrivial > 0)
        print("Sorted means and smoothing verified at", k, "places.")
