"""Finite checks for the charging map and the subdivision argument.

These elementary enumerations do not certify the limiting result.
"""
from collections import defaultdict


def shift(v, w):
    return (v[0]+w[0], v[1]+w[1])


def neg(v):
    return (-v[0], -v[1])


def paths(n):
    directions = ((1, 0), (0, 1), (-1, 0), (0, -1))
    def add(w):
        if len(w) == n+1:
            yield w
        else:
            for d in directions:
                u = shift(w[-1], d)
                if u not in w:
                    yield from add(w+(u,))
    yield from add(((0, 0),))


def transfer():
    # b is the entire past read outwards, c is the new future from x.
    # The charging argument uses no features specific to dimension four.
    offset = (1, 0)
    seen = defaultdict(int)
    counted = 0
    for b in paths(6):
        for z in paths(6):
            c = tuple(shift(x, offset) for x in z)
            pairs = []
            for l, vertex in enumerate(c):
                if vertex in b:
                    pairs.append((b.index(vertex), l))
            for n, l in pairs:
                if min(n, l) < 1:
                    continue
                center = neg(b[n])
                v = tuple(shift(y, center) for y in b[n::-1])
                a = tuple(shift(y, center) for y in c[l::-1])
                ap = tuple(shift(y, center) for y in b[n:])
                if set(a) & set(v) != {(0, 0)}:
                    continue
                if a[-1] in v:
                    continue
                assert a[-1] == shift(v[-1], offset)
                assert set(ap) & set(v) == {(0, 0)}
                before = sum(j <= l for i, j in pairs)
                assert len(set(a) & set(ap)) == before
                counted += 1
            for k in (1, 2, 3):
                eligible = [(n, l) for n, l in pairs
                            if min(n, l) >= 1
                            and sum(j <= l for i, j in pairs) <= k]
                assert len(eligible) <= k
                seen[k] += len(eligible)
    print("Legal pairs in the inverse charging map =", counted)
    print("Rank-restricted counts on finite products =", dict(seen))


def subdivision():
    trials = 0
    for n in range(160, 4097):
        assert (n//4 - (n+7)//8 + 1) > 22*n/10000
        assert (7*n//8 - (3*n+3)//4 + 1) > 22*n/10000
        floor = 1
        while 4*floor <= n:
            floor *= 4
        for length in (n//8, n//4, n//2, 3*n//4, n//3, 2*n//3):
            assert floor//16 <= length < 4*floor
        trials += 1
    print("Subdivision lengths checked =", trials)


if __name__ == "__main__":
    transfer()
    subdivision()
