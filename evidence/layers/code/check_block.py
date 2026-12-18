"""Independent arithmetic for the 40-label port, using signed graph tables.

No imports from the search code. Run python3 -B code/check_block.py, or pass a text file
of the 78 space-separated triples as the sole argument.
"""

import sys
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path


def require(test):
    if not test:
        raise ArithmeticError("transfer certificate failed")


def table(triple, m):
    # Direct true signed edge coefficients, in columns 0, 1, 2.
    a, b, c = triple
    require(len(set(triple)) == 3 and min(triple) >= 0 and max(triple) < m)
    rows = [[0, 0, 0] for _ in range(m)]
    for i, t in [(a, [-1, 1, 0]), (b, [1, 0, -1]), (c, [0, -1, 1])]:
        rows[i] = t
    require(all(sum(r) == 0 for r in rows))
    require(all(sum(r[j] for r in rows) == 0 for j in range(3)))
    # The second block negates graph column 2. Drop row and column zero.
    return [r[1] for r in rows[1:]] + [-r[2] for r in rows[1:]]


def eliminate(matrix, solve=False):
    # Exact Gaussian elimination with normalized pivots, using independent row copies.
    n = len(matrix)
    rows = [{i: Q(u) for i, u in enumerate(row) if u} for row in matrix]
    if solve:
        rows[0][n] = Q(1)
    det = Q(1)
    for j in range(n):
        pivot = min(
            (i for i in range(j, n) if rows[i].get(j)),
            key=lambda i: len(rows[i]),
            default=None,
        )
        require(pivot is not None)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            det = -det
        val = rows[j][j]
        det *= val
        rows[j] = {k: t / val for k, t in rows[j].items()}
        for i in range(j + 1, n):
            if not rows[i].get(j):
                continue
            factor = rows[i][j]
            for k, t in rows[j].items():
                y = rows[i].get(k, 0) - factor * t
                if y:
                    rows[i][k] = y
                else:
                    rows[i].pop(k, None)
    require(det.denominator == 1)
    if not solve:
        return int(det)
    x = [0] * n
    for j in reversed(range(n)):
        x[j] = rows[j].get(n, Q(0)) - sum(
            t * x[k] for k, t in rows[j].items() if j < k < n
        )
    verify = [sum(v * x[j] for j, v in enumerate(row) if v) for row in matrix]
    require(verify == [1] + [0] * (n - 1))
    return int(det), x[0], x


def block(rows, copies):
    m = 39 * copies + 1
    result = []
    for h in range(copies):
        for i, r in enumerate(rows):
            rr = [v + 39 * h if v else 0 for v in r]
            if h and i == 0:
                rr[0] = 1 + 39 * (h - 1)
            result.append(table(rr, m))
    return result


def main():
    source = (
        Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("block.txt")
    )
    raw = source.read_bytes()
    print("SHA256", sha256(raw).hexdigest())
    rows = [tuple(map(int, x.split())) for x in raw.decode("ascii").splitlines()]
    require(len(rows) == 78 and all(len(t) == 3 for t in rows))
    require(rows[0] == (0, 6, 15) and rows[3] == (1, 8, 23))
    A = block(rows, 1)
    D, gain, _ = eliminate(A, True)
    cof = eliminate([t[1:] for t in A[1:]])
    swapped = -eliminate([t[1:] for i, t in enumerate(A) if i != 3])
    print("determinant", D, "original cofactor (1,1)", cof, "cofactor (4,1)", swapped)
    require(
        D == 1016164413566042 and cof == -657326645345803 and swapped == 349121050285727
    )
    require(gain == Q(cof, D) and gcd(cof, D) == 1)
    require(2425459**39 < D * 10 ** (6 * 39) < 2425460**39)
    print("transfer gain", gain, "and 2.425459 < D^(1/39) < 2.425460")
    for h in (2, 3):
        W = block(rows, h)
        det, _, x = eliminate(W, True)
        # Storing all x columns before all y columns only changes the determinant sign.
        require(abs(det) == D**h)
        port = x[39 * (h - 1)]
        require(port == (-1) ** (h - 1) * gain**h and port.denominator == D**h)
        print(
            h,
            "blocks:",
            len(W),
            "independent cycle rows, exact output denominator",
            port.denominator,
        )


if __name__ == "__main__":
    main()
