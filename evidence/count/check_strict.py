"""Finite checks for the contact switch and the component arguments.

Run with Python 3.10+. No dependencies. These tests do not check limiting claims.
"""

from pathlib import Path
from re import findall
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





def verify_switch():
    # Pick the input lengths to make both output lengths equal.
    for N in (3, 4, 5, 6):
        count = tested = 0
        outputs = set()
        for steps, multiplicity in representatives(2*N-2):
            x = [0]*4
            walk = [tuple(x)]
            for axis, sign in steps:
                x[axis] += sign
                walk.append(tuple(x))
            if len(set(walk)) != len(walk):
                continue
            for i in range(1, N):
                for j in range(1, N):
                    tested += multiplicity
                    l = N-1+i-j
                    m = N-1+j-i
                    assert l >= i and m >= j and l+m == len(steps)
                    a = walk[l::-1]
                    b = walk[l:]
                    if sum(abs(u-v) for u, v in zip(a[i], b[j])) != 1:
                        continue
                    p = a[:i+1] + b[j:]
                    q = b[:j+1] + a[i:]
                    assert len(set(p)) == len(p) == N+1
                    assert len(set(q)) == len(q) == N+1
                    common = set(p[1:]) & set(q[1:])
                    assert common == {p[i], q[j]} and len(common) == 2
                    ii = min(p.index(x) for x in common)
                    jj = min(q.index(x) for x in common)
                    assert (ii, jj) == (i, j)
                    assert p[:ii+1] + q[jj+2:] == a
                    assert q[:jj+1] + p[ii+2:] == b
                    count += multiplicity
                    if N <= 5:
                        key = (tuple(p), tuple(q))
                        assert key not in outputs
                        outputs.add(key)
        assert count > 0
        print("Switch output length", N, "tested", tested, "marked", count)


def verify_sources():
    root = Path(__file__).parent
    main = (root / "count.tex").read_text()
    names = findall(r"\\input\{([\w-]+)\}", main)
    assert set(names) | {"count"} == {p.stem for p in root.glob("*.tex")}
    body = "\n".join((root / (n+".tex")).read_text() for n in names)
    labels = findall(r"\\label\{([\w-]+)\}", body)
    assert len(labels) == len(set(labels))
    assert set(findall(r"\\(?:eq)?ref\{([\w-]+)\}", body)) <= set(labels)
    cites = set(findall(r"\\cite(?:\[[^]]*\])?\{([\w-]+)\}", body))
    assert cites == set(findall(r"\\bibitem\{([\w-]+)\}", body))
    print("Includes", len(names) - 1, "labels", len(labels), "references", len(cites))


if __name__ == "__main__":
    verify_sources()
    verify_switch()
