"""Independent implementation of the quadratic iteration in Section 2 of
"How many times can saving disappear", written from the
definition only.

  U_f(x) = max_z { f(z) - (z-x)^2/2 },   Tf(x) = (largest maximizer) - x,
  f_0 = indicator of [0, inf),  f_{j+1} = T f_j,  U_j = U_{f_j}.

Functions are piecewise affine, right-continuous.  Numerical sweep in Decimal
arithmetic.  Usage: python3 iterate.py NMAX
"""
import sys
from decimal import Decimal as Dc, getcontext

getcontext().prec = 60
TOL = Dc(10) ** -35
INF = Dc("Infinity")
HALF = Dc(1) / 2


class Piece:
    """f(x) = v + a (x - lo) on [lo, hi), a in {0, -1}."""
    __slots__ = ("lo", "hi", "v", "a")

    def __init__(self, lo, hi, v, a):
        self.lo, self.hi, self.v, self.a = lo, hi, v, a

    def at(self, x):
        return self.v + self.a * (x - self.lo) if self.a else self.v

    def right(self):
        return self.v + self.a * (self.hi - self.lo) if self.a else self.v


def branches(f):
    """Every way of choosing z, as a polynomial in x of degree <= 2.
    Each is (order, kind, c2, c1, c0, ds, de, piece_index)."""
    out = []
    for p, pc in enumerate(f):
        if pc.lo != -INF:
            # stay at the left end of the piece
            al, v = pc.lo, pc.v
            out.append(((p, 0), "LC", -HALF, al, v - HALF * al * al, -INF, INF, p))
        if pc.a == 0:
            out.append(((p, 1), "IF", Dc(0), Dc(0), pc.v, pc.lo, pc.hi, p))
        else:
            c0 = pc.v + pc.lo + HALF
            out.append(((p, 1), "ID", Dc(0), Dc(-1), c0, pc.lo + 1, pc.hi + 1, p))
    return out


def val(b, x):
    return (b[2] * x + b[3]) * x + b[4]


def first_cross(bw, bc, x_cur):
    """Smallest x >= x_cur at which challenger bc is valid and at least as
    good as the current winner bw.  None if never (within bc's domain)."""
    lower = max(x_cur, bc[5])
    upper = bc[6]
    if lower >= upper:
        return None
    A2, A1, A0 = bc[2] - bw[2], bc[3] - bw[3], bc[4] - bw[4]
    if lower != -INF:
        if (A2 * lower + A1) * lower + A0 >= -TOL:
            return lower
    roots = []
    if A2 == 0:
        if A1 > 0:
            roots.append(-A0 / A1)
    else:
        disc = A1 * A1 - 4 * A2 * A0
        if disc >= 0:
            sq = disc.sqrt()
            for r in ((-A1 - sq) / (2 * A2), (-A1 + sq) / (2 * A2)):
                if 2 * A2 * r + A1 >= 0:  # crossing upward
                    roots.append(r)
    best = None
    for r in roots:
        if (lower == -INF or r > lower) and r < upper:
            if best is None or r < best:
                best = r
    return best


def step(f):
    """Return (pieces of Tf, list of (lo, hi, c2, c1, c0) describing U_f)."""
    br = branches(f)
    br.sort(key=lambda b: b[0])
    w = br[0]  # stay put on the left ray
    assert w[1] == "IF" and w[5] == -INF
    x_cur = -INF
    out, upoly = [], []
    guard = 0
    while True:
        guard += 1
        assert guard < 100000
        x_end = w[6] if w[1] != "LC" else INF
        for bc in br:
            if bc[0] <= w[0]:
                continue
            r = first_cross(w, bc, x_cur)
            if r is not None and r < x_end:
                x_end = r
        if x_end > x_cur:
            if w[1] == "LC":
                al = w[3]
                lo = x_cur
                out.append(Piece(lo, x_end, al - lo, -1))
            elif w[1] == "IF":
                out.append(Piece(x_cur, x_end, Dc(0), 0))
            else:
                out.append(Piece(x_cur, x_end, Dc(-1), 0))
            upoly.append((x_cur, x_end, w[2], w[3], w[4]))
        if x_end == INF:
            break
        # new winner: best value at x_end among valid branches, ties to the highest order
        best, bestv = None, None
        for bc in br:
            if not (bc[5] <= x_end < bc[6]):
                continue
            v = val(bc, x_end)
            if bestv is None or v > bestv + TOL or (abs(v - bestv) <= TOL and bc[0] > best[0]):
                if bestv is None or v > bestv - TOL:
                    best, bestv = bc, max(v, bestv) if bestv is not None else v
        assert best is not None and best[0] > w[0], (x_end, w[:2], best[:2] if best else None)
        w = best
        x_cur = x_end
    return merge(out), upoly


def merge(pcs):
    out = [pcs[0]]
    for pc in pcs[1:]:
        last = out[-1]
        if pc.a == last.a and abs(last.right() - pc.v) <= TOL:
            out[-1] = Piece(last.lo, pc.hi, last.v, last.a)
        else:
            out.append(pc)
    return out


def U_at(upoly, x):
    for lo, hi, c2, c1, c0 in upoly:
        if lo <= x < hi:
            return (c2 * x + c1) * x + c0
    raise ValueError


def critical_values(fnext, upoly):
    """Values of U_j at the points where U_j' = f_{j+1} changes sign, in order,
    with the common value 0 at both infinities."""
    pts = []
    for pc in fnext:
        if pc.lo != -INF:
            pts.append(pc.lo)
        if pc.a == -1 and pc.v > 0 and pc.right() < 0:
            pts.append(pc.lo + pc.v)
    pts = sorted(set(pts))
    vals = [Dc(0)] + [U_at(upoly, x) for x in pts] + [Dc(0)]
    return pts, vals


def changes(vals, c):
    s, n = 0, 0
    for v in vals:
        t = 1 if v > c + TOL else (-1 if v < c - TOL else 0)
        if t and s and t != s:
            n += 1
        if t:
            s = t
    return n


def best_level(vals):
    ds = sorted(set(vals))
    best, bc = 0, None
    for u, v in zip(ds, ds[1:]):
        if v - u <= 1000 * TOL:
            continue
        c = (u + v) / 2
        n = changes(vals, c)
        if n > best:
            best, bc = n, c
    return best, bc


def stats(f):
    jumps = sum(1 for p, q in zip(f, f[1:]) if abs(p.right() - q.v) > TOL)
    down = sum(1 for p, q in zip(f, f[1:]) if q.v < p.right() - TOL)
    zeros = sum(1 for p in f if p.a == 0 and abs(p.v) <= TOL)
    interior_zero = [p.hi - p.lo for p in f if p.a == 0 and abs(p.v) <= TOL and p.lo != -INF and p.hi != INF]
    flats = sorted(set(str(p.v.quantize(Dc("1e-20"))) for p in f if p.a == 0))
    integ = Dc(0)
    for p in f:
        if p.lo == -INF or p.hi == INF:
            continue
        L = p.hi - p.lo
        if p.a == 0:
            integ += abs(p.v) * L
        else:
            a, b = p.v, p.right()
            if a >= 0 >= b:
                integ += (a * a + b * b) / 2
            else:
                integ += abs(a + b) / 2 * L
    lo = min(min(p.v, p.right()) for p in f)
    hi = max(max(p.v, p.right()) for p in f)
    desc = sum(1 for p in f if p.a == -1)
    return dict(jumps=jumps, down=down, zeros=zeros, maxzero=max(interior_zero) if interior_zero else Dc(0),
                flats=flats, I=integ, lo=lo, hi=hi, l=f[0].hi, r=f[-1].lo, pieces=len(f), desc=desc)


def f0():
    return [Piece(-INF, Dc(0), Dc(0), 0), Piece(Dc(0), INF, Dc(1), 0)]


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    f = f0()
    fs = [f]
    us = []
    for j in range(NMAX + 1):
        fn, up = step(f)
        fs.append(fn)
        us.append(up)
        f = fn
    # fs[j] = f_j, us[j] = U_j
    print(" j pieces jumps down zeros maxzero   I_j      lo      hi     hull   TV(U_{j-1})  changes(U_j) level")
    M = 0
    for j in range(1, NMAX + 1):
        st = stats(fs[j])
        pts, vals = critical_values(fs[j + 1], us[j])
        n, c = best_level(vals)
        M = max(M, n)
        _, valsp = critical_values(fs[j], us[j - 1])
        tv = sum(abs(a - b) for a, b in zip(valsp, valsp[1:]))
        print(f"{j:2d} {st['pieces']:5d} {st['jumps']:5d} {st['down']:4d} {st['zeros']:5d} {float(st['maxzero']):7.3f} "
              f"{float(st['I']):8.4f} {float(st['lo']):7.3f} {float(st['hi']):7.3f} {float(st['r'] - st['l']):8.3f} "
              f"{float(tv):10.4f}   {n:5d}       {float(c) if c is not None else float('nan'):.5f}   flats {st['flats']}")
