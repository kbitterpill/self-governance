"""The economy from the appendix, recomputed directly using economy.py.

Parameters: s = 1/24, D = 1e-16, eps = D^24, n = 26,
P = 1 + eps*(gamma + (24/23) D^2), R = eps D^2 / 23.
Working precision 480 digits.  The term eps^4 in k = eps + eps^4 is below that
precision; it moves F by about eps^3/D^2 in the units used here.
Replies are searched over every cell whose left end is below 1e6 * eps * x.
"""
import sys, time
from decimal import Decimal as Dc, getcontext
import economy as ec

class Ten(ec.Economy):
    def __init__(self, prec=480):
        getcontext().prec = prec
        self.n = 26
        self.s = Dc(1) / 24
        self.gam = 1 - self.s
        self.D = Dc(10) ** -16
        self.eps = self.D ** 24
        eps = self.eps
        self.d = 1 - eps
        self.k = eps + eps ** 4
        self.a = 1 / (1 - self.k)
        self.nu = eps / 2
        self.h = self.D / self.gam
        self.R = eps * self.D ** 2 / 23
        self.J = self.R / eps
        self.P = 1 + eps * (self.gam + Dc(24) / 23 * self.D ** 2)
        self.c = (self.P - 1 - self.gam * eps) / self.R
        self.e = eps * (self.P / self.k ** self.s - 1)
        self.b = self.e / self.d
        self.H = self.k ** self.s / eps
        self.K = (1 - eps / self.a) ** self.s / (1 - self.d * self.D)
        self.cells = []
        self.tol_rel = Dc(10) ** (-(prec - 40))
        self.xtol = Dc(10) ** (-60)
        self.reach = Dc(10) ** 6 * eps

    def build(self, xmax, verbose=False):
        a, d, e, s = self.a, self.d, self.e, self.s
        self.cells = []
        w = (0, 0)
        x_cur = Dc(1)
        self.add_cell(Dc(1), Dc(1), 1 / a, d * self.H, src=("floor",))
        t0 = time.time()
        while True:
            kind, p = w
            cl = self.cells[p]
            x_limit = cl["xlo"] if kind == 0 else cl["xhi"]
            x_end = x_limit
            cap = self.reach * x_limit
            pw_cache = {}
            for pp in range(p, len(self.cells)):
                if self.cells[pp]["lo"] > cap and pp > p + 1:
                    break
                for kk in (0, 1):
                    bc = (kk, pp)
                    if (pp, kk) <= (p, kind):
                        continue
                    ds, de = self.dom(bc)
                    lower = max(x_cur, ds)
                    upper = min(x_end, de)
                    if lower >= upper:
                        continue
                    r = self.root(w, bc, lower, upper)
                    if r is not None and r < x_end:
                        x_end = r
            self.close_cell(x_end)
            if verbose and len(self.cells) % 25 == 0:
                print("  %d cells, up to %s, %.0f s" % (len(self.cells), ec.fmt(x_end), time.time() - t0), flush=True)
            if x_end >= xmax:
                break
            best, bestv = None, None
            cap = self.reach * x_end
            for pp in range(p, len(self.cells)):
                if self.cells[pp]["lo"] > cap and pp > p + 1:
                    break
                for kk in (0, 1):
                    bc = (kk, pp)
                    ds, de = self.dom(bc)
                    if not (ds <= x_end < de):
                        continue
                    if kk == 0 and self.cells[pp]["lo"] >= x_end:
                        continue
                    v = self.pay(bc, x_end)
                    if bestv is None:
                        best, bestv = bc, v
                    else:
                        tol = abs(bestv) * self.tol_rel
                        if v > bestv + tol:
                            best, bestv = bc, v
                        elif abs(v - bestv) <= tol and (pp, kk) > (best[1], best[0]):
                            best, bestv = bc, max(v, bestv)
            assert (best[1], best[0]) > (p, kind), (best, w)
            w = best
            x_cur = x_end
            kind, p = w
            cl = self.cells[p]
            if kind == 0:
                self.add_cell(x_cur, Dc(1), cl["lo"] / a, d * cl["Vlo"], src=w)
            else:
                q = cl["q"]
                A2 = (1 + d * cl["A"] * q ** s) / (1 + q / a) ** s
                self.add_cell(x_cur, A2, cl["m"] / a, d * cl["C"], src=w)
        return self

    def best_near(self, x):
        """Best reply at x over every cell with left end below 1e6*eps*x."""
        cap = self.reach * x
        best, bestv = None, None
        for pp in range(len(self.cells)):
            cl = self.cells[pp]
            if cl["lo"] > cap:
                break
            if cl["hi"] * Dc(10) ** 12 < self.eps * x:
                continue
            for kk in (0, 1):
                bc = (kk, pp)
                ds, de = self.dom(bc)
                if not (ds <= x < de):
                    continue
                v = self.pay(bc, x)
                if bestv is None or v > bestv or (v == bestv and (pp, kk) > (best[1], best[0])):
                    best, bestv = bc, v
        return bestv, self.target(best, x), best

if __name__ == "__main__":
    E = Ten()
    print("s = 1/24, D = 1e-16, eps = 1e-384, n = 26; level c = %s; b = %s" % (str(E.c)[:8], ec.fmt(E.b)), flush=True)
    x0 = E.eps ** (-26)
    E.build(x0 * (1 + E.h * 60), verbose=True)
    print("cells built:", len(E.cells), flush=True)
    rows = [(-45, -43, -41), (-41, -38.5, -36.5), (-36.5, -34, -32), (-32, -29.5, -27.5), (-27.5, -25, -23),
            (-23, -20.5, -18), (-18, -15.5, -13), (-13, -10.5, -7.5), (-7.5, -5, -2), (-2, 0, 3)]
    M = 2 * E.eps ** (-25)
    ok = True
    print("   forced decline       saving possible      forced decline      (F at each test point; the appendix gives F > 1/2, F < -1/2, F > 1/2 within .005)")
    for r in rows:
        out = []
        for k, t in enumerate(r):
            vals = []
            for dt in ("-0.005", "0", "0.005"):
                x = x0 * (1 + E.h * (Dc(str(t)) + Dc(dt)))
                W, y, br = E.best_near(x)
                assert y < M
                vals.append((W / x ** E.s - E.P) / E.R)
            good = (min(vals) > Dc("0.5")) if k != 1 else (max(vals) < Dc("-0.5"))
            ok = ok and good
            out.append("%6.1f: %+.4f %s" % (t, float(vals[1]), "ok " if good else "BAD"))
        print("   " + "     ".join(out), flush=True)
    print("all thirty claims reproduced:", ok)
    assert ok
