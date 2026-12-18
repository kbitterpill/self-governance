"""Independent construction of the declining wealth-only equilibrium of the
saving game, for the economies of "How many times can saving disappear"
Section 3.  Written from the definition of the game only.

Game: assets x >= 1, next balance y in [1, a(1-nu)x], consumption x - y/a,
utility c^s, value = sum d^t c_t^s, acting payoff = c^s + e * continuation.

The equilibrium takes at each x the largest best reply against its own value
V.  V is built upward from the floor.  On each cell V(z) = C + A (z-m)^s.
Everything is in Python decimals; switch points are found by root finding on
payoff differences, which are increasing in x.
"""
from decimal import Decimal as Dc, getcontext
import sys

INF = Dc("Infinity")


class Economy:
    def __init__(self, n, eps_exp, c, prec=200):
        """s = 1/(n - 9/4), eps = 10**(-eps_exp), level c."""
        getcontext().prec = prec
        self.n = n
        self.c = Dc(c)
        self.s = Dc(4) / (4 * n - 9)
        self.gam = 1 - self.s
        self.eps = Dc(10) ** (-eps_exp)
        eps = self.eps
        self.d = 1 - eps
        self.k = eps + eps ** 4
        self.a = 1 / (1 - self.k)
        self.nu = eps / 2
        self.D = eps ** self.s
        self.h = self.D / self.gam
        self.J = self.s * self.D * self.h
        self.R = eps * self.J
        self.P = 1 + self.gam * eps + self.c * self.R
        self.e = eps * (self.P / self.k ** self.s - 1)
        self.b = self.e / self.d
        self.H = self.k ** self.s / eps
        self.Hstar = (1 - (self.d * self.a ** self.s) ** (1 / self.gam)) ** (-self.gam)
        self.K = (1 - eps / self.a) ** self.s / (1 - self.d * self.D)
        self.cells = []          # dicts lo, hi, A, m, C, q, xlo, xhi, src
        self.tol_rel = Dc(10) ** (-(prec - 40))
        self.xtol = Dc(10) ** (-70)

    # ---- value on a cell
    def Vcell(self, p, z):
        cl = self.cells[p]
        return cl["C"] + cl["A"] * (z - cl["m"]) ** self.s

    def V(self, z):
        p = self.find(z)
        return self.Vcell(p, z)

    def find(self, z):
        lo, hi = 0, len(self.cells) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.cells[mid]["lo"] <= z:
                lo = mid
            else:
                hi = mid - 1
        return lo

    def add_cell(self, lo, A, m, C, src):
        a, e, gam = self.a, self.e, self.gam
        q = (a * e * A) ** (1 / gam)
        xlo = (lo * (1 + q / a) - m) / q
        cl = dict(lo=lo, hi=INF, A=A, m=m, C=C, q=q, xlo=xlo, xhi=INF, src=src,
                  Vlo=C + A * (lo - m) ** self.s, f=(1 + q / a) ** gam)
        self.cells.append(cl)
        return cl

    def close_cell(self, hi):
        cl = self.cells[-1]
        cl["hi"] = hi
        cl["xhi"] = (hi * (1 + cl["q"] / self.a) - cl["m"]) / cl["q"]

    # ---- payoffs of the two kinds of reply into cell p
    def pay(self, br, x):
        kind, p = br
        cl = self.cells[p]
        if kind == 0:   # go to the left end of the cell
            return (x - cl["lo"] / self.a) ** self.s + self.e * cl["Vlo"]
        return (x - cl["m"] / self.a) ** self.s * cl["f"] + self.e * cl["C"]

    def target(self, br, x):
        kind, p = br
        cl = self.cells[p]
        if kind == 0:
            return cl["lo"]
        return (cl["m"] + cl["q"] * x) / (1 + cl["q"] / self.a)

    def dom(self, br):
        kind, p = br
        cl = self.cells[p]
        if kind == 0:
            return cl["lo"], INF
        return cl["xlo"], cl["xhi"]

    def root(self, bw, bc, lo, hi):
        """First x in [lo, hi] with pay(bc) >= pay(bw); the difference is
        increasing.  Returns None if negative at hi."""
        f = lambda x: self.pay(bc, x) - self.pay(bw, x)
        fhi = f(hi)
        if fhi < 0:
            return None
        flo = f(lo)
        if flo >= 0:
            return lo
        # Illinois on u = ln x
        ulo, uhi = lo.ln(), hi.ln()
        side = 0
        for it in range(400):
            if uhi - ulo <= self.xtol:
                break
            um = (ulo * fhi - uhi * flo) / (fhi - flo)
            if not (ulo < um < uhi):
                um = (ulo + uhi) / 2
            fm = f(um.exp())
            if fm >= 0:
                uhi, fhi = um, fm
                if side == 1:
                    flo /= 2
                side = 1
            else:
                ulo, flo = um, fm
                if side == -1:
                    fhi /= 2
                side = -1
            if it > 60:   # fall back to bisection steps
                um = (ulo + uhi) / 2
                fm = f(um.exp())
                if fm >= 0:
                    uhi, fhi = um, fm
                else:
                    ulo, flo = um, fm
        return uhi.exp()

    def build(self, xmax, verbose=False):
        a, d, e, s = self.a, self.d, self.e, self.s
        self.cells = []
        w = (0, 0)
        x_cur = Dc(1)
        # the cell generated while the floor is chosen
        self.add_cell(Dc(1), Dc(1), 1 / a, d * self.H, src=("floor",))
        self.winners = []
        while True:
            kind, p = w
            cl = self.cells[p]
            x_limit = cl["xlo"] if kind == 0 else cl["xhi"]
            x_end = x_limit
            ncell = len(self.cells)
            for pp in range(p, ncell):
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
            self.winners.append((x_cur, x_end, w))
            if verbose:
                print("cell %3d  [%s, %s)  reply %s into cell %d" % (len(self.cells) - 1, fmt(x_cur), fmt(x_end), "floor-of" if kind == 0 else "inside", p))
            if x_end >= xmax:
                break
            # new winner at x_end
            best, bestv = None, None
            for pp in range(p, len(self.cells)):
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
            # value cell generated by this reply
            kind, p = w
            cl = self.cells[p]
            if kind == 0:
                self.add_cell(x_cur, Dc(1), cl["lo"] / a, d * cl["Vlo"], src=w)
            else:
                q = cl["q"]
                A2 = (1 + d * cl["A"] * q ** s) / (1 + q / a) ** s
                self.add_cell(x_cur, A2, cl["m"] / a, d * cl["C"], src=w)
        return self

    # ---- best reply at x against the built value, over every cell below `cap`
    def best(self, x, upto=None):
        best, bestv = None, None
        top = len(self.cells) if upto is None else upto
        for pp in range(top):
            cl = self.cells[pp]
            if cl["lo"] > self.a * (1 - self.nu) * x:
                break
            for kk in (0, 1):
                bc = (kk, pp)
                ds, de = self.dom(bc)
                if not (ds <= x < de):
                    continue
                v = self.pay(bc, x)
                if bestv is None or v > bestv or (v == bestv and (pp, kk) > (best[1], best[0])):
                    best, bestv = bc, v
        return bestv, self.target(best, x), best


def fmt(x):
    if x == INF:
        return "inf"
    return "%.6fe%d" % (float(x.scaleb(-x.adjusted())), x.adjusted())


if __name__ == "__main__":
    n = int(sys.argv[1]); ee = int(sys.argv[2]); c = sys.argv[3]
    E = Economy(n, ee, c)
    print("s", float(E.s), "D", E.D, "eps", E.eps)
    print("e", fmt(E.e), "b", fmt(E.b), "H", fmt(E.H), "e(H*-H)", fmt(E.e * (E.Hstar - E.H)), "R", fmt(E.R))
    xmax = E.eps ** (-n) * (E.h * 12).exp()
    E.build(xmax, verbose=True)
