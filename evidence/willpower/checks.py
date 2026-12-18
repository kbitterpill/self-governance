"""Exact comparisons with linear programming on finite signal spaces."""
import itertools
import random
from fractions import Fraction as F

FAIL = []
INF = float("inf")


def check(name, ok, detail=""):
    print(("PASS " if ok else "FAIL ") + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAIL.append(name)


# =====================================================================================
# A record is a pair of laws on a finite signal set: P after compliance, Q after a departure.
# s(t)   = most that a test with false-alarm rate <= t can raise the chance of a flag after a departure
# phi(u) = least false-alarm rate of a test whose detection gain is at least u      (inverse of s)
# C_R(m) = least expected help forfeited on the path so that a self with objection m complies,
#          when at most R of future help can be withheld
# =====================================================================================
def frontier(P, Q):
    """Breakpoints (t, s) of the concave frontier, starting at (0, sigma)."""
    sigma = sum(q for p, q in zip(P, Q) if p == 0)
    rest = sorted(((q / p, p, q) for p, q in zip(P, Q) if p > 0 and q > p), reverse=True)
    pts = [(F(0), sigma)]
    t, s = F(0), sigma
    for _, p, q in rest:
        t, s = t + p, s + (q - p)
        pts.append((t, s))
    return pts


def phi(P, Q, u):
    pts = frontier(P, Q)
    if u <= pts[0][1]:
        return F(0)
    for (t0, s0), (t1, s1) in zip(pts, pts[1:]):
        if u <= s1:
            return t0 + (u - s0) * (t1 - t0) / (s1 - s0)
    return INF


def cost(P, Q, R, m):
    if m <= 0:
        return F(0)
    if R <= 0:
        return INF
    val = phi(P, Q, F(m) / R)
    return INF if val == INF else R * val


def lp_binary(P, Q, u):
    """min P.f  s.t.  (Q-P).f >= u,  0 <= f <= 1, by enumerating vertices (at most one fractional entry)."""
    n = len(P)
    d = [q - p for p, q in zip(P, Q)]
    best = INF
    for bits in itertools.product((0, 1), repeat=n):
        if sum(di * b for di, b in zip(d, bits)) >= u:
            best = min(best, sum(p * b for p, b in zip(P, bits)))
        for i in range(n):
            if bits[i] == 0 and d[i] != 0:
                need = (u - sum(d[j] * bits[j] for j in range(n) if j != i)) / d[i]
                if 0 <= need <= 1:
                    best = min(best, sum(P[j] * bits[j] for j in range(n) if j != i) + P[i] * need)
    return best


def random_record(rng, n, conclusive=False):
    a = [rng.randint(1, 9) for _ in range(n)]
    b = [rng.randint(1, 9) for _ in range(n)]
    if conclusive:
        a[0] = 0
    P = [F(x, sum(a)) for x in a]
    Q = [F(x, sum(b)) for x in b]
    return P, Q


def part_a():
    print("Part A  the price of self-control")
    rng = random.Random(31)
    bad = conv = homog = mono = blackwell = free = 0
    n_inst = 0
    for trial in range(1500):
        P, Q = random_record(rng, rng.randint(2, 5), conclusive=(trial % 4 == 0))
        tv = sum(max(q - p, 0) for p, q in zip(P, Q))
        sigma = sum(q for p, q in zip(P, Q) if p == 0)
        R = F(rng.randint(1, 40), 4)
        for _ in range(4):
            m = F(rng.randint(0, 120), 12)
            n_inst += 1
            direct = lp_binary(P, Q, m / R)
            direct = INF if direct == INF else R * direct
            c = cost(P, Q, R, m)
            if c != direct:
                bad += 1
            if (c == INF) != (m > R * tv) or (c == 0) != (m <= R * sigma):
                free += 1
            lam = F(rng.randint(1, 12), 4)
            c2 = cost(P, Q, lam * R, lam * m)
            if (c == INF) != (c2 == INF) or (c != INF and c2 != lam * c):
                homog += 1
            if cost(P, Q, R + 1, m) > c:
                mono += 1
            m2 = F(rng.randint(0, 120), 12)
            mid = cost(P, Q, R, (m + m2) / 2)
            hi = cost(P, Q, R, m), cost(P, Q, R, m2)
            if INF not in hi and mid > (hi[0] + hi[1]) / 2:
                conv += 1
        # a garbled record is never cheaper
        k = len(P)
        G = [[F(1, 2) if j in (i, (i + 1) % k) else F(0) for j in range(k)] for i in range(k)]
        Pg = [sum(P[i] * G[i][j] for i in range(k)) for j in range(k)]
        Qg = [sum(Q[i] * G[i][j] for i in range(k)) for j in range(k)]
        m = F(rng.randint(1, 60), 12)
        if cost(Pg, Qg, R, m) < cost(P, Q, R, m):
            blackwell += 1
    check("C_R(m) = R*phi(m/R) equals the brute-force linear program", bad == 0, f"{n_inst} cases")
    check("free up to R*sigma (conclusive evidence), impossible beyond R*TV", free == 0)
    check("homogeneous: C_{cR}(c m) = c C_R(m)", homog == 0)
    check("a larger stake never raises the cost", mono == 0)
    check("convex in the objection", conv == 0)
    check("a garbled record never lowers the cost", blackwell == 0)

    P, Q = [F(1, 4), F(3, 4)], [F(3, 4), F(1, 4)]          # example: flag 1/4 after work, 3/4 after delay
    check("binary example: objection 1/4, stake 1 costs 1/8", cost(P, Q, F(1), F(1, 4)) == F(1, 8))
    p = F(1, 2)
    P1, Q1 = [F(0), F(1)], [p, 1 - p]                       # one-sided record: flag never after work, w.p. p after delay
    ok = all((cost(P1, Q1, R, m) == 0) == (m <= p * R) and (cost(P1, Q1, R, m) == INF) == (m > p * R)
             for R in (F(1), F(3), F(10)) for m in (F(1, 10), F(1, 2), F(3, 2), F(5), F(6)))
    check("one-sided record: cost is zero if m <= pR and infinite otherwise (the leverage rule)", ok)


def part_b():
    print("\nPart B  the reduced form over menus")
    rng = random.Random(32)
    gp_ok = nt_ok = 0
    n_gp = 0
    for _ in range(800):
        P, Q = random_record(rng, rng.randint(2, 4))
        pts = frontier(P, Q)
        k = rng.randint(3, 5)
        v = [F(rng.randint(0, 40), 4) for _ in range(k)]
        w = [F(rng.randint(0, 40), 4) for _ in range(k)]
        R = F(rng.randint(1, 60), 4)
        top = max(w)
        # value by brute force: for each requested action solve the linear program directly
        brute = max(vi - (R * lp_binary(P, Q, (top - wi) / R) if top > wi else 0)
                    if lp_binary(P, Q, (top - wi) / R) != INF else -INF for vi, wi in zip(v, w))
        formula = max(vi - cost(P, Q, R, top - wi) for vi, wi in zip(v, w))
        if brute != formula:
            nt_ok += 1
        # linear region: with a big enough stake the reduced form is exactly Gul-Pesendorfer
        if len(pts) >= 2 and pts[0][1] == 0:
            (t0, s0), (t1, s1) = pts[0], pts[1]
            kappa = (t1 - t0) / (s1 - s0)                  # = 1 / (largest likelihood ratio - 1)
            Rbig = (max(w) - min(w)) / s1 + 1
            n_gp += 1
            lev = max(vi - cost(P, Q, Rbig, top - wi) for vi, wi in zip(v, w))
            gp = max(vi + kappa * wi for vi, wi in zip(v, w)) - kappa * top
            pick_lev = max(range(k), key=lambda i: (v[i] - cost(P, Q, Rbig, top - w[i]), -i))
            pick_gp = max(range(k), key=lambda i: (v[i] + kappa * w[i], -i))
            if lev != gp or pick_lev != pick_gp:
                gp_ok += 1
    check("menu value = max_a [ v(a) - C_R(max w - w(a)) ]", nt_ok == 0, "800 random menus")
    check("large stake: identical to Gul-Pesendorfer with temptation utility w/(L-1), choices included", gp_ok == 0,
          f"{n_gp} menus")


def part_c():
    print("\nPart C  converse")
    rng = random.Random(33)
    bad = 0
    for _ in range(300):
        # a random convex piecewise-linear cost on [0, mbar]: slopes k_1 < k_2 < ... on consecutive segments
        nseg = rng.randint(1, 4)
        slopes = sorted(F(rng.randint(1, 30), 10) for _ in range(nseg))
        if len(set(slopes)) < nseg:
            continue
        lengths = [F(rng.randint(1, 10), 5) for _ in range(nseg)]
        mbar = sum(lengths)
        cbar = sum(k * l for k, l in zip(slopes, lengths))
        R = 2 * (mbar + cbar) + 1                           # any large enough stake works
        # segment i: detection gain lengths[i]/R, false-alarm mass slopes[i]*lengths[i]/R
        P = [k * l / R for k, l in zip(slopes, lengths)]
        Q = [p + l / R for p, l in zip(P, lengths)]
        P.append(1 - sum(P))
        Q.append(1 - sum(Q))
        if min(P) < 0 or min(Q) < 0:
            bad += 1
            continue
        for _ in range(6):
            m = mbar * F(rng.randint(0, 100), 100)
            target, left = F(0), m
            for k, l in zip(slopes, lengths):
                target += k * min(left, l)
                left -= min(left, l)
            if cost(P, Q, R, m) != target:
                bad += 1
    check("300 piecewise-linear curves reproduced by the constructed record", bad == 0)


def solve_square(A, b):
    """Solve A x = b exactly; None if singular."""
    n = len(A)
    M = [row[:] + [bi] for row, bi in zip(A, b)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [x - fac * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def lp_min(c, A, b, U=None):
    """min c.x  s.t.  A x >= b,  0 <= x (<= U).  Exact, by enumerating basic solutions.  INF if infeasible."""
    n, K = len(c), len(A)
    best = INF
    levels = (F(0),) if U is None else (F(0), U)
    for nb in range(0, min(n, K) + 1):
        for basic in itertools.combinations(range(n), nb):
            others = [i for i in range(n) if i not in basic]
            for rows in itertools.combinations(range(K), nb):
                for vals in itertools.product(levels, repeat=len(others)):
                    x = [F(0)] * n
                    for i, val in zip(others, vals):
                        x[i] = val
                    if nb:
                        sub = [[A[r][i] for i in basic] for r in rows]
                        rhs = [b[r] - sum(A[r][i] * x[i] for i in others) for r in rows]
                        sol = solve_square(sub, rhs)
                        if sol is None:
                            continue
                        for i, val in zip(basic, sol):
                            x[i] = val
                    if any(xi < 0 or (U is not None and xi > U) for xi in x):
                        continue
                    if all(sum(A[r][i] * x[i] for i in range(n)) >= b[r] for r in range(K)):
                        best = min(best, sum(ci * xi for ci, xi in zip(c, x)))
    return best


def part_d():
    print("\nPart D  several temptations")
    rng = random.Random(34)
    # (i) exclusive deviations, each with its own telltale signal: costs add
    bad = 0
    for _ in range(200):
        K = rng.randint(2, 3)
        t = [F(rng.randint(1, 6), 40) for _ in range(K)]              # chance of signal b after compliance
        L = [F(rng.randint(3, 12), 2) for _ in range(K)]              # its likelihood ratio after deviation b
        if sum(tb * Lb for tb, Lb in zip(t, L)) >= 1:
            continue
        m = [F(rng.randint(1, 20), 10) for _ in range(K)]
        pa = t + [1 - sum(t)]
        A = []
        for bdev in range(K):
            pb = t[:]
            pb[bdev] = L[bdev] * t[bdev]
            pb = pb + [1 - sum(pb)]
            A.append([x - y for x, y in zip(pb, pa)])
        val = lp_min(pa, A, m)
        if val != sum(mb / (Lb - 1) for mb, Lb in zip(m, L)):
            bad += 1
    check("exclusive telltale deviations, ample stake: cost = sum_b m_b/(L_b - 1)", bad == 0)

    # (ii) two simultaneous independent decisions, each with a binary flag: cost = max, not sum
    bad = lower = upper = 0
    for _ in range(200):
        q = [F(rng.randint(1, 8), 20) for _ in range(2)]
        p = [qi + F(rng.randint(1, 8), 20) for qi in q]
        m = [F(rng.randint(1, 20), 10) for _ in range(2)]
        kap = [qi / (pi - qi) for pi, qi in zip(p, q)]
        signals = list(itertools.product((0, 1), repeat=2))           # (flag1, flag2)

        def law(dev):
            out = []
            for f1, f2 in signals:
                pr = F(1)
                for i, fl in enumerate((f1, f2)):
                    rate = p[i] if dev[i] else q[i]
                    pr *= rate if fl else 1 - rate
                out.append(pr)
            return out
        base = law((0, 0))
        A, b = [], []
        for dev, gain in (((1, 0), m[0]), ((0, 1), m[1]), ((1, 1), m[0] + m[1])):
            A.append([x - y for x, y in zip(law(dev), base)])
            b.append(gain)
        val = lp_min(base, A, b)
        if val != max(kap[0] * m[0], kap[1] * m[1]):
            bad += 1
        # with a finite stake: at least the larger single cost, at most the sum of single costs with a split stake
        R = F(rng.randint(8, 60), 2)
        capped = lp_min(base, A, b, U=R)
        single = [cost([1 - q[i], q[i]], [1 - p[i], p[i]], R, m[i]) for i in range(2)]
        split = [cost([1 - q[i], q[i]], [1 - p[i], p[i]], R / 2, m[i]) for i in range(2)]
        if capped < max(single):
            lower += 1
        if INF not in split and capped > sum(split):
            upper += 1
    check("independent simultaneous decisions, ample stake: cost = max_u m_u/(L_u - 1)", bad == 0)
    check("with a finite stake: joint cost >= the larger single cost", lower == 0)
    check("with a finite stake: joint cost <= sum of single costs at half the stake each", upper == 0)



if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    if FAIL:
        raise SystemExit(FAIL)
