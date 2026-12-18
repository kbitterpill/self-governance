"""Exact polynomial checks for the low-return examples.

Python 3.12 standard library. No floating arithmetic, external files or
stationary-point search. Run python3 -I -B scalar_check.py.
"""
from fractions import Fraction as F
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Enable assertions")


def times(*polys):
    out = [F(1)]
    for p in polys:
        z = [F(0)] * (len(out)+len(p)-1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                z[i+j] += a*b
        out = z
    return out


def poly(c, d, j):
    """c + d t^j, in increasing powers of t."""
    return [c] + [F(0)]*(j-1) + [d]


def at(p, t):
    v = F(0)
    for c in reversed(p):
        v = v*t + c
    return v


def divide_at_one(p):
    """Divide p by t-1."""
    assert sum(p) == 0
    return [sum(p[i+1:]) for i in range(len(p)-1)]


def bernstein(p, a, b):
    """Bernstein coefficients on [a,b], times one positive common integer."""
    assert a < b and type(a) is F and type(b) is F
    n = len(p)-1
    h = [(b-a)**j*sum(comb(i, j)*p[i]*a**(i-j) for i in range(j, n+1))
         for j in range(n+1)]
    v = [sum(h[j]*comb(i, j)/comb(n, j) for j in range(i+1)) for i in range(n+1)]
    assert v[0] == at(p, a) and v[-1] == at(p, b)
    scale = lcm(*(x.denominator for x in v))
    return [x.numerator*(scale//x.denominator) for x in v]


def positive(v, budget=90):
    """Prove strict positivity on the closed interval by exact subdivision."""
    if min(v) > 0:
        return
    assert v[0] > 0 and v[-1] > 0 and budget > 0
    left, right = [], []
    # Half-interval Bernstein vectors via de Casteljau. Multiply each
    # resulting vector by 2^degree to avoid any rounding.
    while v:
        left.append(v[0] << (len(v)-1))
        right.append(v[-1] << (len(v)-1))
        v = [u+w for u, w in zip(v, v[1:])]
    positive(left, budget-1)
    positive(right[::-1], budget-1)


def region(p, a, b, sign):
    assert sign in (-1, 1)
    positive(bernstein([sign*c for c in p], a, b))


def crossing(p, a, b, sign):
    """Exactly one simple zero and sign immediately to its right."""
    v = bernstein([sign*c for c in p], a, b)
    assert v[0] < 0 < v[-1] and all(u < w for u, w in zip(v, v[1:]))


def root4(x):
    """Enclose a nonnegative fourth root by exact bisection."""
    assert 0 <= x < 16
    l, r = F(0), F(2)
    for _ in range(90):
        h = (l+r)/2
        if h**4 <= x:
            l = h
        else:
            r = h
    assert l**4 <= x < r**4
    return l, r


def bracket(p, lo, hi, sign):
    """Return an inner interval in t whose fourth powers are between lo and hi."""
    a, b = root4(lo)[1], root4(hi)[0]
    assert lo < a**4 < b**4 < hi
    crossing(p, a, b, sign)
    return a, b


D = F("0.97")
R0 = F("1.04")


def model(beta, R=R0):
    eta, lam = beta*D, (1-beta)*D
    assert F(0) < beta < 1 and D*R > 1 and D**4*R**3 < 1
    assert eta*(R-1) < 1-D
    M = (eta*R)**4
    Q = 1+M/R
    K = R-M*(R-1)
    A = poly(1-eta, -lam, 3)
    Z = poly(1, eta*(1-D)-D, 3)
    den = poly(1, -D, 3)
    C = poly(R, -1, 4)
    E = poly(R**2, -1, 4)
    # t=x^(1/4), s=3/4. Compare fourth powers of positive quantities.
    left = times(*([A]*4 + [C]*3))
    for i, v in enumerate(times(*([den]*4))):
        left[i] -= (R-1)**3 * v
    right = [R**3*v for v in times(*([Z]*4 + [C]*3))]
    for i, v in enumerate(times(*([den]*4 + [E]*3))):
        right[i] -= Q*v
    assert len(left) == len(right) == 25
    assert 1 < K < R
    return left, right, K


def absent(beta, R=R0):
    left, right, K = model(beta, R)
    region(divide_at_one(left), F(1), root4(K)[1], -1)
    region(right, root4(K)[0], root4(R)[1], -1)


def possible(beta, R, x):
    left, right, K = model(beta, R)
    assert K < x < R
    region(right, *root4(x), 1)


def threshold():
    # In both cases, the lower parameter excludes all interior growth
    # factors and the upper has a strictly profitable scalar witness.
    lo, hi = F(".68777611249395"), F(".68777611249396")
    absent(lo)
    possible(hi, R0, F("1.03311872066988"))
    print("At R=1.04     .68777611249395 < critical beta < .68777611249396")
    beta = F(".688")
    lo, hi = F("1.03999751110917"), F("1.03999751110918")
    Rstar = 1+(1-D)/(beta*D)
    assert hi < R0 and D**4*R0**3 < 1 < D**4*Rstar**3
    absent(beta, lo)
    possible(beta, hi, F("1.03310166986137"))
    print("At beta=.688  1.03999751110917 < critical R < 1.03999751110918")


def deviations():
    beta = F(".687")
    absent(beta)
    left, right, K = model(beta)
    x = F("1.0337")
    assert K < x < R0
    region(left, *root4(x), 1)
    region(right, *root4(x), -1)
    print("At .687 the holding comparison passes at x=1.0337, but the full test fails everywhere.")
    left, _, K = model(F(".7"))
    a, b = bracket(left, F("1.02828881753"), F("1.02828881754"), 1)
    assert b**4 < K
    region(divide_at_one(left), F(1), a, -1)
    print("At .7 the first root is in (1.02828881753,1.02828881754) below K.")


def paths():
    beta, R = F(".688"), R0
    left, right, K = model(beta)
    region(divide_at_one(left), F(1), root4(K)[1], -1)
    lo, hi = F("1.03263803562945"), F("1.03263803562946")
    lo2, hi2 = F("1.03356132794102"), F("1.03356132794103")
    a, b = bracket(right, lo, hi, 1)
    c, d = bracket(right, lo2, hi2, -1)
    assert K < lo < hi < lo2 < hi2 < R
    region(right, root4(K)[0], a, -1)
    region(right, b, c, 1)
    region(right, d, root4(R)[1], -1)
    print("At .688 the two interior roots are in")
    print("(1.03263803562945,1.03263803562946) and (1.03356132794102,1.03356132794103).")
    M = (beta*D*R)**4
    qlo, qhi = (M*R+lo)/(R+M), (M*R+hi)/(R+M)
    phi_lo, phi_hi = lo*(M+R-hi)/(M*R), hi*(M+R-lo)/(M*R)
    assert F("1.00150928097") < qlo < qhi < F("1.00150928098")
    assert F("1.02442292082") < phi_lo < phi_hi < F("1.02442292083")
    slope4 = M*(R-phi_lo)/(R*phi_lo-hi)*((R+M/beta)/(R+M))**4
    assert R*phi_lo > hi and 0 < slope4 < F(".625")**4
    print("The first root has 1.00150928097 < q < 1.00150928098,")
    print("1.02442292082 < phi < 1.02442292083 and derivative ratio below .625.")
    # The linear rule solves r = (eta R + lambda r)^4.
    p = times(*([poly(beta*D*R, (1-beta)*D, 1)]*4))
    p[1] -= 1
    l, u = F(".54265107961511"), F(".54265107961512")
    crossing(p, l, u, -1)
    region(p, F(0), l, 1)
    region(p, u, R, -1)
    assert F(".00221414834") < l**10 < u**10 < F(".00221414835")
    assert F("1.37873619107") < lo**10 < hi**10 < F("1.37873619108")
    assert F("622.69368") < (lo/u)**10 < (hi/l)**10 < F("622.69369")
    print("The linear rule has .54265107961511 < r < .54265107961512.")
    print("At date 10, .00221414834 < r^10 < .00221414835, 1.37873619107 < x^10 < 1.37873619108.")
    print("622.69368 < (x/r)^10 < 622.69369.")


def boundary():
    eta = (1-D)/(R0-1)
    lam = D-eta
    assert eta/D == F(75,97) and 2*lam/(1+lam) == F(22,61)
    # R=R_*=3, beta=delta=1/2, gamma=2/5, s=3/5.
    # The equality curvature is exactly 2*lambda/(1+lambda).
    d, beta, R = F(1,2), F(1,2), F(3)
    eta, lam = beta*d, (1-beta)*d
    assert eta*(R-1)==1-d and 2*lam/(1+lam)==F(2,5) and d**5*R**3 < 1
    t=F(26,25)
    x=t**5
    assert 1 < x < R and (R-x)**2 > (R-1)**2*(eta*R)**5
    assert (1-eta-lam*t**3)**5*(R-x)**3 > (1-d*t**3)**5*(R-1)**3
    print("At R=R_*=3, beta=delta=1/2, gamma=2/5 the test succeeds at x=(26/25)^5.")


if __name__ == "__main__":
    threshold()
    deviations()
    paths()
    boundary()
