"""Exact comparisons for 'When can saving survive?' and 'The return at which saving starts'.

Python 3 standard library, no floating point. Fourth roots are enclosed by
integer square roots twice. Global exclusions use the derivative-shape proof
in the note, not a dense grid. Run python3 -I -B low_return_check.py.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __post_init__(self):
        assert isinstance(self.lo, F) and isinstance(self.hi, F)
        assert self.lo <= self.hi

    def __add__(self, other):
        o = interval(other)
        return I(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        o = interval(other)
        vals = [a*b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(vals), max(vals))
    __rmul__ = __mul__

    def inverse(self):
        assert self.lo > 0
        return I(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        return self * interval(other).inverse()

    def __rtruediv__(self, other):
        return interval(other) * self.inverse()

    def pos(self):
        return self.lo > 0

    def neg(self):
        return self.hi < 0


def interval(a):
    if isinstance(a, I):
        return a
    assert isinstance(a, (int, F))
    return I(F(a), F(a))


def fourth_root(a):
    a = interval(a)
    assert a.lo >= 0
    scale = 10**45
    def low(x):
        n = isqrt(isqrt((x.numerator * scale**4) // x.denominator))
        assert F(n, scale)**4 <= x < F(n+1, scale)**4
        return n
    return I(F(low(a.lo), scale), F(low(a.hi)+1, scale))


def power(a):
    a = interval(a)
    return fourth_root(a*a*a)


R = F(26, 25)
B = R - 1
d = F(97, 100)
z = 1 / R
assert R * d > 1 and (1 - d * power(R)).pos()
assert z*z + z > 1 and z > F(1, 2)  # monotone psi on both pieces


def model(beta):
    E = beta*d
    assert E * B < 1 - d
    M = (E*R)**4
    K = R - M*B
    Q = 1 + M/R
    assert 1 < K < R

    def P(x, left=False):
        """H/(R−x)^s. left=True extends the holding-only comparison."""
        x = interval(x)
        C = R - x
        X = power(x)
        if left or x.hi <= K:
            return 1 + E*(X-1)/(1-d*X) - power(B/C)
        assert x.lo >= K
        A = (R*R-x)/(R*C)
        return 1 + E*(1-d)*X/(1-d*X) - fourth_root(Q)*power(A)

    def slope(x):
        """Derivative P'(x)/s."""
        assert 1 <= x < R
        C = R-x
        X = power(x)
        lead = E*(1-d) / (fourth_root(x)*(1-d*X)*(1-d*X))
        if x <= K:
            return lead - power(B)/(C*power(C))
        A = (R*R-x)/(R*C)
        return lead - B * fourth_root(Q/A)/(C*C)

    assert P(1).lo <= 0 <= P(1).hi and slope(1).neg() and slope(K).pos()
    return M, K, P, slope


def root_bracket(f, lo, hi, steps):
    """Bracket a zero of a continuous function, negative on the left."""
    assert f(lo).neg() and f(hi).pos()
    for _ in range(steps):
        x = (lo+hi)/2
        a = f(x)
        if a.neg():
            lo = x
        else:
            assert a.pos()
            hi = x
    assert f(lo).neg() and f(hi).pos()
    return I(lo, hi)


def certificate():
    # A maximum at x>1 of the extended holding-only payoff does not suffice.
    M, K, P, slope = model(F("0.687"))
    assert P(F("1.0337"), left=True).pos()
    assert P(F("1.0337")).neg()

    # With z above the golden-ratio cutoff, P decreases, increases,
    # then decreases. The maximal interior peak lies in this bracket.
    lower = F("0.68777611249")
    upper = F("0.68777611250")
    M, K, P, slope = model(lower)
    assert P(K).neg()
    peak = root_bracket(lambda x: -slope(x), F("1.033"), F("1.034"), 55)
    assert F("1.033118720669") < peak.lo < peak.hi < F("1.033118720670")
    assert (P(peak) + F(1, 10**11)).neg()

    M, K, P, slope = model(upper)
    assert (P(F("1.03311872067")) - F(1, 10**11)).pos()

    # A parameter strictly below the paper's example admits a genuine
    # two-piece policy even though its one-step root test fails on (1,K].
    beta = F("0.688")
    M, K, P, slope = model(beta)
    assert P(K).neg()  # with slope(1)<0<slope(K), excludes roots on (1,K]
    x = root_bracket(P, F("1.03263"), F("1.03265"), 48)
    assert F("1.0326380356") < x.lo <= x.hi < F("1.0326380357")
    phi = x*(M+R-x)/(M*R)
    q = (M*R+x)/(R+M)
    assert 1 < q.lo <= q.hi < phi.lo <= phi.hi < x.lo
    assert F("1.00150") < q.lo and q.hi < F("1.00152")
    assert F("1.02442") < phi.lo and phi.hi < F("1.02443")
    ratio = fourth_root(M*(R-phi)/(R*phi-x))*(R+M/beta)/(R+M)
    assert ratio.hi < 1

    linear = lambda r: fourth_root(r)-beta*d*R-(1-beta)*d*r
    r = root_bracket(linear, F("0.54"), F("0.55"), 48)
    assert F("0.5426510796") < r.lo <= r.hi < F("0.5426510797")
    assert F("0.0022141") < r.lo**10 and r.hi**10 < F("0.0022142")
    assert F("1.37873") < x.lo**10 and x.hi**10 < F("1.37874")
    assert 622 < (x.lo / r.hi)**10 and (x.hi / r.lo)**10 < 623

    # Paper's low-return calibration is reproduced by the simpler branch.
    _, K, P, _ = model(F("0.7"))
    assert P(K).pos()
    assert P(F("1.02828")).neg() and P(F("1.02829")).pos()

    # At equality the local threshold 2 lambda/(1+lambda) is exact if R<=2.
    eta = (1-d)/B
    lam = d-eta
    assert eta/d == F(75, 97) and 2*lam/(1+lam) == F(22, 61)
    print("Certified β cutoff in (0.68777611249, 0.68777611250).")
    print("At β=0.688 the ten-period wealth ratio lies strictly between 622 and 623.")
    print("The holding-only comparison gives a false positive at β=0.687.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions with -O.")
    certificate()
