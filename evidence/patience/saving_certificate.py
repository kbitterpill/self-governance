"""Private arithmetic certificate for Five saving thresholds and Five fallbacks.
Python 3.10+. Run python3 -I -B saving_certificate.py. No imports outside stdlib.
The checker encloses constants used in the written arguments. It does not
test a grid of actions, assume finite wealth or formalize equilibrium.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

if not __debug__:
    raise SystemExit("Run without -O, the inequalities are assertions.")

# Outward fixed-point bounds. All arithmetic below the printing layer is integer.
N = 10**72


def ceildiv(a, b):
    return -((-a) // b)


class I:
    def __init__(self, x):
        assert not isinstance(x, float)
        x = F(x) * N
        self.lo = x.numerator // x.denominator
        self.hi = ceildiv(x.numerator, x.denominator)

    @classmethod
    def box(cls, left, right):
        assert left <= right
        obj = cls.__new__(cls)
        obj.lo, obj.hi = left, right
        return obj

    def __add__(self, other):
        b = iv(other)
        return I.box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return I.box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        b = iv(other)
        p = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return I.box(min(p) // N, ceildiv(max(p), N))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = iv(other)
        assert b.lo > 0, b
        return self * I.box(N*N // b.hi, ceildiv(N*N, b.lo))

    def __rtruediv__(self, other):
        return iv(other) / self

    def __lt__(self, other):
        return self.hi < iv(other).lo

    def __gt__(self, other):
        return self.lo > iv(other).hi

    def __repr__(self):
        # Presentation only.
        return f"[{self.lo/N:.15g}, {self.hi/N:.15g}]"


def iv(x):
    return x if isinstance(x, I) else I(x)


def box(l, r):
    return I.box(iv(l).lo, iv(r).hi)


def inside(x, l, r):
    assert iv(l) < x < iv(r), (x, l, r)


def report(name, x, l, r):
    inside(x, l, r)
    print(f"{name:<24} ({l}, {r})")


# log x = k log 2 + 2 atanh((w-1)/(w+1)), x=2^k w, 1<=w<=2.
# Through degree 159. For |z|<=1/3 the omitted absolute error
# 2*(1/3)^161/(1-1/9) is below 1/N. Round out once more.
assert 18*N < 8*3**161


def small_log(num, den):
    assert den <= num <= 2*den
    if num == den:
        return I(0)
    z = I(F(num-den, num+den))
    zz = z*z
    lo, hi = 0, 0
    for j in range(159, 0, -2):
        lo = (2*N)//j + (lo * zz.lo)//N
        hi = ceildiv(2*N, j) + ceildiv(hi * zz.hi, N)
    return z * I.box(lo, hi) + I.box(0, 1)


LOG2 = small_log(2, 1)


@lru_cache(None)
def log_bound(x):
    assert x > 0
    n, d, k = x, N, 0
    while n < d:
        n *= 2
        k -= 1
    while n > 2*d:
        d *= 2
        k += 1
    return k*LOG2 + small_log(n, d)


def log(x):
    x = iv(x)
    return I.box(log_bound(x.lo).lo, log_bound(x.hi).hi)


def exp(x):
    # Positive Taylor series at x/8, <=1. Remainder through 60
    # at most 3/61! < 1/N. Undo scaling by three squarings.
    assert 3*N < factorial(61)
    x = iv(x)
    if x < 0:
        return 1/exp(-x)
    assert 0 <= x.lo <= x.hi <= 8*N
    p = I(1)
    for j in range(60, 0, -1):
        p = 1 + p*x/(8*j)
    p = p + I.box(0, 1)
    for _ in range(3):
        p = p*p
    return p


def bisect(f, l, r, digits):
    # Endpoint signs plus continuity give existence. Uniqueness is analytic.
    l, r = iv(l).lo, iv(r).hi
    pos = f(I.box(l, l)) > 0
    if not pos:
        assert f(I.box(l, l)) < 0
    assert (f(I.box(r, r)) < 0 if pos else f(I.box(r, r)) > 0)
    while r-l > N//10**digits:
        m = (l+r)//2
        val = f(I.box(m, m))
        assert val < 0 or val > 0, (l, r, val)
        if (val > 0) == pos:
            l = m
        else:
            r = m
    return I.box(l, r)


a, d, b = I('1.6'), I('.7'), I('.13')
e, h, k = b*d, 1/(1-d), 1-1/a
p = 1 + e*h
M = 1/(a-1) - e*h
C = d*h - 1/(a-1)
D = h*(log(1-d)-log(k)+d*h*log(a*d))
r0 = a*(p-1)/p
H = h*log(k)
inside(D, '.1376', '.1377')
assert e*D < I('.013') and d+e*C/M < 1
ell = C/d
J = (C+d)/(M-e)
theta = d+e*J
assert theta < 1 and theta + J*I('.185') < 1 and J*M-theta < ell
assert I('.8')*exp(I('.145'))<1 and 1/(1-I('.2')/(a*exp(I('.138'))))-p>I('-.185')
assert exp(D/ell) * I('.8') < 1
assert 1/(1-I('.2')/(a*exp(D)))-p > I('-.185')


def cons(r):
    return log((1-r/a)/k)


def gain(r):
    return cons(r)+e*h*log(r)


def grow(r):
    return gain(r)+e*h*(cons(r)+d*h*log(r))


G = gain(r0)
inside(G, '.41625', '.41627')
crit = -G/e
inside(crit, '-4.575', '-4.574')
assert gain(I('.04')) < I('-.02')


class Cell:
    # Absolute value function s*log(x-m)+c on a right-continuous cell.
    def __init__(self, m, s, c):
        self.m, self.s, self.c = map(iv, (m, s, c))
        self.r = e*self.s/(1+e*self.s)

    def y(self, x):
        return self.m+(a*x-self.m)*self.r

    def start(self, y):
        return (self.m+(y-self.m)/self.r)/a

    def V(self, y):
        return self.c+self.s*log(y-self.m)

    def v(self, y):
        return self.V(y)-H-h*log(y)

    def fixed(self, y):
        return Cell(y/a, 1, d*self.V(y))

    def interior(self):
        q = self.r
        return Cell(self.m/a, 1+d*self.s,
                    log(1-q)+d*self.c+d*self.s*log(a*q))

    def f(self, x, y=None):
        if y is None:
            y = self.y(x)
        return gain(y/x)+e*self.v(y)


c0 = Cell(1/a, 1, d*H)
c1 = c0.interior()
c2 = c1.interior()
t1 = c0.start(I(1))
t2 = bisect(lambda x: c0.f(x)-c1.f(x), 15, 17, 55)
t3 = bisect(lambda x: c1.f(x)-c2.f(x,t2), 43, 45, 49)
c3 = c2.fixed(t2)
t4 = c2.start(t2)
c4 = c2.interior()
Q = bisect(lambda x: c2.f(x)-c3.f(x,t3), 88, 89, 43)
c5 = c3.fixed(t3)
T = bisect(lambda x: c3.f(x,t3)-c5.f(x,Q), 156, 157, 38)
c6 = c5.fixed(Q)
t7 = bisect(lambda x: c5.f(x,Q)-c6.f(x,T), 275, 276, 33)

for i,(x,l,u) in enumerate([
        (t1,'3.20054','3.20056'),(t2,'15.89416','15.89418'),
        (t3,'43.96822','43.96824'),(t4,'59.01443','59.01445'),
        (Q,'88.33976','88.33978'),(T,'156.64285','156.64287'),
        (t7,'275.26005','275.26007')],1):
    report('t'+str(i),x,l,u)

# Ordered cell envelope. Strict interior and endpoint choices at switches.
inside(c0.y(t2),1,t1)
inside(c1.y(t2),t1,t2)
inside(c1.y(t3),t1,t2)
assert c2.y(t3)<t2 and t3<t4<Q
inside(c2.y(Q),t2,t3)
assert c3.y(T)<t3 and c5.y(t7)<Q and c6.y(t7)<T
assert c4.y(T)<t4
assert c4.f(T,t4) < c3.f(T,t3)-I('.04')
assert c2.v(t2)>c1.v(t2) and c3.v(t3)>c2.v(t3)
assert c5.v(Q)>c4.v(Q) and c6.v(T)>c5.v(T)

# Log slope of a fixed-action gap is r/(a-r) - e*h at r=y/x.
# All used interior affine actions have positive intercept. Their ratios fall.
for s,l in [(c0,t1),(c1,t2),(c2,t4)]:
    assert s.y(l)/l < r0
assert t2/t3 < r0
assert Q < t3/r0 < T < Q/r0 < t7
assert c0.f(t1)>I('.4') and c0.f(t2)>I('.18')
assert c1.f(t3)>I('.04') and c2.f(t4)>I('.02')
inside(c2.f(Q),'-.013','-.0129')
inside(c5.f(T,Q),'-.007','-.0069')
inside(c3.f(t3/r0,t3),'.0067','.0068')
inside(c5.f(Q/r0,Q),'.0367','.0368')
assert c5.f(t7,Q)>I('.032')
for z in [c1.y(t3)/t3, t2/t4, c2.y(Q)/Q, t3/T, Q/t7, Q/340]:
    assert z>I('.2')
for z in [1/t1, c1.y(t2)/t2, t2/t3, t3/Q, Q/T]:
    assert z<I('.8')
assert c5.f(I(340),Q)>I('.015')

A = bisect(lambda x:c2.f(x),77,78,32)
B = bisect(lambda x:c3.f(x,t3),99,100,32)
R = bisect(lambda x:c3.f(x,t3),143,144,32)
U = bisect(lambda x:c5.f(x,Q),161,162,32)
roots = (A,B,R,U)
for i,(x,l,u) in enumerate([
        (A,'77.77906','77.77907'), (B,'99.05855','99.05856'),
        (R,'143.32989','143.32991'), (U,'161.50514','161.50515')],1):
    report('cutoff '+str(i),x,l,u)
assert B/A>U/R
report('fixed fallback factor',B/A,'1.2735889','1.2735890')

# Infinite staircase. State is ratio r_i, value increment j_i and
# normalized excess v_i at t_i. The next price at t_(i+1) uses v_i.
def advance(x, j, v):
    den = exp(e*j)-1
    y = (1+(1-1/x)/den)/a
    l = log((x-1)/(a*x-1))-log(den)+d*j
    w = d*v+cons(1/y)-d*h*log(y)
    return y,l,w


x,j,v = T/Q,c6.V(T)-c5.V(Q),c6.v(T)
assert I('1.75')<x<2
assert 4 < 1/a+(1-1/(a*I('1.75')))/(a*e)
# Cell 5 has a different preceding target, t3.
assert t7 < c5.start(Q)
for n in range(7,28):
    x,j,w = advance(x,j,v)
    inside(x,'1.75',2)
    assert gain(1/x)+e*v>I('.03')
    inside(w,'-3.5','-3.1')
    if n==7:
        inside(x*T,'275.26005','275.26007')
        t7a = x*T
        w7 = w
    if n==8:
        t8 = x*t7a
        w8 = w
        inside(t8,503,504)
    if n==9:
        assert x*t8>920
    v=w

xl,xh,jl,jh,vl,vh=map(I,('1.9718','1.97201','2.26329','2.263373','-3.283','-3.281'))
assert xl<x<xh and jl<j<jh and vl<v<vh
# The first component rises with x and falls with j. The second
# rises with both. Its j derivative is d-e/(1-exp(-ej)).
assert d-e/(1-exp(-e*jl))>0
for X in (xl,xh):
    for Y in (jl,jh):
        Z,L,_=advance(X,Y,vl)
        assert xl<Z<xh and jl<L<jh
rr=box(xl,xh)
ww=box(vl,vh)
assert vl < d*ww+cons(1/rr)-d*h*log(rr) < vh
assert gain(1/rr)+e*ww>I('.09')
inside(log(rr),'.678','.680')
mul=rr*exp(I('-.042'))
assert ww+log((mul-1/(a*rr))/(1-1/(a*rr)))-h*log(mul)>crit
assert h>1/(1-1/(a*I('1.75')))
print('Tail box invariant. Tail coverage at most .042 per cell.')

# Public lottery in the interior. Payout to the acting self at y is
# exactly the excess they could get by choosing Q under the falling rule.
def price(y):
    return c5.f(y,Q)


def low(y):
    return (price(y)-(1-b)*cons(A/y))/b


def J1(y):
    return Q/(a*y-Q)-(1-b)*A/(a*y-A)


def row(x,y):
    return gain(y/x)+e*low(y)


def slope(x,y):
    return e+d*J1(y)-y/(a*x-y)


assert T<250<t7 and A<T
assert h>1/(1-t3/(a*Q))
assert J1(T)<e*h
assert G+e*low(T)<I('.041')
assert G+e*c5.v(Q)<I('.037')
# On [T,250], A/y spans the maximum of gain, so check endpoints for
# the upper continuation. For the lower one use the unconstrained peak.
assert gain(A/T)>I('.39') and gain(A/250)>I('.39')
assert G+e*c4.v(A)<I('-.06')
assert price(T)>I('-.007') and price(I(250))>0
assert c3.f(I(150),t3)<0 and R<150<T<U

# The unique maximizer on [T,250] for 710<=x<=820 is interior.
assert slope(I(600),T)>0 and slope(I(760),I(250))<0
assert 250/I(600)<1
assert c5.f(I(600))<I('-.07')
inside(c5.y(I(600)),Q,T)
assert row(I(760),I(180))>I('-.01')
assert slope(I(710),T)>0 and slope(I(820),I(250))<0


def maximizer(x):
    return bisect(lambda y:slope(x,y),T,250,20)


def envelope(x):
    return row(x,maximizer(x))


assert 250/I(710)<r0
assert 1/(2*a-1)>e*(h+1)
assert I('.2')<r0<I('.8')
assert 1/I(2)<I('.8')
assert envelope(I(710))>0 and envelope(I(711))<0
Z = bisect(envelope,710,711,11)
report('cutoff 5',Z,'710.26924','710.26926')
Y = box(maximizer(I.box(Z.lo,Z.lo)),maximizer(I.box(Z.hi,Z.hi)))
report('binding balance',Y,'173.74226','173.74228')
assert row(I(340),Y)>I('.004') and Y/Z>I('.2') and Y/340<I('.8')
inside(c5.y(I(710)),Q,T)
assert c5.f(I(710))<I('-.1')
assert envelope(I(820))<I('-.018')
assert grow(I('1.01'))>I('-.012') and G-e*I('4.72')<I('-.013')


# Large punishments. At y>=250 a lottery delivers current gain .045.
P = I('.045')
v820=w8+log((820-t7a/a)/(t8-t7a/a))-h*log(820/t8)
for target,L,Hmax,base in [
        (A,I(250),I(1000),c4.v(A)),
        (I(150),I(1000),I(2800),c5.v(I(150))),
        (I(820),I(2800),I(8200),v820),
        (I(1),I(10),I(10),I('-3.1'))]:
    r1,r2=target/Hmax,target/L
    assert gain(r1)>P and gain(r2)>P
    peak=G if r2>r0 else gain(r2)
    assert r2>r0 or r2<r0
    assert peak+e*base<P
    assert (P-(1-b)*cons(r2))/b<I('-4.72')

# No public lottery. At Q from below, choosing anything >=A gives an
# excess value above -1.32. Such a continuation costs too much at T.
assert (I('-.013')-(1-b)*cons(A/Q))/b>I('-1.32')
assert h*log(A/Q)-I('1.32')>c5.v(Q)
assert c6.f(I(820),T)>I('.014')>e*D
print('At 820, deterministic failure and 1 percent growth with a public draw.')

# The logarithmic covering calculation. A mark is log origin + 3.215.
# A useful punishment has centered value below crit. Endpoints where
# values jump may use right limits because deviations approach from above.
for cell,start in [(c0,I(1)),(c1,t1),(c2,t2),(c3,t3),(c4,t4),(c5,Q),(c6,T)]:
    # Strict monotonicity on the open cell. On the first, the slope
    # bound holds even at 1 as d*a>1.
    assert cell.s/(1-cell.m/start)<h
assert c0.v(t1)>crit and c1.v(t2)>crit and c6.v(U)>crit
for cell,x in [(c2,'3.215'),(c3,'3.819'),(c5,'4.689')]:
    assert cell.v(exp(I(x)))>crit
assert t2<exp(I('3.215'))<t3<exp(I('3.784'))
assert t3<exp(I('3.819'))<t4<Q<exp(I('4.482'))
assert Q<exp(I('4.689'))<T<exp(I('5.055'))
lengths=[log(z) for z in roots]
for i,right in enumerate(['1.139','1.267','1.751','1.840']):
    assert I(right) < lengths[i]/4-I('.003')+I('.600')
for length,l,u in zip(lengths,('4.353','4.595','4.965','5.084'),
                       ('4.354','4.596','4.966','5.085')):
    inside(length,l,u)
assert I('1.598')/I('5.084')<I('.315')
assert I('1.573')/I('5.084')<I('.31')
assert I('1.509')/I('4.965')<I('.31')
assert I('1.232')/I('4.353')<I('.31')
assert I('.042')/I('.678')<I('.062')
assert 3*I('.31')+I('.062')<1

# Charge two thirds of a short gap's spare length to its successor,
# one third to its predecessor. The proof uses .003 slack per gap.
e0=I('.003')
def credit(x):
    return I('1.088')-e0-x
third=credit(I('.6'))/3
assert I('1.24')-I('1.088')+e0<third
assert I('1.267')-I('1.148')+e0<third
assert I('1.267')-I('1.088')+e0<2*credit(I('.6'))/3
assert I('1.474')-I('1.088')+e0<credit(I('.6'))
assert I('1.84')-I('1.241')+e0<2*credit(I('.366'))/3+third
assert I('1.84')-I('1.088')+e0<2*credit(I(0))/3+third

# Five cyclic policies. Verify phases by direct interval arithmetic.
words=('111112','11122','111','12','3')
phases=[]
for word in words:
    shift=sum((lengths[int(q)-1] for q in word),I(0))
    while shift>lengths[3]:
        shift=shift-lengths[3]
    inside(shift,0,lengths[3])
    phases.append(shift)
for u,v in zip(phases,phases[1:]+[phases[0]+lengths[3]]):
    inside(v-u,'.96','1.11')
assert exp(I('.96'))*I('43.9')>111
assert exp(I('1.11'))*26<88 and exp(I('1.11'))*I('46.5')<156
assert t2<26<I('43.9')<t3<I('46.5')<t4<88<Q<111<156<T<U
for cell,z in [(c2,26),(c3,I('46.5')),(c5,111)]:
    assert G+e*cell.v(iv(z))<I('-.003')
assert grow(I('1.002'))>I('-.003')
print('Five cyclic rules cover the tail. All enclosures passed.')
