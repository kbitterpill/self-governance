"""Directed rational checks for the standalone analytic proof. Standard library only."""
from fractions import Fraction as Q
from math import comb, factorial, isqrt


if not __debug__:
    raise SystemExit("Run without Python's -O flag.")


def exp_bounds(y, n=20):
    """Positive Taylor series to n with geometric tail, reciprocal if y < 0."""
    if y < 0:
        lo, hi = exp_bounds(-y, n)
        return 1 / hi, 1 / lo
    x = Q(y)
    assert 0 <= x < n+2
    t = s = Q(1)
    for j in range(1, n+1):
        t *= x/j
        s += t
    return s, s + t*x/(n+1)/(1-x/(n+2))


def pi_partial(j):
    # pi/4 = arctan(1/2)+arctan(1/3)
    return sum(Q(4*(-1)**i, (2*i+1)*q**(2*i+1)) for q in [2, 3] for i in range(j+1))


def cf(A, B, h):
    """Set I_h/I_(h-1) to zero."""
    ratio = Q(0)
    for j in range(h-1, 0, -1):
        ratio = j/(A+B*ratio)
    return 1/(A+B*ratio)


pilo, pihi = Q('3.14159'), Q('3.14160')
assert pilo < pi_partial(11) < pi_partial(12) < pihi
assert Q('.69314') < Q(2)*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(6))
assert exp_bounds(Q('.694'))[0] > 2
assert Q('.2821')**2 * 4*pilo > 1 and Q('.399')**2 * 2*pilo > 1
assert Q('.38')**2 * 2*pihi < exp_bounds(-Q(1,66)-Q(1,18))[0]
assert 3*(3-4*Q('.69314'))/4+1/(8*Q('2.34')) < Q('.225')


def entropy():
    t = Q('2.7')
    assert exp_bounds(-t/4+Q(1,32))[1] < 1-Q('.94')/2
    assert Q('.332') < cf(t,1,8) < cf(t,1,9) < Q('.332697')
    assert cf(Q('2.2'),Q('.75'),5) < Q('.405')
    assert 2*(Q('.405')-Q('.332'))==Q('.146')
    assert Q('.94')-Q('.146')/Q('.332') > Q('.50')
    assert 2*Q('.332697')**2 < pilo*Q('.26546')**2
    assert Q('.26546') < exp_bounds(-Q('.5')-Q('5.4')*Q('.153'))[0]
    assert Q('5.4')*Q('.060')-Q('.153')/2 < Q('.25')
    rows = [('2.7','.182','.482','.368','.068'),
            ('1.9','.166','1.194','.136','.150'),
            ('1.55','.192','3.13','.050','.213')]
    for k, row in enumerate(rows,1):
        u, e, cap, pk, pu = map(Q,row)
        assert k*u*u <= t*t
        lo, hi = exp_bounds(-(u-1)*k)
        assert e < lo if k%2 else e > hi
        poly = (1-e)/(u-1)
        for j in range(1,k):
            poly = (Q(k**j, factorial(j))-poly)/(u-1)
        assert poly < cap
        assert exp_bounds(-k)[1] < pk and exp_bounds(-u)[1] < pu
        m = pk*(cap+sum(pu**(k-j)*Q(k**j,factorial(j)) for j in range(k)))
        assert m < Q('.212') < exp_bounds(-Q('1.5437'))[0]
    assert Q('5.4')*Q('.060')-Q('.153')/2-Q('.060') > 0
    assert Q('4.9')*Q('.213') == Q('1.0437')
    print('Stopped entropy constants valid.')


def low(k,r,s,root2pi):
    a = k/(k+2*Q(r))
    assert 0 < s and s*s <= 1-a*a
    d = Q(2*k,9*k+6)+Q(k,12*k+1)
    Z = (1+1/s)*(Q(1,3)+Q(1,36*k)+2*(1+Q(4,9*k))/(9-3/Q(r)))
    ell = a/(1+s)/root2pi
    return ell*(k+Z)/(k+d), ell, Z, d


def low_end():
    rt = Q('2.506')
    assert rt*rt < 2*pilo
    s = Q(10,61)*Q('4.6904')
    assert s*s < 1-Q(39,61)**2 and Q(39,61)/(1+s)/rt < Q('.145')
    _, _, Z, d = low(4,2,s,rt)
    assert d > Q('.27') and Z < Q('1.47')
    assert Q('.153')-Q('.145')==Q('.008')
    assert Q('.060')+Q('.145')*Q('.153')==Q('.082185')
    assert Q('1.20')*Q('.145')==Q('.174')
    assert Q('.174')*Q('.153')==Q('.026622')
    for z in [Q(0), Q('.5')]:
        assert Q('.082185')*z-Q('.174')*z**2+Q('.026622')*z**3 >= 0
        assert -2*Q('.174')+6*Q('.026622')*z < 0
    for k, (sl, cap) in enumerate([('.942','.156'),('.866','.174'),('.8','.190')],1):
        assert low(k,1,Q(sl),rt)[0] < Q(cap)
    z = Q('.577')
    assert 3*z*z < 1
    assert (Q('.153')+Q('.060')*z)*(1+Q('.190')*z)-Q('.190') > Q('.018')
    print('Staggered transfer constants valid.')


def high_end():
    b, d, t, h = map(Q,['1.6','.38','.75','.010'])
    assert 3*Q('.58')**2 > 1 and 1-Q('.58')*b > 0
    assert 8*(6-b*b) > (b+6*Q('.58'))**2
    L = lambda v: d*(1-v/b)**3
    assert Q('.194') < Q('.45')**2
    for v in [Q(0),t]:
        assert 6*d/b*(1+v/Q('.45'))*(1-v/b)**2 > 1
    assert t*t+Q('.194') < (t+2*(L(t)+Q('.003')))**2
    for v in [t,b]:
        assert v**3*(h+L(v)) > Q('.025')
    assert d*Q(3,125) < h < d/27
    assert d*b**3*Q(1,25)*Q(4,5)**4 > Q('.025') > 27*Q('.225')/256
    u = Q('.4691')
    assert u*u > Q('.22') and 11*Q('.302')**2 > 1
    for x, cap in [(Q(0),Q('.139')), (Q('.302'),Q('.1648'))]:
        U = u*(Q('.2821')+h*Q(39,28)+u*x/4)/(1-Q('.399')*u*x)
        assert U < cap < Q('.147')+Q('.060')*x
    assert Q('.153')-Q('.147')==Q('.006') > Q('.004')
    for r, upper, claimed, cap in [(1,'.5','.4096','.023'),(2,'.353554','.301989888','.0042')]:
        z = Q(upper)
        assert 4*r*z*z >= 1
        B = comb(5*r,r) * Q(1,5)**r * Q(4,5)**(4*r)
        assert B == Q(claimed)
        assert (1+r*z*z)*(Q('.153')+Q('.060')*z)-r*B*z > Q(cap)
        assert Q('.060')+r*z*Q('.306')+r*z*z*Q('.180') < r*B
    print('Beta barrier, urn margin and short horizon constants valid.')


def timing():
    # Forward recursion on the live prefix. D is a sum of probabilities of prior
    # exhaustion. U sums expected successes at the next step in those states.
    for k,r in [(1,1),(2,12),(4,1),(8,2),(11,3),(15,4),(39,11),(65,12),(70,3)]:
        n = k+r
        D = U = Q(0)
        dist = {0:Q(1)}
        for i in range(n):
            nxt = {}
            for j, prob in dist.items():
                chance = Q(2*k-j,2*n-i)
                if j >= k:
                    D += prob
                    U += prob*chance
                for jj, inc in [(j,1-chance),(j+1,chance)]:
                    if inc:
                        nxt[jj] = nxt.get(jj,0)+prob*inc
            dist = nxt
        assert U == dist[k]*Q(k*r,2*n)
        assert D*k/n-U == Q(k*r,2*n*(2*k+1))
    print('Independent exhaustion recursion agrees with U1 on test cases.')


entropy()
low_end()
high_end()
timing()
