"""Compute the two terms of the limiting price-list coefficient.

The numerical checks use mpmath. They compare the two scalar integrals
with their closed forms and verify the renewal equalities at multiple
shifts including the exceptional one-cutoff case.
"""
import mpmath as m

m.mp.dps = 95
phi = lambda x: m.exp(-x*x/2)/m.sqrt(2*m.pi)
cdf = lambda x: m.erfc(-x/m.sqrt(2))/2
loss = lambda x: phi(x) + x*cdf(x)


def renewal(x):
    if x < 0:
        return m.mpf(0)
    return sum((-1)**j*(x-j)**j/m.factorial(j)*m.exp(x-j)
               for j in range(int(m.floor(x))+1))


def coefficient(q, check=True):
    if q == 0:
        return m.mpf('.5'), m.mpf(0)
    R = 1/renewal(q)
    f = lambda x: R*renewal(x)
    A = 1-f(q-1)
    B = A if q >= 2 else m.mpf(1)
    K = 1-q*R
    gamma = R/(1-R)
    root = m.findroot(lambda b: b-gamma*loss(-b),(0,1))
    assert root > 0
    J, beta = m.mpf('.5'), gamma*cdf(-root)/2
    if check:
        for shift in [m.mpf(0),m.mpf('.01'),m.mpf('.35'),m.mpf('.99'),m.mpf(1)]:
            x = [shift+j for j in range(q)]
            y = [m.mpf(0)] + [f(t) for t in x]
            score = sum((y[j+1]-y[j])*f(q-x[j]) for j in range(q))
            assert abs(score-q*R)<m.mpf('1e-35')
        direct = m.quad(lambda t: gamma*loss(-t)*(1+gamma*cdf(-t)), [root,1,3,7,20])
        assert abs(direct-beta)<m.mpf('1e-35')
        # derivative from the left of the last rank segment
        h = m.mpf('1e-14')
        assert abs((1-f(q-h))/h-B)<m.mpf('1e-12')
    return K*K*J/A, K*K*beta/B


if __name__=="__main__":
    J = m.quad(lambda t: loss(-t)*cdf(t), [-20,-7,-3,0,3,7,20])
    assert abs(J-.5)<m.mpf('1e-35')
    print('L     last price    previous price       total')
    for L in [1,2,3,4,5,6,7,8,9,10,20,50]:
        a,b=coefficient(L-1)
        print(f"{L:<3} {float(a):14.10f} {float(b):14.10f} {float(a+b):14.10f}")
