"""Exact checks for the payoff frontier. Python >=3.10 and SymPy. No model simulation."""
import sympy as sp
from sympy import Rational as q

X, a, m, u, v = sp.symbols("X a m u v")
d = 1/(1+a)
L, b, G = 2*a*d, a/2, q(3,2)
D, Q, A, E, R = X-b, X+b, X-a, X-L, 4-2*X
H = E*(Q*m-A) - L*D*m**2
J = a*(X-1) + (X-1-2*m)*(D-m*A)
M = 2*(1-d*d)
P = -(10*a+2)*X**3+(3*a*a+38*a+3)*X**2-(11*a*a+35*a)*X+10*a*a
f3 = a**5+3*a**4+2*a**3+14*a*a+5*a-41


def same(left, right):
    assert sp.cancel(left-right) == 0, sp.factor(left-right)


def box_coefficients(polynomial, x, y, x0, x1, y0, y1):
    p = sp.Poly(polynomial, x, y)
    dx, dy = p.degree(x), p.degree(y)
    out = 0
    for (i, j), coefficient in p.terms():
        out += coefficient*(x0+x1*u)**i*(1+u)**(dx-i)*(y0+y1*v)**j*(1+v)**(dy-j)
    return sp.Poly(out, u, v)


def prove_core():
    # Sections 4 and 6. The resultant is a product of J at the two roots.
    same(H.subs(m,1), a*(3*X*a-X-4*a)/(2*(1+a)))
    same(sp.diff(J,m).subs(m,1), -(2-X)**2-(a-1)*(4-X))
    integer_H = sp.cancel(2*(1+a)*H)
    integer_J = sp.expand(2*J)
    res = sp.resultant(integer_H, integer_J, m)
    Z = sp.cancel(res / (a*(X-a)))
    box = box_coefficients(Z, X, a, q(77,50), q(5,3), 1, q(157,100))
    assert (box.degree(u),box.degree(v)) == (5,4)
    assert len(box.coeffs()) == 30
    assert min(box.coeffs()) == q(1548952197,976562500)
    print("J resultant: all 30 coefficients positive; smallest",min(box.coeffs()))
    first = -3800*a**2+20713*a-17787
    second = 625*a**4-1250*a**3-8246*a**2+26642*a-17787
    same(H.subs(m,q(2,3)).subs(X,q(77,50)),first/(22500*(1+a)))
    same(H.subs(m,b/L).subs(X,q(77,50)),second/(10000*(1+a)))
    for f, lo in [(first,q(11,10)),(second,q(101,100))]:
        for h in (f,sp.diff(f,a)):
            assert sp.Poly(h,a).count_roots(lo,q(31,20)) == 0 and h.subs(a,lo) > 0
    same((L/3-(1+a)*E-b+L).subs(X,a), -a*(6*a**2+3*a-19)/(6*(1+a)))
    same((1+a)*H.subs(m,R),P)
    same(H.subs(m,R).subs(X,M), 2*a*a*f3/(1+a)**7)
    same((4*d*D+L*D/Q-G).subs(X,G), (27-11*a*a)/(2*(1+a)*(3+a)))
    a1 = sp.sqrt(q(27,11))
    a2 = (sp.sqrt(465)-3)/12
    assert q(156,100) < a1 < q(157,100)
    assert q(154,100) < a2 < q(155,100)
    assert f3.subs(a,q(123,100)) < 0 < f3.subs(a,q(124,100))
    assert a2 < M.subs(a,q(123,100)) < M.subs(a,q(124,100)) < q(5,3)
    assert q(1,4)+q(113,60)*q(39,100)<1
    print("Axis equations, endpoint and transition signs verified.")



def prove_staircase():
    for sign in [sp.diff(P,X),sp.diff(P,a)]:
        box=box_coefficients(sign,X,a,q(159,100),q(5,3),1,q(124,100))
        assert all(c>0 for c in box.coeffs()) and len(box.coeffs())==(box.degree(u)+1)*(box.degree(v)+1)
    assert P.subs({a:q(124,100),X:q(159,100)})<0
    assert P.subs({a:q(209,200),X:q(163,100)})<0
    same(P.subs(X,q(5,3)),25*(a-1)/27)
    # Only the signs matter in the first equation, so include all rational factors.
    psi=sp.cancel(2*(1+a)**2*(R*L*(R*Q-E)-E*(Q-L)))
    pin=sp.cancel(4*(X-2)*(a+1)*(Q*(a+A/R)-2*(a*A/R+L*D)))
    p1=1056*a**8+3376*a**7-9535*a**6-63106*a**5-108345*a**4-5708*a**3+142975*a**2+78014*a-17671
    pi=264*a**5+99*a**4-1992*a**3-762*a**2+2760*a-353
    same(sp.resultant(P,psi,X),-64*a**4*p1)
    same(sp.resultant(P,pin,X),2*a**4*(a-2)*(a-1)*(2*a-9)*pi)
    assert sp.Poly(p1,a).count_roots(q(209,200),q(124,100))==0
    assert sp.Poly(pi,a).count_roots(1,q(209,200))==1
    assert sp.Poly(pi,a).count_roots(1,q(101,100))==1
    z=(3*sp.sqrt(33)-11)/16
    slope=(32*z+22)/(2*(2*z+1))/(1-z*(4*z+8*z*(1-z)**2/(1+2*z)**2))
    assert sp.simplify(slope- q(5654,293)-q(2978,879)*sp.sqrt(33))==0
    print("Cubic root, threshold resultants and initial gain slope verified.")


if __name__ == "__main__":
    prove_core()
    prove_staircase()

