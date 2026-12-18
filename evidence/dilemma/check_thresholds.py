"""Uniform phase proof and rational enclosures, for the repeated prisoner’s dilemma.
Use Python >= 3.10. Only Python standard library for interval part.
"""
from fractions import Fraction as q
from functools import lru_cache
from math import isqrt


def polynomial(a,x):
    return ((-(10*a+2)*x+(3*a*a+38*a+3))*x-(11*a*a+35*a))*x+10*a*a


class I:
    """Outward decimal rounding at scale S after each arithmetic operation."""
    S = 10**22

    def __init__(self, lo, hi=None):
        if hi is None:
            hi=lo
        assert lo<=hi
        S=I.S
        self.lo=q((S*q(lo))//1,S)
        self.hi=q(-((-S*q(hi))//1), S)

    def __repr__(self):
        return f'[{float(self.lo):.7g}, {float(self.hi):.7g}]'

    def __add__(self,y):
        y=box(y)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __sub__(self,y):
        return self+(-y)

    def __rsub__(self,y):
        return (-self)+y

    def __mul__(self,y):
        y=box(y)
        vals=(self.lo*y.lo,self.hi*y.lo,self.lo*y.hi,self.hi*y.hi)
        return I(min(vals),max(vals))
    __rmul__=__mul__

    def __truediv__(self,y):
        y=box(y)
        assert y.lo*y.hi>0
        return self * I(1/y.hi,1/y.lo)

    def __rtruediv__(self,y):
        return box(y)/self

    def sqrt(self):
        S=I.S
        assert self.lo>=0
        return I(q(isqrt((S*S*self.lo)//1),S),q(isqrt((S*S*self.hi)//1)+1,S))

    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        if n==0: return I(1)
        if n==1: return self
        if n%2: return self * self**(n-1)
        p=self**(n//2)
        return p*p


def box(x):
    return x if isinstance(x,I) else I(x)


@lru_cache(None)
def root(a, digits):
    low=q(163,100)
    high=q(5,3)
    assert polynomial(a,low)<0 and polynomial(a,high)>=0
    for _ in range(4*digits):
        mid=(low+high)/2
        if polynomial(a,mid)<0:
            low=mid
        else:
            high=mid
    return I(low,high)


def data(a, derivatives=False):
    x=I(root(a.hi,I.S.bit_length()//3+1).lo,root(a.lo,I.S.bit_length()//3+1).hi)
    L=2*a/(1+a)
    D=x-a/2
    Q=x+a/2
    r=4-2*x
    v=(x-a)/r
    disc=(Q*Q-4*L*D).sqrt()
    t=(Q-disc)/2
    t2=(Q+disc)/2
    rho=t/t2
    alpha=(a-t)/(t2-a)
    beta=(t-v)/(t2-v)
    if not derivatives:
        return r,rho,alpha,beta
    dx=-(-10*x**3+6*x**2*a+38*x**2-22*x*a-35*x+20*a) / (
        -30*x**2*a-6*x**2+6*x*a**2+76*x*a+6*x-11*a**2-35*a)
    dr=-2*dx
    dv=(dx-1-dr*v)/r
    dt=(2*D/(1+a)**2+L*(dx-q(1,2))-(dx+q(1,2))*t)/disc
    dt2=dx+q(1,2)-dt
    dh=(dt-rho*dt2)/t2
    da=(1-dt-alpha*(dt2-1))/(t2-a)
    db=(dt-dv-beta*(dt2-dv))/(t2-v)
    # Lower bound on (log s_n)' for every n>=1.
    slack=(dr/r+(1-rho*rho)*(
            da/((1+alpha)*(1+alpha*rho*rho))+
            db/((1-beta)*(1-beta*rho*rho)))
           +dh*(alpha/(1+alpha*rho)+beta/(1-beta*rho)))
    return da,db,-dh,slack


def prove_derivative(lo,hi,depth=0):
    assert depth<25, (lo,hi)
    try:
        bounds=data(I(lo,hi),True)
    except AssertionError:
        bounds=None
    if bounds and all(z.lo>0 for z in bounds) and bounds[-1].lo>1:
        return [tuple(z.lo for z in bounds)]
    mid=(lo+hi)/2
    return prove_derivative(lo,mid,depth+1)+prove_derivative(mid,hi,depth+1)


def slope_diff(n,a):
    r,rho,alpha,beta=data(I(a))
    if n is None:
        return alpha-beta
    return (alpha*(1-beta*rho**n)*(1-beta*rho**(n+1))
                - beta*(1+alpha*rho**n)*(1+alpha*rho**(n+1)))


def bracket(n):
    lo,hi=q(1)+q(5,1000),q(209,200)
    assert slope_diff(n,lo).hi<0
    assert slope_diff(n,hi).lo>0
    for _ in range(45):
        mid=(lo+hi)/2
        d=slope_diff(n,mid)
        if d.hi<0: lo=mid
        elif d.lo>0: hi=mid
        else: raise ArithmeticError((n,mid,d))
    return 1/(1+hi),1/(1+lo)


if __name__=='__main__':
    ds=prove_derivative(q(1),q(209,200))
    print('Derivative lower bounds on',len(ds),'adaptive subintervals [1,209/200]')
    print("alpha', beta', -rho', (log s_n)' for all n>=1")
    print([float(min(e)) for e in zip(*ds)])
    for n in (1,2,3,4,5,7,9,19,49,None):
        lo,hi=bracket(n)
        print(f's_{str(n) if n else "infinity"}=1 at d within '
              f'[0.{lo*10**14//1:014d}, 0.{-((-hi*10**14)//1):014d}]')
    for d,N in [("0.498688",45),("0.4986886959",107)]:
        a=1/q(d)-1
        assert slope_diff(N-1,a).hi < 0 < slope_diff(N,a).lo
        print("At d =",d,"the top pair index is",N,"and the minimum is",2*N+3)

