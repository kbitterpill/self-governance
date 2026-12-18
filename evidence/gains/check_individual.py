"""Check the two-item promise relative to individual product-optimal utilities.
The constant is bracketed by exact rational inequalities. Share examples
and deviations use 46-digit Decimal arithmetic. Run with Python 3.11+.
"""
from fractions import Fraction as F
from decimal import Decimal as D,getcontext
from functools import lru_cache
getcontext().prec=46
h=D('.5')

def bracket():
    # Use log(c/(1-c))=2 atanh(2c-1).
    def interval(c):
        d=2*c-1
        v=sum(d**(2*k+1)/(2*k+1) for k in range(35))
        error=d**71/(71*(1-d*d))
        return c*(1+v),c*(1+v+error)
    p,q=F('.701113420200637'),F('.701113420200638')
    assert interval(p)[1]<1<interval(q)[0]
    return p,q

def constant():
    a,b=h,D('.9')
    for _ in range(145):
        c=(a+b)/2
        if c*(1+(c/(1-c)).ln()/2)<1:a=c
        else:b=c
    return (a+b)/2
c=constant()

def mass(a,b):
    a,b=max(h,a),min(c,b)
    if a>=b:return D(0),D(0)
    return c*(1/a-1/b)/2,c*(b*(1-a)/(a*(1-b))).ln()/2

@lru_cache(None)
def first(t,s):
    """Return both fractions for the first person."""
    if t<s:
        u,v=first(s,t)
        return 1-u,1-v
    r,w=mass(s,t)
    u,v=mass(1-t,1-s)
    return h+r+v,h-w-u

def value(t,x):
    return t*x[0]+(1-t)*x[1]

def pf(t,s):
    if t<s:return pf(s,t)[::-1]
    if s>=h:return t/(2*s),h
    if t<=h:return h,(1-s)/(2*(1-t))
    return t,1-s

def examples():
    grid=sorted({D(i)/48 for i in range(49)}|{c,1-c,c+D('1e-9'),c-D('1e-9')})
    eps=D('1e-38')
    lo=D(1)
    for t in grid:
        for s in grid:
            a=first(t,s)
            b=first(s,t)
            assert min(*a,*b)>=-eps
            assert all(abs(x+y-1)<=eps for x,y in zip(a,b))
            u,v=pf(t,s)
            assert abs(max(t/u,s/v)+max((1-t)/u,(1-s)/v)-2)<eps
            val=value(t,a)
            assert val+eps>=h and val+eps>=c*u
            lo=min(lo,val/u)
            for x in grid:
                assert val+eps>=value(t,first(x,s))
    assert abs(c-lo)<eps
    return lo

if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions.")
    print("Exact bracket",*bracket())
    print("Least tested fraction",examples())
    print("First allocation at (1,1/2)",first(D(1),h))
