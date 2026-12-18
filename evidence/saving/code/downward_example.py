"""Check the displayed high-return calibration and a profitable interior deviation.
All comparisons are rational. A root bracket proves existence, without assuming
that all solutions to a necessary indifference condition have been found.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
R=F(26,25)
B=R-1
beta,delta=F(4,5),F(97,100)
eta=beta*delta
lam=delta-eta
assert eta*B>1-delta and eta*R<1 and delta**100 * R**73 < 1

def power(x):
    """Bounds for x^(73/100), proved by integer hundredth powers."""
    assert 0<x<2
    D=10**38
    lo,hi=0,2*D
    rhs=D**100*x.numerator**73
    d=x.denominator**73
    while hi-lo>1:
        z=(hi+lo)//2
        if z**100*d <= rhs:lo=z
        else:hi=z
    assert lo**100*d<=rhs<hi**100*d
    return F(lo,D),F(hi,D)

C0,C1=power(B)
def equation(x):
    # (R-x)^s*(1-eta-lam*x^s) - B^s*(1-delta*x^s)
    c0,c1=power(R-x)
    x0,x1=power(x)
    assert 1-eta-lam*x1>0 and 1-delta*x1>0
    return (c0*(1-eta-lam*x1)-C1*(1-delta*x0),
            c1*(1-eta-lam*x0)-C0*(1-delta*x1))

a=F('.977489498301')
b=F('.977489498302')
assert 0<a<b<1
assert equation(a)[0]>0 and equation(b)[1]<0
# Sufficient to verify the auxiliary marginal inequality at any enclosed zero.
assert (R-b)**27 > (eta*R)**100*(R/a**2-1)**27
assert power(R-a)[1]/(1-delta*power(b)[1]) < C0/(1-delta)
lo,hi=(1+1/b)/2,(1+1/a)/2
assert 1<lo<hi<1/b
# Use indifference at wealth 1 to eliminate the continuation terms.
lower=power(R*lo-1)[0]-power(R*hi-a)[1]+power(R-b)[0]-C1
upper=power(R*hi-1)[1]-power(R*lo-b)[0]+power(R-a)[1]-C0
assert F('.00205933')<lower<upper<F('.00205934')
print('A calibrated root lies strictly between .977489498301 and .977489498302.')
print('Its continuation is below holding, and the stated marginal comparison holds.')
print('Midpoint gain in units of c^(.73) is strictly between .00205933 and .00205934.')
