"""Two decisions. Exact arithmetic for two examples. Run python3 -IBS two_step.py."""
from fractions import Fraction as F

# Log utility. Check the staircase and quantitative guarantee.
t = F(11,10)
x = t*t
R = 1+t+x
B = R-1
C = R-x
eta, delta, lam = F(1,4), F(1,2), F(1,4)
assert x == F(121,100) and B == t*C and 2*eta == 1-delta
assert eta*R*t == F(3641,4000) < 1
p = (1-delta)*R / (1-lam)
assert eta*R*B/p < 1
h = B-p
assert 1+h == R/3 == F(331,300)
for n in range(2,100):
    k = x-(x-1)/n
    assert 1 < k < x and 1 < x/k < 1+1/n and x*x/k > 1+h
print("Staircase gives infimum one-step factor 1. Universal two-step factor at least", 1+h)

# Disputed published parameters. gamma=27/100.
R, delta, beta = F(26,25), F(97,100), F(4,5)
eta = beta*delta
lam = delta-eta
B = R-1
assert eta*B>1-delta and delta**100 * R**73 < 1
def sign(p):
    return B**73*p**27 - ((1-delta)*R+lam*p)**100
lo, hi = F(0), B
for _ in range(64):
    p=(lo+hi)/2
    if sign(p)>0:
        hi=p
    else:
        lo=p
assert sign(lo)<0<sign(hi)
assert (eta*R)**100 * B**27 < lo**27
h = F(int((B-hi)*10**8),10**8)
assert 0<h<B-hi and h+F(1,10**8)>B-lo
print("Disputed calibration. Guaranteed two-step factor exceeds",1+h, "(rounded display",float(1+h),")")

