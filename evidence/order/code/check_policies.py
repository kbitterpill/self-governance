"""Exact checks for the comparison with 40 offers and the all-k constants.

Run with Python 3.11+ from any directory. Only the standard library is used.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Lower bound on sqrt(k) p_k from Robbins' form of the Stirling bounds.
def negexp(x, n):
    return sum((-x)**j / factorial(j) for j in range(n+1))

assert negexp(Q(1,24),7)**2 / (2*Q(22,7)) > Q(382,1000)**2
assert 1/(2*Q(314,100)) < Q(2,5)**2
eta = Q(1,16000)
assert Q('.382')*negexp(3*eta,3)>Q(1,3)
assert Q('.382')-1/(8*Q('.382'))-2*eta>Q('.054')
assert 1-2*negexp(Q(2),28)>Q('.72')
assert 1/Q('.72')+Q('.4')/2+2*eta/3<Q('1.60')
assert (3*eta+(2+3*eta)**2)/2 < Q('2.01')
assert Q('.054')*Q('.38')**3/(3*Q('3.01')*Q('1.60'))>Q('.00020')>3*eta

n=40
h=Q(1,4000)
p=Q(1,8)
w=255*h

def B(z):
    return 2-2*(1-z)**n-n*z*(1-z)**(n-1)

def slope(z):
    return n*(1-z)**(n-2)*(1+(n-2)*z)

def derivative_numerator(z):
    return z*(z+w)*slope(z)-w*B(z)

H=B(p)+255*B(h)
lo=Q('0.05008963085')
hi=Q('0.05008963086')
assert derivative_numerator(lo)>0>derivative_numerator(hi)
static=[B(lo)*(1+w/hi)/H,B(hi)*(1+w/lo)/H]
assert Q('.74224')<static[0]<=static[1]<Q('.74225')

def scheduled(t):
    # Holds 2, 1, 0 places. A proposal uses one if possible.
    x,y=Q(1),Q(0)
    gain=Q(0)
    for i in range(n):
        q=h if i<t else p
        gain+=(x+y)*(q+w)
        x,y=x*(1-q),y*(1-q)+x*q
    return gain

comparison=[scheduled(t) for t in range(n+1)]
assert all(v<comparison[22] for i,v in enumerate(comparison) if i!=22)
best=comparison[22]/H
assert Q('.84165')<best<Q('.84166')

v1=v2=Q(0)
def premium(d):
    return h*max(0,256-d)+(p-h)*max(0,1-d)
for later in range(n):
    assert (v1<1)==(later<9)
    assert v2-v1<1
    v2,v1 = v2+premium(v2-v1), v1+premium(v1)
adaptive=v2/H
assert Q('.89055')<adaptive<Q('.89056')
assert Q('4.5130')<H<Q('4.5131')
print("At 40 offers, expected hindsight reward %.6f."%float(H))
print("Best static %.8f, best schedule %.8f (change after 22), adaptive %.8f."%
      (float(static[0]), float(best), float(adaptive)))
