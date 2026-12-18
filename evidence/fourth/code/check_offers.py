"""Small finite comparison. Only standard Python is needed."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import log, exp, isclose

if not __debug__:
    raise RuntimeError("Enable assertions for these checks.")

ordinary=(1,5)
special=(0,2)
zero=(F(0),)*5

def inspect(law,v):
    return (F(0),)+tuple(sum(max(v[j],offer+v[j-1]) for offer in law)/len(law)
                         for j in range(1,5))

def fixed(offers):
    v=zero
    for x in reversed(offers):
        v=inspect(x,v)
    return v

@lru_cache(maxsize=None)
def flexible(nordinary,nspecial):
    if nordinary+nspecial==0:return zero
    choices=[]
    if nspecial:
        choices.append(inspect(special,flexible(nordinary,nspecial-1)))
    if nordinary:
        choices.append(inspect(ordinary,flexible(nordinary-1,nspecial)))
    return tuple(map(max,zip(*choices)))

def compare():
    cases=list(product(*([ordinary]*5+[special])))
    prophet=F(sum(sum(sorted(row,reverse=True)[:4]) for row in cases),len(cases))
    assert prophet==F(457,32)
    orders=[fixed([ordinary]*i+[special]+[ordinary]*(5-i))[-1] for i in range(6)]
    assert [16*v for v in orders]==[224,225,225,222,222,222]
    a=fixed([special]+[ordinary]*4)
    b=fixed([ordinary,special]+[ordinary]*3)
    assert [8*a[4],8*b[4],8*a[3],8*b[3]]==[99,98,86,87]
    assert 1<a[4]-a[3]<5 and 1<b[4]-b[3]<5
    channel=inspect(ordinary,tuple(map(max,zip(a,b))))[-1]
    assert channel==F(226,16)==flexible(5,1)[-1]
    print("Six positions, times sixteen",*[int(16*v) for v in orders])
    print("Best advance",max(orders),"one bit and full adaptation",channel,"hindsight",prophet)
    # Symmetric channels have the stated payoff.
    for i in range(257):
        z=F(i,256)
        p=(1+z)/2
        reward=(p*a[4]+(1-p)*b[4]+5+p*b[3]+(1-p)*a[3])/2
        assert reward==(225+z)/16
    # Check priced choices against the log-sum formula numerically.
    # Symmetry makes the optimal reference 1/2. Difference is 1/8.
    for price in [.01,.03,.1,.3,1.,30.]:
        p=1/(1+exp(-.125/price))
        cost=log(2)+p*log(p)+(1-p)*log(1-p)
        value=(224+2*p)/16
        penalized=value-price*cost
        direct=14+price*log((1+exp(.125/price))/2)
        assert isclose(penalized,direct,rel_tol=1e-13)
    print("Symmetric-channel rewards exact. Priced identities agree numerically.")

if __name__=="__main__":compare()
