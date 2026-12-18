"""Independent finite checks for the rounded hard-law example and the clock convention."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from witness import stopped_law

if not __debug__:
    raise SystemExit("Run without -O. This calculation uses assertions.")

# Numerical reproduction of the rounding only.
with localcontext() as ctx:
    ctx.prec=64
    labels,online,prophet,upper,ref = stopped_law(4,2,4)
    integer = [round(x*1000) for x in labels]
    assert integer == [5206,2462,1566,0]
    assert abs(ref - Decimal('0.359215117247')) < Decimal('1e-12')

# Exact verification on the integer law. Compute the continuation value
# by maximizing over all subsets of the four labels, rather than thresholds.
choices = tuple(product((0,1),repeat=4))
V = [F(0)]*3
for _ in range(4):
    V = [F(0)] + [max(sum(V[j-action]+action*x for action,x in zip(rule,integer))/4
                     for rule in choices) for j in [1,2]]
opt = F(sum(sum(sorted(z,reverse=True)[:2]) for z in product(integer,repeat=4)),4**4)
assert V[2] == F(105641,16) and opt == F(454163,64)
assert V[2]/opt == F(422564,454163)

# The unit check in the paper. Since e^2 > 1+2=3, the substituted
# fraction-based coverage would make the one-slot inequality impossible.
p = F(1,2)
z = p*(1-F(1,2))/(1-p/2)
assert z==F(1,3)
assert p/2+(1-p/2)*(1-F(1,3))>p
assert p/2+(1-p/2)*F(1,6)<p
print('Clock convention and independent enumeration for the rounded witness agree.')
