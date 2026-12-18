"""Exact local checks for the HTV proof draft. Standard Python 3.
These verify algebra and signs, not the convex-set or limiting arguments.
"""
from fractions import Fraction as Q
from itertools import product
from math import inf
stage=[[tuple(map(Q,t)) for t in row] for row in [
    [(5,9,".4"),(0,-3,".5")],[(8,-3,".41"),(-5,1,".01")]]]
def mix(u,v):
    return tuple(sum((u if i==0 else 1-u)*(v if j==0 else 1-v)*stage[i][j][k]
                     for i,j in product(range(2),repeat=2)) for k in range(3))
def incentives(u,v,D):
    dx=sum((v if j==0 else 1-v)*(stage[0][j][0]-stage[1][j][0]+
        (stage[0][j][2]-stage[1][j][2])*D[0]) for j in range(2))
    dy=sum((u if i==0 else 1-u)*(stage[i][0][1]-stage[i][1][1]+
        (stage[i][0][2]-stage[i][1][2])*D[1]) for i in range(2))
    assert dx==5-8*v+(Q('.49')-v/2)*D[0]
    assert dy==-4+16*u+(Q('.40')-u/2)*D[1]
    return dx,dy
def valid(p,z):
    return (p==0 or z>=0) and (p==1 or z<=0)
# Parameterize each normal cone by its two boundary rays.
# D points along the tangent. Interpolating D along each linear ray segment
# stays in the rectangular incentive set. For rays where one coordinate of
# D is fixed, use the ratio in the paper (between the two endpoint values).
neg=(-1,0);pos=(1,0)
A=(-4,1);B=(Q(-4,5),1);C=(Q(2,5),1);D=(3,1)
E=(-12,-1);G=(12,-1)
b=Q(250,49)
table=[
    (neg,A,1,0,120,1),
    (A,B,0,0,-2*b,0),
    (B,C,1,1,-300,0),
    (C,D,Q(41,50),1,-300,0),
    (D,pos,0,1,10,1),
    (neg,E,1,0,120,1),
    (E,G,Q(1,4),Q(5,8),0,0),
    (G,pos,0,1,10,1)]
for left,right,u,v,s,k in table:
    u,v=Q(u),Q(v)
    gx,gy,p=mix(u,v)
    print("profile",u,v,"stage",gx,gy,"barred",p)
    for normal in [left,right]:
        x,y=map(Q,normal)
        gap=[None,None]
        gap[k]=Q(s)
        gap[1-k]=-normal[k]*Q(s)/normal[1-k]
        assert x*gap[0]+y*gap[1]==0
        a,c=incentives(u,v,gap)
        assert valid(u,a) and valid(v,c)
        for z in [Q(3),Q(13,4)]:
            for eps in [Q(0),Q(1,10)]:
                margin=x*(gx-z)+y*(gy-5-Q(4,5)*z+eps)
                assert margin>0 or (margin==0 and not eps and normal==B)
print("All eight closed cones, both target endpoints, normal transfers and incentive signs pass.")
for x,y,p in sum(stage,[]):
    assert 5+Q(4,5)*x-y in (0,8,Q(72,5))
for u,v,bad,good in [(Q(0),Q(0),-b,b),(Q(1),Q(1),Q(-185),Q(115))]:
    gx,gy,p=mix(u,v)
    assert gx+p*bad+(1-p)*good==0
    assert 5+Q(4,5)*gx==gy
    a,c=incentives(u,v,(bad-good,Q(0)))
    assert a==0 and valid(v,c)
    # A negative D2 strictly reinforces the column comparison.
    assert (v==0 and Q('.4')-u/2>0) or (v==1 and Q('.4')-u/2<0)
print("Both pure recursions and strict column responses pass.")
# If expected stage loss <.001 then mismatch probability <1/8000.
# Each mixed margin is within 1/8000 of a matching pure choice. On even the
# wider .001 boxes take the worst probability and use stage payoff >= -5.
for q in [Q('.001'),Q('.999')]:
    ul=q>Q(1,2)
    ss=(Q('.999'),Q(1)) if ul else (Q(0),Q('.001'))
    cap=max(mix(u,v)[2] for u,v in product(ss,ss))
    spread=min((5-8*v)/(Q('.49')-v/2) for v in ss)
    assert spread>0 and Q(25,8)+5-(1-cap)*spread < -1
    print("box",ss,"spread at least",spread,"p at most",cap)
assert Q(1,100)*200>1
print("Lower barrier signs pass. No equilibrium enumeration or precision cutoff is assumed.")
