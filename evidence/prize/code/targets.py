"""Check exact price sensitivity against arbitrary success sets and actual graphs."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

if not __debug__:
    raise ValueError("Assertions must be enabled")
pop=runpy.run_path(str(Path(__file__).with_name("population.py")))
Project=pop["Project"]
Sensor=pop["Sensor"]
solve=pop["solve"]
value=pop["value"]


def bound(b,c,p,q):
    h=c-p*(c-1)
    H=c-q*(c-1)
    A=h/H
    B=min(b*A,max((b*h-c+h)/H,(b*h-c)/(H-1)))
    C=min((h-1)/(H-1),b*h/((b+1)*H-b))
    K=max(A,B,C)
    return h,H,K,(A,B,C)


def boundaries(starts,c):
    return sorted({F(0)}|{x for u in starts for x in (u,u/c)})


def cheapest(starts,c,p):
    """Each linear segment of the integrated excess gives one candidate root."""
    last=None
    for x in boundaries(starts,c):
        y=value(starts,x,c,p)
        if x>0 and y>=0:
            a,g=last
            assert g<0
            return a-g*(x-a)/(y-g)
        last=x,y
    raise ValueError("Missing safe upper tail")


def all_quotes(starts,c,p,q,K):
    """Certify the quote implication at every positive quote.
    Intersect each joint affine segment with the set of attainable p.
    """
    kinks=boundaries(starts,c)
    points=sorted(set(kinks)|{x/K for x in kinks})
    prev=None
    for x in points:
        y=value(starts,x,c,p)
        if y>=0:
            assert value(starts,K*x,c,q)>=0
        if prev:
            a,g=prev
            if y*g<0:
                root=a-g*(x-a)/(y-g)
                assert value(starts,root,c,p)==0
                assert value(starts,K*root,c,q)>=0
        prev=x,y
    assert K>=1


def unrestricted():
    # Every union of half-open unit cells on the discretionary interval,
    # including sets that need not themselves be graph responses.
    count=0
    for D,top in [(2,3),(3,6),(4,8),(2,6),(5,11)]:
        b=F(top,D)
        for mask in range(1<<(top-D)):
            prev=0
            starts=[]
            for j in range(D,top+1):
                bit=1 if j==top else (mask>>(j-D))&1
                if prev!=bit:
                    starts.append(F(j))
                prev=bit
            for c,(p,q) in product(
                    map(F,("5/4","2","9/4","5/2","3","4","9")),
                    [(F(1,10),F(1,5)),(F(1,10),F(9,10)),(F(3,10),F(2,5)),
                     (F(7,10),F(4,5)),(F(4,5),F(9,10)),(F(19,20),F(24,25))]):
                h,H,K,_=bound(b,c,p,q)
                assert K<=b*h/H and (c>b or K==b*h/H)
                assert cheapest(starts,c,q)<=K*cheapest(starts,c,p)
                all_quotes(starts,c,p,q,K)
                count+=1
    print('All rational quotes on each of',count,'finite response and parameter cases agree.')


def example():
    # Goal, two last choices, middle choice, initial cost.
    graph=[(),((1,0),),((110,0),),((92,1),(1,2)),((23,3),)]
    b=F(6,5); c=F(11,10)
    out=solve(graph,b)[-1]
    starts=[F(x,5) for x in out.starts if x>0]
    assert starts==[F("120.6"),F(132),F("138.6")]
    assert out.values==[None,116,None,134]
    p=F(19,20);q=F(24,25)
    assert cheapest(starts,c,p)==120
    qcost=cheapest(starts,c,q)
    assert qcost==F("138.6")/(c-q*(c-1))
    assert F("138.6")/((c-p*(c-1))*120)==F(77,67)
    oldc,newc=F('1.099'),F('1.101')
    oldprice=cheapest(starts,oldc,p)
    newprice=cheapest(starts,newc,p)
    multiplier=F('1.0001')
    assert oldprice==F('120.6')/(oldc-p*(oldc-1))
    assert newprice==F('138.6')/(newc-p*(newc-1))
    old,upgraded=F('120.01'),F('137.89')
    assert old-F(1,100)<oldprice<=old
    assert upgraded-F(1,100)<newprice/multiplier<=upgraded
    assert value(starts,old,oldc,p)>0
    assert value(starts,upgraded*multiplier,newc,p)>0
    print('Uniform valuation improvement. Exact prices before and after:',oldprice,newprice/multiplier)
    print('Opening graph. Price at 95% = 120. Price at 96% =',qcost,
          'and limiting ratio = 77/67.')


def sharpness():
    """Realize each branch using the actual threshold compiler and source option."""
    b=F(2)
    tests=[("5/4",1,2),("9/4",1,2),("9/4",3,4),
           ("5/2",7,8),("5/2",8,9),("25/4",6,7)]
    for cc,pp,qq in tests:
        c,p,q=F(cc),F(pp,10),F(qq,10)
        h,H,K,roots=bound(b,c,p,q)
        branch=roots.index(K)
        if branch==0:
            starts=[F(1)]
            size=2
        else:
            if branch==1:
                z,u,e=h,c,b*h-F(1,100000)
            else:
                r=K-F(1,100000)
                z,u,e=h-(H-1)*r,r,H*r
            assert z<u<e<b*z
            project=Project(b,(b-e/z)/2,1,1)
            scale=project.B/z
            starts=project.finish((Sensor(scale*u),),layer=True,tail_at=scale*e)
            starts=[x/scale for x in starts]
            size=project.size
            assert starts==[z,u,e]
        observed=cheapest(starts,c,q)/cheapest(starts,c,p)
        assert K-F(1,10000)<observed<=K
        all_quotes(starts,c,p,q,K)
        print(f'c={c}, p={p}, q={q}, r{branch}, bound={K}, '
              f'observed={observed}, positive graph vertices={size}')


if __name__=='__main__':
    example()
    sharpness()
    unrestricted()

