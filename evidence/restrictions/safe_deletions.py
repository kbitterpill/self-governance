"""When can buying a restriction hurt?
Run: python3 -IB safe_deletions.py. Standard library only.

All table and probability calculations use rational arithmetic except for the
circular example check, which is marked below.
The code checks constructions. Universal results are in the proofs.
"""
from fractions import Fraction as F
from itertools import product,combinations
from math import sin,cos,acos,asin,atan2,sqrt,hypot,pi,fsum
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O. The checks need assertions.")

def E(w,y):
    assert len(w)==len(y) and sum(w)==1 and min(w)>=0
    return sum(a*b for a,b in zip(w,y))

def powerset(S):
    for k in range(1,len(S)+1):
        yield from combinations(S,k)

def cost(M,v):
    # Store (load,informed cost). Live score is v[0]*load-v[1]*cost.
    return -max((b*v[0]-v[1]*c,-c) for b,c in M)[1]

def compare(M,N,V,actual,forecast):
    diff=[cost(M,v)-cost(N,v) for v in V]
    return diff,E(actual,diff),E(forecast,diff)

def examples():
    M=((0,0),(-60,20),(-50,2),(30,10))
    V=tuple((w,1) for w in [-3,-1,0,1])
    mu=tuple(F(z,10) for z in [1,4,1,4])
    nu=tuple(F(z,40) for z in [1,4,19,16])
    d,A,B=compare(M,M[:2],V,mu,nu)
    assert d==[0,-18,0,10] and (A-1,B-1)==(F(-21,5),F(6,5))
    for i,v in enumerate(V):
        vals=[v[0]*l-c for l,c in M]
        assert vals.count(max(vals))==1 and vals.index(max(vals))==[1,2,0,3][i]
    for S in powerset(M):
        for N in powerset(S):
            _,a,b=compare(S,N,V,mu,nu)
            if len(N)==1 or len(S)-len(N)==1:
                assert b<=0 or a>=b
    print("Four options: gross state gains",d,"net forecast",B-1,"net actual",A-1)
    # The five-option example orders scores as (u,w), hence reverses coordinates here.
    M=((0,0),(10,5),(0,10),(11,1),(11,8))
    V=((0,1),(1,1),(1,-1),(0,-1))
    mu=tuple(F(z,4) for z in [0,1,1,2])
    nu=tuple(F(z,8) for z in [5,1,2,0])
    d,A,B=compare(M,M[:3],V,mu,nu)
    assert d==[0,-4,3,0] and (A,B)==(F(-1,4),F(1,4))
    for S in powerset(M):
        for N in powerset(S):
            if len(S)<5:
                _,a,b=compare(S,N,V,mu,nu)
                assert b<=0 or a>=b
    print("Five options: gross state gains",d,"net forecast",B-F(1,8),"net actual",A-F(1,8))

def scalar_exchange():
    for a,b,s,t in product([-3,-1,1,3],[-5,-1,1,5],[1,3,6],[1,4,7]):
        M=((0,0),(t*b,t),(2*t*b,0),(s*a+2*t*b*(a*b>0),s))
        for w in [F(i,10) for i in range(-40,41)]+[F(1,a),F(1,b)]:
            value=cost(M,(w,1))-cost(M[:2],(w,1))
            assert value==s*(a*w>1)-t*(b*w>1)
    print("Collinear exchange: direct score checks include opposite directions and ties.")

def other_comparisons():
    # Coordinates now (z,d), with the first coordinate the informed value.
    def gain(N,extra,x,y):
        def pick(S):
            return max((u*x+t*y,u) for u,t in S)[1]
        return pick(N)-pick(N+extra)
    n=10000
    for x,y,a,b in product([-3,0,3],[-2,0,2],[1,5],[3,7]):
        T=max(a,b)+1
        for i,j in product([0,1],repeat=2):
            N=[(0,0),(-b,j*b*n),(-T,-n*n)]
            add=[(0,n*n),(-a,n*n+i*a*n)]
            assert gain(N,add,x,y)==(y>0)*(a*(i or x<0)-b*(j or x<0))
        N=[(0,0),(-b,-n),(-T,-n//2)]
        assert gain(N,[(-a,n),(0,-2*n)],x,y)==a*(y>0)-b*(y<0)
        N=[(0,0),(-b,-n)]
        assert gain(N,[(-a-b,0),(0,2*n),(0,-2*n)],x,y)==a*(y==0 and x<0)-b*(y<0)
    print("The three limiting five-item comparisons agree on all sign patterns tested.")

def angular_loss(lines,r):
    # Numerical check by partitioning at every equality, not by angular sampling.
    cuts={0.,2*pi}
    for (a,b,c),(h,j,k) in combinations(lines,2):
        size=r*hypot(a-h,b-j)
        if size and abs(c-k)<=size:
            m=atan2(b-j,a-h)
            delta=acos((c-k)/size)
            cuts.update(((m+delta)%(2*pi),(m-delta)%(2*pi)))
    cuts=sorted(cuts)
    def at(t):
        return -max((r*(a*cos(t)+b*sin(t))-c,-c) for a,b,c in lines)[1]
    return fsum((b-a)*at((b+a)/2) for a,b in zip(cuts,cuts[1:]))/(2*pi)

def circles():
    d=pi/180
    a=cos(20*d)
    b=sin(10*d)
    menu=[(0,0,1),(-1/a,0,0),(-1/(2*b),sqrt(3)/(2*b),0),
          (-1/(2*b),-sqrt(3)/(2*b),0)]
    before=100*angular_loss(menu,1)
    after=50*(angular_loss(menu,a)+angular_loss(menu,2))
    assert abs(before-100/9)<1e-8 and abs(after-100*(30*d-asin(b/2))/(2*pi))<1e-7
    assert (asin(a)-asin(a/2))/d>41
    print("Circular calculation (floating point): forecast %.8f, actual %.8f, fee 9"%(before,after))
    rng=Random(317)
    for _ in range(1500):
        plan=[(rng.uniform(-6,6),rng.uniform(-6,6),rng.uniform(0,3)) for _ in range(3)]
        assert (angular_loss(plan,a)+angular_loss(plan,2))/2+1e-10>=angular_loss(plan,1)
    print("No adverse three-option circle comparison in the supplementary numerical search.")


def diagnosis():
    z=(0,0)
    M=(z,(-300,100),(-250,0),(150,100))
    N=M[:2]
    W=(-3,-1,F(0),F(1,10),1)
    V=tuple((w,1) for w in W)
    actual=list(map(F,[".03",".58","0",".01",".38"]))
    forecast=list(map(F,[".003",".058",".549",".01",".38"]))
    def costly(L,law):
        return E(law,[int(cost(L,v)>0) for v in V])
    p=105*costly([z,(150,105)],forecast)
    q=95*costly([z,(-300,95)],forecast)
    rate=costly([z,(-300,105)],actual)
    mix=(costly([z,(150,95)],actual)+costly([z,(-50,95)],actual))/2
    assert p>39 and q<7 and rate>=F(3,5) and mix<=F(1,4)
    d,A,B=compare(M,N,V,actual,forecast)
    assert d==[0,-100,0,0,100]
    assert A-8==-28 and B==F("32.2")
    for S in powerset(M):
        for N0 in powerset(S):
            _,a,b=compare(S,N0,V,actual,forecast)
            if len(N0)==1 or len(S)-len(N0)==1:
                assert b<=0 or a>=b
    gross=100*(F(37,105)-F(9,95)-F(1,10))
    assert gross>F("15.76") and 100*(2*F(1,4)-F(3,5)+F(1,10))==0
    print("Four preliminary observations",p,q,rate,mix)
    print("Bundle gross forecast lower bound",gross,"actual upper bound 0")
    print("Example gross forecast",B,"gross actual",A,"net actual",A-8)

def fit(pairs):
    # Formula (3) and independent LP geometry via all crossings of signed lines.
    z=max([F(0)]+[(f-a)/2 for f,a in pairs]+
          [abs(f*b-g*a)/(f+g+a+b) for (f,a),(g,b) in product(pairs,repeat=2)
           if f+g+a+b>0])
    lines=[(s*f,-s*(f+a)) for f,a in pairs for s in [1,-1]]
    ts=[F(0),F(1,2)]
    for (k,c),(l,d) in combinations(lines,2):
        if c!=d:
            t=(l-k)/(c-d)
            if 0<=t<=F(1,2):ts.append(t)
    assert z==min(max(k+c*t for k,c in lines) for t in ts)
    return z

def material():
    # All arithmetic in rational units.
    assert fit([(F(1),F(0))])==F(1,2)
    original=[(F(4),F(4)),(F(5,2),F(10))]
    assert fit(original)==F(60,41)
    a=F(25,41)
    assert a*4-(1-a)*F(5,2)==F(60,41)
    assert a*4-(1-a)*10==-F(60,41)
    print("Two full promises: weights 25/41 and 16/41 give opposite gross gains of 60/41.")
    d=F(1,4)
    assert fit([(F(1,2)+s*d,F(1,2)) for s in [1,-1]])==d/2
    assert fit([(F(3,8),F(1,4)),(F(1,8),F(1,4))])==F(1,16)
    rng=Random(392)
    for _ in range(60):
        fit([(F(rng.randrange(90),90),F(rng.randrange(90),90)) for _ in range(6)])
    V=[(F(1,4),1),(-F(1,4),1)]
    for e in [F(1,100),F(1,1000),F(1,1000000)]:
        N=((F(-1,11),F(5,22)-e),(-1,F(5,11)-2*e))
        M=N+((1,F(1,2)-2*e),(-1,0))
        diff,A,B=compare(M,N,V,[F(1,2)]*2,[F(3,4),F(1,4)])
        assert diff==[F(3,11)-e,-F(5,11)+2*e]
        assert B==F(1,11)-e/4 and A==-F(1,11)+e/2
    # Direct implementation of transfers for general finite catalogs.
    for _ in range(100):
        i=[(F(rng.randrange(-10,11),10),F(rng.randrange(11),10)) for _ in range(3)]
        j=[(F(rng.randrange(-10,11),10),F(rng.randrange(11),10)) for _ in range(4)]
        i[0]=(i[0][0],0)
        j[0]=(j[0][0],0)
        alpha=F(rng.randrange(1,10),10)
        def mix(a,b):
            return tuple(alpha*x+(1-alpha)*y for x,y in zip(a,b))
        N=[mix(i[0],a) for a in j]
        M=N+[mix(a,(b[0],0)) for a,b in product(i,j)]
        assert all(-1<=b<=1 and 0<=c<=1 for b,c in M)
        for w in [(-3,1),(-1,1),(0,1),(1,1),(3,1)]:
            assert cost(M,w)-cost(N,w)==alpha*cost(i,w)-(1-alpha)*cost(j,w)
    print("Bounds: H=D, H=2D and strict bounded-load example D=1/16, H=1/11, L=1/8.")
    print("Direct product-menu and interval calculations agree with formulas (3) and (5).")


def intervals():
    # Fixed local file lookup also works with Python's isolated mode.
    from pathlib import Path
    from runpy import run_path
    solver=run_path(str(Path(__file__).with_name("sale_certificate.py")))
    check=solver['certificate']
    out=check(solver['example'](),"0.20")
    assert out["D_box"]==F(199,164) and out["positive_weight"]==F(25,41)
    assert out["forecast_net_at_least"]==F(831,820)
    assert out["actual_net_at_most"]==F(-1159,820)
    rng=Random(743)
    for _ in range(60):
        sample=[(str(m),*sorted(F(rng.randrange(11),10) for j in range(2)),
                  *sorted(F(rng.randrange(11),10) for j in range(2))) for m in range(6)]
        cert=check(sample)
        lines=[(F(0),F(0))]
        for name,f,g,a,b in sample:lines.extend([(f,-f-b),(-g,g+a)])
        ts=[F(0),F(1,2)]
        for (w,l),(v,k) in combinations(lines,2):
            if l!=k:
                t=(v-w)/(l-k)
                if 0<=t<=F(1,2):ts.append(t)
        optimum=min(max(w+l*t for w,l in lines) for t in ts)
        assert optimum==cert["D_box"]
        if optimum:
            assert cert["both_margins_at_least"]>0
            i=sample[int(cert['positive_menu'])]
            j=sample[int(cert["negative_menu"])] if cert["negative_menu"] is not None else i
            w=cert["positive_weight"]
            for f,g,a,b in product(i[1:3],j[1:3],i[3:],j[3:]):
                assert w*f-(1-w)*g-cert["proposed_fee"]>=cert["forecast_net_at_least"]
                assert w*a-(1-w)*b-cert["proposed_fee"]<=cert["actual_net_at_most"]
    assert check([("all",0,0,0,0)])["D_box"]==0
    print("Interval calculation: D_box=199/164. At fee .20 net forecast >=831/820, net actual <=-1159/820.")

if __name__=="__main__":
    examples()
    scalar_exchange()
    other_comparisons()
    diagnosis()
    material()
    intervals()
    circles()
