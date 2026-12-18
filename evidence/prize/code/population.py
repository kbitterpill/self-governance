"""Finite checks for the population results in The cheapest prize.
Use python3 -IB population.py. No dependencies outside the source packet.
This compiler builds graphs from typed reward sensors, with a fresh suffix
per occurrence. The general dynamic program is the original note's solver.
"""
from fractions import Fraction as F
from collections import namedtuple
from pathlib import Path
from math import lcm
from itertools import product
import runpy

if not __debug__:
    raise ValueError("Assertions must be enabled")
base = runpy.run_path(str(Path(__file__).with_name("task_graph_check.py")))
solve = base['solve']
check_sp = base['assert_series_parallel']
Sensor = namedtuple("Sensor","U bit count step",defaults=(None,0,0))


def neg(a): return (a,)
def either(a,b): return ((a,b),)
def both(a,b): return ((a,),(b,))
def same(a,b): return ((neg(a),b),(a,neg(b)))


class Project:
    def __init__(self,b,tau,W,m):
        self.b, self.tau, self.W, self.m = map(F,(b,tau,W,m))
        assert 0 < tau < b-1
        self.alpha = a = 1-1/b
        self.g = g = 1+(b-1)/(2*(b+1))
        self.G = 1+(g-1)/(2*b)
        A=max(F(10**6), 10/a, b+2/a, 2*(2*b-g)/(b-g), 20*b/tau)
        self.L = L = A*W/a**m
        self.B = L+1
        self.shrink=2
        while (g/b)**self.shrink / b > min(1/(b+1),tau/(8*b)):
            self.shrink+=2
        self.rows = [()]

    def add(self,*edges):
        assert len(edges) in (1,2)
        self.rows.append(tuple((F(cost),dest) for cost,dest in edges))
        return len(self.rows)-1

    def select(self,v,d):
        return self.add((0,v),(d,0))

    def unit(self,s):
        return s.U-1 if s.bit is not None else self.L

    def low(self,s):
        return (self.unit(s)-self.W)/self.b**2*(self.g/self.b)**self.shrink

    def read(self,s):
        H,b,W = s.U-1,self.b,self.W
        assert self.L<=H<=b*(self.L-3*W)
        if s.bit is None:
            raw=self.add((H/b,0))
        else:
            assert s.step*(1<<s.count)<=W and 0<=s.bit<s.count<=self.m
            suffix=0
            B=0
            for i in range(s.count-1,s.bit-1,-1):
                w=s.step*(1<<i)
                cost=(H-B-(b-1)*w)/b
                raw=self.add((cost+w,suffix))
                B+=cost
                if i>s.bit:
                    suffix=self.add((0,raw),(cost,suffix))
        H0=self.unit(s)
        low=(H0-W)/b**2
        v=self.select(self.select(raw,(H0-2*W)/b),low)
        for _ in range(self.shrink):
            low*=self.g/b
            v=self.select(v,low)
        assert low==self.low(s) and low>self.ell/(2*b)
        return self.add((self.ell-low,v))

    def formula(self,expr):
        def lows(e):
            if isinstance(e,Sensor):
                yield self.low(e)
            else:
                for f in e:
                    yield from lows(f)
        self.ell=max(lows(expr))
        d=self.G*self.ell/self.b
        def gate(e):
            if isinstance(e,Sensor):
                return self.read(e)
            children=[gate(f) for f in e]
            inp=children[0] if len(children)==1 else self.add(*[(0,v) for v in children])
            return self.add((self.ell-d,self.select(inp,d)))
        return gate(expr)

    def finish(self,expr,near=False,layer=False,tail_at=None):
        v=self.formula(expr)
        a,b,t,L=self.alpha,self.b,self.tau,self.L
        K=1
        while not near and a**K>t/(8*b):
            K+=1
        C,D=self.ell,self.ell*self.G
        slack=min((D-C)/(2*K),t*L/(8*K))
        for _ in range(K):
            price=(L-C)/b
            C,D=C+price,D+b*price-slack
            k=1
            while D/(1-a**k)>=D+slack: k+=1
            E=D/(1-a**k)
            tail=0
            for j in range(k):
                tail=self.add((E/b*a**j,tail))
            v=self.add((price,v),(0,tail))
        self.E=E+1
        if near:
            assert self.B<self.E<(1+t)*self.B
        else:
            assert self.E>(b-t)*self.B
        if tail_at is not None:
            assert self.B<tail_at<self.E
            v=self.add((0,v),((tail_at-1)/b,0))
        if layer:
            levels=[0]
            index={0:0}
            graph=[()]
            for j,row in enumerate(self.rows[1:],1):
                h=1+max(levels[x] for _,x in row)
                levels.append(h)
                out=[]
                for z,x in row:
                    y=index[x]
                    for k in range(levels[x],h-1):
                        graph.append(((a**k/b,y),))
                        y=len(graph)-1
                    out.append((z+a**(h-1)/b,y))
                graph.append(tuple(out))
                index[j]=len(graph)-1
            assert all(w>0 for row in graph for w,_ in row)
            depth=[0]
            for row in graph[1:]:
                assert len({depth[x] for w,x in row})==1
                depth.append(depth[row[0][1]]+1)
        else:
            graph=self.rows
        M=lcm(self.B.denominator,self.E.denominator,*(w.denominator for row in graph for w,x in row))
        graph=[tuple((int(w*M),x) for w,x in row) for row in graph]
        check_sp(graph,len(graph)-1)
        out=solve(graph,b)[-1]
        self.switches=[]
        last=False
        for start,actual in zip(out.starts,out.values):
            now=actual is not None
            if now!=last:
                self.switches.append(F(start,M*b.denominator)+(0 if layer else 1))
                last=now
        assert last and self.switches[0]>=self.B
        self.size=len(graph)
        return self.switches


def status(starts,r):
    return bool(sum(1 for x in starts if x<=r)%2)


def integral(starts,a,b):
    # Difference of integrated step functions. Also correct if the last switch
    # is the start of a permanent success region.
    return sum((-1)**j*max(0,b-max(a,z)) for j,z in enumerate(starts))


def value(starts,x,c,p):
    return integral(starts,x,c*x)-p*(c-1)*x


def maximum(starts,z,c,p):
    # Every breakpoint in either moving endpoint, and the budget itself.
    quotes={z}|{v for u in starts for v in (u,u/c) if 0<v<z}
    return max((value(starts,x,c,p),x) for x in quotes)


def fraction_case(b,c,p,tau,yes,layer=False):
    # x has one bit. y has two. F(i,Y) is true on either 1 or 2 of 4 rows.
    h=c-p*(c-1)
    s=(c-h)/c
    u=s.denominator
    while s*(1-s)*u<3: u+=s.denominator
    M=4
    a=F(3,2)
    block=2*u*M
    width=2*block
    m=(width-1).bit_length()
    g=Project(b,tau,2*width,m)
    B=g.B
    T=(B-M-a)/h
    U=c*T
    V=U+width
    assert 0<T<V/c<B<U<V
    i=Sensor(U,0,1,block)
    y0=Sensor(U,0,m,F(1))
    y1=Sensor(U,1,m,F(1))
    Fxy=both(y0,either(y1,i)) if yes else both(y0,y1)
    def boundary(index):
        d=index*M
        return both(Sensor(U+d),same(i,Sensor(U+d,0,1,block)))
    def half(offset,zeros,test):
        # The first arm is evaluated below the midpoint, the second above.
        after=boundary(offset+zeros)
        ones=boundary(offset+zeros+1)
        return both(after,either(ones,test))
    mid=boundary(u)
    case1=both(neg(mid),half(0,(1-s)*u-2,Fxy))
    case2=both(mid,half(u,(1-s)*u+1,neg(Fxy)))
    expr=either(neg(Sensor(U)),both(neg(Sensor(V)),either(case1,case2)))
    starts=g.finish(expr,layer=layer)
    E=g.E
    assert V<E and starts[0]==B and starts[-1]==E
    target=[B]
    last=True
    for j in range(width):
        k,off=divmod(j,block)
        part,local=divmod(off,u*M)
        gap=((1-s)*u + (1 if part else -2))*M
        bit=bool((j%M)&1 and ((j%M)&2 or (k and yes)))
        good=False if local<gap else True if local>=gap+M else bit!=bool(part)
        if good!=last:
            target.append(U+j)
        last=good
    if last:
        target.append(V)
    target.append(E)
    assert starts==target,(starts,target)
    for choice in (0,1):
        center=(U+choice*block+u*M)/c
        expected=F(1+int(yes and choice==1))-a
        assert value(starts,center,c,p)==expected
        assert value(starts,(U+choice*block)/c,c,p)==-M-a
    assert value(starts,V/c,c,p)==-M-a
    rho=min(b,max(F(1), b+1-c/h,(b*h-c)/(h-1)))
    assert rho>1
    r=rho-min((rho-1)/2,F(1,50))
    assert (maximum(starts,V/c,c,p)[0]>=0)==yes
    if not yes:
        assert maximum(starts,r*V/c,c,p)[0]<0
        assert h*r*V/c<E
        assert min(V-B+h*r*V/c,V+(h-1)*r*V/c)<E
    return g.size,len(starts),rho


def fixed_quote_case(b,c,p,yes):
    """Check the PP test for a small and a large spread."""
    h=c-p*(c-1)
    g=Project(b,min((h-1)/3,(b-1)/3),4,2)
    y0=Sensor(g.B,0,2,1)
    y1=Sensor(g.B,1,2,1)
    expr=both(neg(Sensor(g.B+4)),y0 if yes else both(y0,y1))
    starts=g.finish(expr,near=True,layer=True)
    x=(g.E-F(3,2))/h
    assert x<g.B and c*x>g.E and (c-h)*g.B/c>4
    assert (value(starts,x,c,p)>=0)==yes
    assert (maximum(starts,x,c,p)[0]>=0)==yes
    return len(starts)


def universal_case(b,c,epsilon,satisfiable):
    tau=epsilon/3
    g=Project(b,tau,2,1)
    start,end=g.B,(b-epsilon)*g.B
    J=1
    while (end-start)/J>=(c-1)*start/3:
        J+=1
    expr=None
    anchors=[start+(end-start)*j/J for j in range(J+1)]
    for U in anchors:
        bit=Sensor(U,0,1,1)
        test=neg(bit) if satisfiable else both(bit,neg(bit))
        safe=neg(both(Sensor(U),test))
        expr=safe if expr is None else both(expr,safe)
    starts=g.finish(expr,layer=True)
    assert end+2<g.E and 2<(c-1)*start/3
    if satisfiable:
        # Each anchor removes precisely one unit interval, then recovers.
        expected=[start+1]+[r for a in anchors[1:] for r in (a,a+1)]
        assert starts==expected
        assert maximum(starts,end,c,F(1))[0]<0
    else:
        assert starts==[start]
    return len(anchors),g.size


def ratio_cases():
    """Check the upper envelope for every candidate kink in z.
    Test the lower gap against its two affine constraints and hard tail.
    """
    n=0
    roots=set()
    for b,c,p in product(
            [F(1)+F(j,4) for j in range(1,13)],
            [F(1)+F(j,6) for j in range(1,43)],
            [F(j,10) for j in range(1,10)]):
        h=c-(c-1)*p
        vals=[F(1),b+1-c/h,(b*h-c)/(h-1)]
        rho=min(b,max(vals))
        assert (rho==b)==(c<=b)
        assert (rho==1)==(c>=b*h)
        roots.add('cap' if rho==b else ('one','left','right')[vals.index(rho)])
        if rho>1:
            r=rho-F(1,1000)*(rho-1)
            assert min(c-h+h*r-b*h,c+(h-1)*r-b*h)<0 and h*r<b*h
        if c>b:
            r=rho+(b-rho)/100
            tolerance=min(p*(c-1)/2,(h-1)*(r-rho)/(2*(b+1)))
            for z in [F(0), F(1),r,c/b,c*r/b,h+tolerance]:
                if 0<=z<=h+tolerance:
                    claim=(c-h-tolerance-max(0,r-max(1,z))+
                           max(0,c*r-max(c,b*z))-(c-h)*r)
                    assert claim>0,(b,c,p,z,r,claim)
        n+=1
    assert len(roots)==4
    return n


def arbitrary_patterns():
    """Check internal endpoints for every Boolean row on eight averaging cells."""
    M=8
    a=F(M-1,2)
    for s in (F(1,50),F(1,4),F(1,2),F(9,10),F(99,100)):
        u=s.denominator
        while u*s*(1-s)<3: u+=s.denominator
        for bits in product((0,1),repeat=M):
            height=-M-a
            best=height
            for j in (0,1):
                height -= s*M*((1-s)*u+(1 if j else -2))
                for bit in bits:
                    height += (1-bit if j else bit)-s
                    best=max(best,height)
                height += (1-s)*M*(s*u+(-2 if j else 1))
                best=max(best,height)
                assert height==(-M-a if j else sum(bits)-a)
            assert (best>=0)==(sum(bits)>=M/2)


def run():
    for b,c,p in [(F(2),F(3,2),F(3,4)),
                  (F(2),F(2),F(3,4)),
                  (F(2),F(9,4),F(3,4)),
                  (F(2),F(5,2),F(3,4)),
                  (F(6,5),F(11,10),F(19,20))]:
        data=[fraction_case(b,c,p,F(1,500),choice,layer=True)
              for choice in (False,True)]
        print('blocks',b,c,p,'(graph size, changes, factor)',data)
    for b,c,p in [(F(2),F(3,2),F(3,4)),(F(2),F(3),F(3,4)),(F(2),F(4),F(3,4))]:
        print('fixed quote',b,c,p,[fixed_quote_case(b,c,p,choice) for choice in (False,True)])
    for b,c,eps in [(F(2),F(6,5),F(1,4)),(F(3,2),F(4),F(1,4))]:
        print('universal',b,c,'(anchors, graph size)',[universal_case(b,c,eps,s) for s in (True,False)])
    arbitrary_patterns()
    print('Ratios and kink conditions',ratio_cases())
    print('All population checks passed.')


if __name__=='__main__':
    run()

