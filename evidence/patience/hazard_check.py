"""Certify the random expiry calculations in If patience has an end date.
Run python3 -I -B hazard_check.py beside duration_check.py and its dependencies.
"""
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from pathlib import Path
from fractions import Fraction

if not __debug__:raise SystemExit("Assertions required.")
with redirect_stdout(StringIO()):
    pre=run_path(str(Path(__file__).with_name('duration_check.py')))
    bank=pre['table']()
for key in 'I N iv box log exp bisect'.split():globals()[key]=pre[key]

def point(k): return I.box(k,k)
def mid(x): return point((x.lo+x.hi)//2)
def meet(x,y): return I.box(max(x.lo,y.lo),min(x.hi,y.hi))

# Center values c, enclosures x on a parameter interval, derivatives y.
class D:
    def __init__(self,x,y=0,c=None):
        self.x,self.y=iv(x),iv(y)
        self.c=self.x if c is None else iv(c)
    def tight(self):
        return D(meet(self.x,self.c+offset*self.y),self.y,self.c)
    def __add__(self,z):
        z=dual(z)
        return D(self.x+z.x,self.y+z.y,self.c+z.c)
    __radd__=__add__
    def __neg__(self):return D(-self.x,-self.y,-self.c)
    def __sub__(self,z):return self+(-dual(z))
    def __rsub__(self,z):return dual(z)+(-self)
    def __mul__(self,z):
        z=dual(z)
        return D(self.x*z.x,self.y*z.x+self.x*z.y,self.c*z.c)
    __rmul__=__mul__
    def __truediv__(self,z):
        z=dual(z)
        v=self.x/z.x
        return D(v,(self.y-v*z.y)/z.x,self.c/z.c)
    def __rtruediv__(self,z):return dual(z)/self
def dual(v):return v if isinstance(v,D) else D(v)
def ln(v):
    v=dual(v)
    return D(log(v.x),v.y/v.x,log(v.c))
def lt(*values):
    args=[dual(t).x for t in values]
    assert all(x<y for x,y in zip(args,args[1:])),args

a,d=D('1.6'),D('.7')
h=1/(1-d); k=1-1/a
H=h*ln(k)
c=d*h-1/(a-1)
b=D('.141')
e=d*b
pg=1+e*h
rho=a*e*h/(1+e*h)
B0=D(pre['R'])
A0=D(pre['A'])
pt=D(pre['D'])

def G(r):return ln((1-dual(r)/a)/k)+e*h*ln(r)

class Cell:
    def __init__(self,m,s,z):
        self.m,self.s,self.z=m,dual(s),z
        self.r=e*s/(1+e*s)
    def y(self,x):return self.m+(a*x-self.m)*self.r
    def start(self,y):return (self.m+(dual(y)-self.m)/self.r)/a
    def V(self,x):return self.z+self.s*ln(dual(x)-self.m)
    def v(self,x):return (self.V(x)-H-h*ln(x)).tight()
    def fixed(self,y):return Cell(y/a,1,d*self.V(y))
    def interior(self):
        return Cell(self.m/a,1+d*self.s,ln(1-self.r)+d*self.z+d*self.s*ln(a*self.r))

    def slope(self,x):return self.s/(x-self.m)
def hold(z):return h*ln(k*z)
def mix(y,u):return ((1-w)*y+w*u).tight()
def offer(x,y,V):
    return (ln((1-y/(a*x))/k)+e*(V-h*ln(k*x))).tight()

def solve(left,right,xvalue,yvalue,LV,UV,M):
    def fun(t):
        l,r=xvalue(t),yvalue(t)
        return ln((a*t-l)/(a*t-r))+e*(LV(l)-UV(r))
    def steep(t):
        l,r=xvalue(t),yvalue(t)
        lt(l,r,a*t)
        return a*(r-l)/((a*t-r)*(a*t-l))
    L,R=I(left),I(right)
    lt(0,fun(D(L)).c)
    lt(fun(D(R)).c,0)
    x=box(L,R)
    for _ in range(11):
        u=mid(x)
        x=meet(x,u+fun(D(u)).c/steep(D(x)).c)
    full=x+offset*M
    t=D(full,0,x)
    deriv=fun(t).y/steep(t).x
    lt(-M,deriv,M)
    return D(full,deriv,x).tight()

def regimes(interval,flag):
    global w,offset
    vals=bank[int(flag)]
    v0,v1,v2,v3,v4,v5,v6=[Cell(D(s.m),D(s.s),D(s.c)) for s in vals.val]
    _,r1,r2,r3,r4,r5,r6=map(D,vals.t)
    w=D(interval,1,mid(interval));offset=interval-mid(interval)
    def same(i,j):
        assert i.m.x.lo<=j.m.x.hi and j.m.x.lo<=i.m.x.hi
        assert i.s.x.lo<=j.s.x.hi and j.s.x.lo<=i.s.x.hi
        # Analytic equality of the two shape parameters is used in this formula.
        return Cell(i.m,i.s,mix(i.z,j.z))
    g0=Cell(1/a,1,d*H)
    g1=g0.interior()
    n1=same(g1,v1)
    g2=n1.interior()
    n2=same(g2,v2)
    t1=g0.start(D(1))
    t2=solve(13,15,g0.y,n1.y,g0.V,n1.V,5)
    vv2=mix(g2.V(t2),v1.V(t2))
    t3=solve(34,37,n1.y,lambda _:t2,n1.V,lambda _:vv2,25)
    g3=Cell(t2/a,1,d*vv2)
    vv3=mix(g3.V(t3),v2.V(t3))
    Q=solve(67,70,n2.y,lambda _:t3,n2.V,lambda _:vv3,90)
    g5=Cell(t3/a,1,d*vv3)
    vv5=mix(g5.V(Q),v4.V(Q))
    T=solve(112,119,lambda _:t3,lambda _:Q,lambda _:vv3,lambda _:vv5,250)
    g6=Cell(Q/a,1,d*vv5)
    vv6=mix(g6.V(T),v5.V(T))
    Z=solve(190,200,lambda _:Q,lambda _:T,lambda _:vv5,lambda _:vv6,600)
    g7=Cell(T/a,1,d*vv6)
    return locals()

def abs0(t):return I.box(0,max(t.hi,-t.lo))
def report0(g):
    for key in 't1 t2 t3 Q T Z'.split():
        print(key,g[key].x,g[key].y)
    print('offer',offer(B0,g['Q'],g['vv5']).x,offer(B0,g['Q'],g['vv5']).y)


def comparisons(g):
    for key in 'v0 v1 v2 v3 v4 v5 v6 r1 r2 r3 r4 r5 r6 g0 g1 g2 g3 g5 g6 g7 n1 n2 vv2 vv3 vv5 vv6 t1 t2 t3 Q T Z'.split():
        globals()[key]=g[key]
    lt(1,2,t1,t2,t3,36,r3,D('44.5'),r4,Q,r5,T,139,145,r6,Z,210,220)
    lt(Q,A0)
    lt(1,g0.y(t2),t1)
    lt(r1,n1.y(t2),n1.y(t3),t2,r2,n2.y(Q),t3)
    # Choice on the small initial slice [t1,r1] increasing at t2.
    lt(1/(a*t2-r1),e*mix(g1.slope(r1),v0.slope(r1)))
    # For x up to 44.5, t2 is optimal within the two parts of row 2.
    m3=D('44.5')
    lt(e*mix(g2.slope(t2),v1.slope(t2)),1/(a*m3-t2))
    lt(n2.y(m3),r2)
    lt(offer(m3,r2,n2.V(r2)),offer(m3,t2,vv2))
    # At Q the lower part cannot beat the later interior optimum.
    lt(1/(a*Q-r2),e*mix(g2.slope(r2),v1.slope(r2)))
    lt(v1.V(r2),v2.V(r2))
    lt(offer(Q,r2,n2.V(r2)),offer(Q,n2.y(Q),n2.V(n2.y(Q))))
    # Any y in [44.5,Q] uses as transfer no more than max(r2,Y2(y)).
    # Exponential utility is increasing throughout the compared interval.
    lt(1/(a*m3-n2.y(Q)),d*mix(g2.slope(r2),v1.slope(r2)))
    lt(1/(a*m3-n2.y(Q)),d*n2.slope(n2.y(Q)))
    y4=n2.start(r2)
    lt(m3,y4,Q)
    # Row 3 as a set of transfers is won by its first point at T.
    lt(e*mix(g3.slope(t3),v2.slope(t3)),1/(a*T-t3))
    def later(x,left,cell,reference,extra=0):
        lt(e*mix(cell.slope(left),h/left),1/(a*x-left))
        lt(offer(x,left,mix(cell.V(left),hold(left)+extra)),reference)
    target=offer(T,t3,vv3)
    later(T,r3,g3,target)
    later(T,m3,n2.fixed(r2),target)
    later(T,y4,n2.interior(),target)
    # Next two rows and the last outside actions.
    lt(e*mix(g5.slope(Q),v4.slope(Q)),1/(a*Z-Q))
    later(Z,r5,g5,offer(Z,Q,vv5))
    lt(e*mix(g6.slope(T),v5.slope(T)),1/(a*220-T))
    last=offer(D(220),T,vv6)
    later(D(220),r6,g6,last)
    later(D(220),Z,g7,last,pt)
    lt(e*pt,last)
    # Separated switches, right-continuous values.
    lt(g1.V(t2),g2.V(t2))
    lt(g2.V(t3),g3.V(t3))
    lt(n2.interior().V(Q),g5.V(Q))
    lt(g5.V(T),g6.V(T))
    lt(g6.V(Z),g7.V(Z))
    # Pinning in the lower region in every no-notice equilibrium.
    lt(e*pt,offer(D(2),D(1),g0.V(D(1))))
    lt(e*pt,offer(t1,D(1),g0.V(D(1))))
    lt(e*pt,offer(t2,g0.y(t2),g0.V(g0.y(t2))))
    lt(e*pt,offer(t3,t2,vv2))
    lt(e*pt,offer(D(36),t2,vv2))
    lt(e*(h+1),1/(2*a-1))
    # Price bounds and signs at fixed active states.
    def W(x):return offer(dual(x),Q,vv5)
    lt(W('139.5'),0)
    lt(W(145),'.004')
    lt(W(145),G(D('139.5')/145))
    lt('.29',Q/180,Q/139,'.8')
    lt('.08',Q/(a*145-Q)-e*h,Q/(a*B0-Q)-e*h,'.12')
    lt(0,W(180))
    lt(W(B0).y,0)
    # The no-warning price is decreasing in the expiry probability through 180.
    lt(0,Q.y)
    lt(W(180).y,0)
    lt(W(145).y,'-.25')
    lt('.45',Q/145)
    lt('.094',Q/(a*B0-Q)-e*h,Q/(a*D('139.5')-Q)-e*h,'.116')
    lt('.08',Q/(a*145-Q)-e*h)
    lt(n1.y(t2)/t2,'.8')
    lt(1/t1,'.8')
    lt(t2/t3,'.8')
    lt(Q/rho,D(180))
    lt('.08',Q/(a*145-Q)-e*h)
    lt(e*D('.6'),'.08')
    lt('.29',Q/180,Q/139,'.8')
    lt(e*pt,D('.014'))
    # On [1,2] the uniform cone bound covers every calendar.
    lt(1+e*h, D('1.33'))
    lt(g2.y(m3),t2)

def full():
    for flag in [False,True]:
        for j in range(20):
            box1=box(Fraction(j,2000),Fraction(j+1,2000))
            g=regimes(box1,flag)
            try:comparisons(g)
            except:
                print(box1,flag);report0(g);raise
        print('Complete active price proof with warning =',flag)


def price(q,x):
    g=regimes(iv(q),False)
    return offer(dual(x),g['Q'],g['vv5'])

def probabilities():
    low=I('.00693961457');high=I('.00693961459')
    lt(0,price(low,B0))
    lt(price(high,B0),0)
    qbox=box(low,high)
    g=regimes(qbox,False)
    focal=offer(B0,g['Q'],g['vv5'])
    lt('-.38092',focal.y,'-.38090')
    slope=(g['Q']/(a*B0-g['Q'])-e*h).x
    lt('.09753',slope,'.09754')
    print('Critical probability',qbox,'mean',1/qbox)
    print('Active Q, price derivatives',g['Q'].x,focal.y,slope)
    # Unchanged baseline derivative, approached from the saving side.
    dc=c.x;dd=d.x;ee=e.x
    ee0=pre['eold']
    mb=1/(a.x-1)-ee0*h.x
    m=1/(a.x-1)-ee*h.x
    w0=pre['t3']/(a.x*B0.x-pre['t3'])-ee0*h.x
    fun=lambda u: -mb*(u-1)+ee0*u*dc*(u-1)/(1-dd*u)-w0
    u=bisect(fun,'1.05','1.08',18)
    j0=dc*(u-1)/(1-dd*u)
    def mean(r,q):return ((1-q)*dc*(r-1)+q*j0)/(1-dd*(1-q)*r)
    def check(r):return m*(1-r)+ee*mean(r,qbox)*r-slope
    lt(0,check(I('.91703363')))
    lt(check(I('.91703365')),0)
    r=box('.91703363','.91703365')
    j=mean(r,qbox)
    jA=dc*(r-1)+dd*j*r
    exponent=(-log(1-qbox))/(-log(r))
    print('Baseline factor, slope',u,j0)
    print('Active factor, slopes',r,j,jA,'failure exponent',exponent)
    lt('.08040',exponent,'.08041')
    lt('.059',u-1,'.060')
    lt('.15',j0,'.16')
    lt('-.16',jA,j,'-.14')
    lt('.88',1-(I('.08')-ee*I('.6'))/(m-ee*I('.6')),'.99')
    lt(1-I('.09'),r,1)
    lt(dd+(dc+dd)*ee/(m-ee),1)
    # Holding-price comparison and critical approach.
    lt('.12',I('.5')*(I('1.29')-ee*I('.72')))
    lt(-log(B0.x/145),'.014')
    yy=exp(I('-.007'))
    lt(dd*h.x-yy/(a.x-yy),'.72')
    lt('1.29',yy/(a.x-yy)-ee*h.x)
    # The baseline fixed point on its declining interval.
    low=pre['original']['base']['B'];high=pre['U'];R=B0.x
    lt(99,low,100,139,R,145,high,209)
    t3=pre['t3'];r0=pre['original']['r0']
    lt(-I('.067'),t3/(a.x*R-t3)-ee0*h.x,0,t3/(a.x*low-t3)-ee0*h.x,'.09')
    lt(pre['c3'].f(t3/r0,t3),'.007')
    # Invariance and contraction for both declining intervals.
    ymax=exp(I('-.009'));M=ymax/(a.x-ymax)-ee*h.x
    C=dd*h.x-ymax/(a.x-ymax)
    lt(C,'.707');lt('1.29',M)
    lt(I('.007')+ee*I('.024'),M*I('.009'))
    lt(C*I('.009')+dd*I('.024'),'.024')
    lt(dd+(C+dd)*ee/(M-ee),1)
    lt(dd*I('.4')+(C+dd*I('.4'))*(ee*I('.4')+I('.067'))/(M-ee*I('.4')),'.4')
    lt(dd*I('.6')+(C-dd*I('.6'))*(ee*I('.6')+I('.12'))/M,'.6')
    lt(ee*I('.4'),'.08')
    r1=1-(I('.08')-ee*I('.4'))/(m-ee*I('.4'))
    lt(r1,'.970')
    # Slopes on the part from the active fixed balance to R.
    lo=-I('.21')*(1-highq)+(-I('.6'))*highq
    hi=-I('.13')*(1-highq)+I('.4')*highq
    lt(-I('.21'),dd*lo+(C+dd*lo)*(ee*lo-I('.116'))/(M-ee*lo))
    lt(dd*hi+(dc+dd*hi)*(ee*hi-I('.094'))/(m-ee*hi),-I('.13'))
    alpha=dd*highq/(1-dd)
    lt(alpha,'.017')
    lt('.092',I('.094')-b.x*alpha*I('.4'))
    lt(I('.116')+b.x*alpha*I('.6'),'.12')
    lt(I('.16')*log(I(145)/I('139.5'))+alpha*I('.024'),'.024')
    lt(alpha*I('.6'),'.16')
    # Right and left global barriers for a hold benchmark.
    ell=dc/dd;jpos=I('.6')
    J=(dc+dd*jpos)/(m-ee*jpos)
    lt(dd*jpos+J*(ee*jpos+I('.10')),jpos)
    lt(-I('.10'),1/(1-I('.45')/(a.x*exp(I('.14')/jpos)))-(1+ee*h.x))
    lt(pt.x+alpha*I('.024'),'.14')
    lt(I('.8')*exp(I('.14')/ell),1)
    lt(pt.x+I('.024'),ell*log(I('139.5')/low))
    lt(I('.024'),jpos*log(high/145))
    lt(pt.x+I('.024'),jpos*log(I(209)/145))
    lt(I('.007'),I('.009')*M-ee*I('.024'))
    lt(I('.05')*ee+I('.21')*ee,'.25')
    lt(dd+(C+dd*I('.4'))*ee/(M-ee*I('.4')),'.79')
    lt(I('.79')*I('.05')/(1-I('.79')),'.21')
    lt(0,dd+dc*ee/m,1)
    lt(exp(I('1.1')*log(I('1.184')))*(dd+ee0*(dc+dd)/(mb-ee0)),1)
    lt(1+(ee0+I('.067'))/(ymax/(a.x-ymax)-ee0*h.x-ee0),'1.184')

highq=I('.007')


def at_probability(q,n):
    v=I(q)
    x=B0.x
    data=regimes(v,False)
    Z,WZ=data['Q'].x,data['vv5'].x
    priceR=offer(B0,data['Q'],data['vv5']).x
    if q=='0':
        L=I('139.68422563550')
        U=I('139.68422563551')
        lt(offer(D(L),data['Q'],data['vv5']),0,offer(D(U),data['Q'],data['vv5']))
        gap=log(x/box(L,U))
    else:
        lt(0,priceR)
        gap=priceR/box('.092','.12')
    alpha=d.x*v/(1-d.x+d.x*v)
    for under in [True,False]:
        y=x
        premium=-(I('.21')+I('.4')*alpha)*gap if under else -I('.13')*gap
        V=pre['V0'](y)+premium
        nd=n+int(not under)
        for i in range(nd):
            # Lower bound on value gives upper bound on backward cut.
            # Reverse for the exclusion pass.
            lt(I(143),y,145)
            basevalue=pre['V0'](y)+(0 if under else I('.4')*log(y/x))
            mixval=(1-v)*V+v*basevalue
            c=exp(e.x*(WZ-mixval))
            lt(0,c,1)
            cut=(y-c*Z)/(a.x*(1-c))
            t=point(cut.hi+1 if under else cut.lo-1)
            lt(y,t)
            if i==nd-1:
                if under:lt(t,145);last=t
                else:lt(145,t)
            else:lt(t,145)
            val=log(t-y/a.x)+d.x*mixval
            V=point(val.lo-1 if under else val.hi+1)
            y=t
    print('Chance',q,'count',n,'last feasible and first impossible comparisons',last,t)

full()
probabilities()
for q,n in [('0',4),('.001',4),('.002',5),('.003',6),('.005',10),('.006',16),('.0069',50),('.00693',66)]:
    at_probability(q,n)
