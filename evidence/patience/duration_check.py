"""Period-by-period proof for If patience has an end date.
Run python3 -I -B duration_check.py beside saving_certificate.py and tomorrow_check.py.
All tests use the fixed-point integer intervals from saving_certificate.py.
"""
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from pathlib import Path
if not __debug__:raise SystemExit("Use assertions.")
with redirect_stdout(StringIO()):
    original=run_path(str(Path(__file__).with_name('tomorrow_check.py')))
for key in 'I iv box log exp a d b e h k H D N c0 c1 c2 c3 c4 c5 c6 t1 t2 t3 t4 Q T R U A gain cons lt F V0 backwards bisect'.split():
    globals()[key]=original[key]
eold=e
e=I('.141')*d
p=1+e*h
rho=a*e*h/p
ell=(d*h-1/(a-1))/d
m=1/(a-1)-e*h
J=(d*ell+d)/(m-e)
def G(r):return cons(r)+e*h*log(r)
def cell(m,s,c):return type(c0)(m,s,c)
def r(v):return e*v.s/(1+e*v.s)
def y(v,x):return v.m+(a*x-v.m)*r(v)
def inverse(v,u):return (v.m+(u-v.m)/r(v))/a
def insidepiece(v):return cell(v.m/a,1+d*v.s,log(1-r(v))+d*v.c+d*v.s*log(a*r(v)))
def f(v,x,u=None):
    if u is None:u=y(v,x)
    return G(u/x)+e*v.v(u)

class Policy:
    pass
def initial():
    state=Policy()
    state.val=[c0,c1,c2,c3,c4,c5,c6]
    state.t=[I(1),t1,t2,t3,t4,Q,T]
    state.cap=I(250)
    return state

def switch(prev,cap,digits):
    # Each V triple refers to the period in which it is used.
    v0,v1,v2,v3,v4,v5,v6=prev.val
    _,r1,r2,r3,r4,r5,r6=prev.t
    t1=inverse(v0,I(1))
    t2=bisect(lambda x:f(v0,x)-f(v1,x),13,16,digits)
    t3=bisect(lambda x:f(v1,x)-f(v2,x,r2),33,43,digits)
    t4=inverse(v2,r2)
    Q=bisect(lambda x:f(v2,x)-f(v3,x,r3),66,86,digits)
    T=bisect(lambda x:f(v3,x,r3)-f(v5,x,r5),112,151,digits)
    lt(1,2,t1,t2,t3,t4,Q,T,cap)
    lt(1,y(v0,t2),r1,y(v1,t2),y(v1,t3),r2)
    lt(y(v2,t3),r2,y(v2,Q),r3)
    lt(y(v3,T),r3)
    lt(y(v4,T),r4)
    lt(f(v4,T,r4),f(v3,T,r3))
    lt(y(v5,cap),r5)
    lt(y(v6,cap),r6)
    lt(f(v6,cap,r6),f(v5,cap,r5))
    lt(r1,t2)
    lt(r2,t3)
    lt(r3,Q)
    lt(r5,T)
    lt(y(v2,Q),t4)
    if cap<prev.cap:
        lt(cap,prev.cap,a*cap)
        lt(G(prev.cap/cap)+e*D,f(v5,cap,r5))
    else:
        lt(0,f(v5,cap,r5))
    state=Policy()
    state.cap=cap
    state.val=[v0,insidepiece(v0),insidepiece(v1),v2.fixed(r2),insidepiece(v2),v3.fixed(r3),v5.fixed(r5)]
    state.t=[I(1),t1,t2,t3,t4,Q,T]
    for j in (2,3,5,6):lt(state.val[j-1].V(state.t[j]),state.val[j].V(state.t[j]))
    return state

def price(hh,z,disp=False):
    prev=calendar[min(hh-1,5)]
    offers=[f(prev.val[j],z,prev.t[j]) for j in [3,5]]
    if disp:return offers
    return max(offers,key=lambda v:v.hi)

def table():
    global calendar
    calendar=[initial()]
    lt(I('1.44')*54,A)
    lt(40,54,I('1.44')*40)
    lt(36,40,I('1.44')*36)
    lt(160*exp(D),188)
    lt(d+(e+I('.16'))*J,1)
    lt(0,D,'.138')
    lt(I('.8')*exp(D/ell),1)
    lt(-I('.16'),1/(1-I('.29')/(a*exp(D)))-p)
    # The final row for 160 uses the invariant cone if the preceding cap is 160.
    for j,(M,t) in enumerate(zip([210,200,194,188,160,160],[36,33,29,25,20,14]),1):
        prev=calendar[-1]
        cur=switch(prev,I(M),t)
        calendar.append(cur)
        print('Periods left',j, *['%.6f'%(s.lo/N) for s in cur.t[1:]])
        lt(cur.t[5],139)
        lt(I(139),I('139.5'),145,160)
        lt(price(j,I('139.5')),0)
        lt(price(j,I(145)),G(I('139.5')/145))
        if j==1:
            lt(cur.t[3],54)
            lt(prev.t[3],A)
        if j==2:
            lt(cur.t[3],40)
            lt(prev.t[3],54)
            lt(G(I(54)/40)+e*D,f(prev.val[2],I(40),prev.t[2]))
            lt(40,cur.t[4])
        if j>=3:
            lt(2,cur.t[1],cur.t[2],cur.t[3],36,cur.t[4])
            lt(e*D,f(prev.val[0],I(2),I(1)))
            lt(e*D,f(prev.val[0],cur.t[1]))
            lt(e*D,f(prev.val[0],cur.t[2]))
            lt(e*D,f(prev.val[1],cur.t[3]))
            lt(e*D,f(prev.val[2],I(36),prev.t[2]))
            lt(prev.t[3],40 if j==3 else 36)
            lt(prev.t[2],cur.t[3])
        if j>=5:
            lt('.29',prev.t[5]/160,prev.t[5]/139,'.8')
            lt(0,f(prev.val[5],I(160),prev.t[5]))
    lt(price(1,I('139.5')),G(I(145)/I('139.5')))
    lt(price(1,I(145)),0)
    print('Permanent offer at 139.5 and 145',price(5,I('139.5')),price(5,I(145)))

    return calendar


def offer(hh,idx):
    policy=calendar[min(hh-1,5)]
    z=policy.t[idx]
    return z,policy.val[idx].V(z)
def inverse_bound(hh,ygoal,Vgoal,previous_slope):
    candidates=[]
    for idx in (3,5):
        z,W=offer(hh,idx)
        p_0=exp(e*(W-Vgoal))
        lt(0,p_0,1)
        cut=(ygoal-p_0*z)/(a*(1-p_0))
        candidates.append((cut,z))
    j=0 if candidates[0][0]>candidates[1][0] else 1
    x,z=candidates[j]
    lt(candidates[1-j][0],x,ygoal/I('.98'))
    lt(139,x,180)
    lt(z,x)
    r1=ygoal/x
    lt('.98',r1,'1.05')
    V=log(x-ygoal/a)+d*Vgoal
    intercept=V-V0(x)
    lt('-.03',intercept,'.138')
    M=r1/(a-r1)-e*h
    C=d*h-r1/(a-r1)
    lt(e,M)
    lt(d*previous_slope,C,ell)
    # Lower comparison at a larger state than x. The bound can be
    # negative when even the lower offer is rising on the full window.
    loss=p-1/(1-z/(a*x*exp(I('.17'))))
    lt(0,M+loss)
    lt(-C+(C+d)*(M+loss)/(M-e),1)
    return x,V,C

def calendar_barrier(x,excess,L):
    lt(L,ell)
    assert excess.hi<=0
    z,_=offer(5,5)
    lt('.29',z/x,'.8')
    lt(0,price(5,x,True)[1])

def timing():
    table()
    lt(100,R,U,209)
    lt(I('.138'),I('.6')*log(R/100))
    lt(I('.138'),log(I(209)/U))
    # No earlier hit with j>=1 changed decisions still to go. Higher
    # j than four uses precisely the j=4 comparisons.
    for j in range(1,5):
        ref=I('159.5'); V=V0(ref)+I('.138'); L=I('.6')
        for n in range(1,29):
            ref,V,L=inverse_bound(j+n,ref,V,L)
            lt(145,ref)
            if j+n>=4 and V-V0(ref)<0:break
        calendar_barrier(ref,V-V0(ref),L)
        print('Early hit ruled out at',j,'remaining. Backward steps',n,'barrier',ref)
    # T+h means the goal by h baseline decisions after expiry.
    # Compare each first balance with 145 at every integer horizon.
    old=list(backwards())[:13]
    ranges=[(4,10),(3,13),(3,18),(3,36),(3,None),(2,None)]+[(2,None)]*6+[(1,None)]
    for n,(j,Y,X,M,VY,deriv) in enumerate(old):
        start,end=ranges[n]
        L=I('.6');y=Y;V=VY
        lt(R,Y,U)
        if end is not None:Tmax=end+1
        elif n==4:Tmax=5
        elif n<=5:Tmax=2
        else:Tmax=1
        tested=[]
        for t in range(1,Tmax+1):
            y,V,L=inverse_bound(t,y,V,L)
            lt(139,y,160)
            if n==4 and t==4:lt(I('139.5'),y)
            if t<start or (end is not None and t>end):lt(145,y)
            else:lt(y,145)
            tested.append('%.5f'%(y.hi/N))
        if end is not None:calendar_barrier(y,V-V0(y),L)
        if n==4:
            lt(y,I('139.5'))
            lt(0,V-V0(y))
        print('Old decisions',n,'bounds for durations 1 through',Tmax,':',' '.join(tested))


if __name__=='__main__':
    timing()
