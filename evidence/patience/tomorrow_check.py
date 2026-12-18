"""Arithmetic for A single patient successor. Python 3, standard library only.
Keep saving_certificate.py beside this file. Use python3 -I -B tomorrow_check.py.
"""
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
from runpy import run_path

if not __debug__:raise SystemExit("Assertions required.")
with redirect_stdout(StringIO()):
    base=run_path(str(Path(__file__).with_name('saving_certificate.py')))
for key in 'I N iv box inside log exp a d b e h k M C D r0 H c0 c1 c2 c3 c4 c5 c6 t1 t2 t3 t4 Q T R U t7 A gain cons bisect'.split():
    globals()[key]=base[key]
x=I(145);cap=I('1.44')
y,z=I(128),I(160)
def V0(t):return H+h*log(t)
def F(r):return cons(r)+d*h*log(r)
def lt(*args):
    args=[iv(t) for t in args]
    assert all(l<r for l,r in zip(args,args[1:])),args

def clip(L,t,R):
    if t<L:return L
    if t>R:return R
    lt(L,t,R)
    return t
cells=[(c0,I(1),t1),(c1,t1,t2),(c2,t2,t3),(c3,t3,t4),
       (c4,t4,Q),(c5,Q,T),(c6,T,I(210))]
def second(t,rate,cell):
    s,l,u=cell
    q=rate*d*s.s
    w=clip(l,s.m+(a*t-s.m)*q/(1+q),u)
    return log(t-w/a)+rate*d*s.V(w)
def aggregate(s,L,R):
    q=e*d*s.s/(1+e)
    w=clip(L,s.m+(a*a*x-s.m)*q/(1+q),R)
    t=(a*e*x+w/a)/(1+e)
    price=log(t-w/a)+d*s.V(w)
    return w,t,log(x-t/a)+e*price-(1+e*h)*log(k*x)
def path(t,w):
    premium=log(t-w/a)+d*V0(w)-V0(x)
    return cons(t/x)+e*premium,cons(t/x)+d*premium

def point(k):return I.box(k,k)
def upper(x):return point(x.hi+1)
def lower(x):return point(x.lo-1)
def Y(s,y,w):return s.m+(a*y-s.m)*w*d*s.s/(1+w*d*s.s)
def f3(eta,y):
    z=Y(c2,y,eta)
    return log((a*y-t3)/(a*y-z))+d*eta*(c3.V(t3)-c2.V(z))
def eval_mix(price_rate,y):
    return c6.f(x,y) - e*(1/price_rate-1)*log((a*y-A)/(a*y-Q))
def mixbest(s,digits=23):
    def slope(y):
        return -1/(a*x-y)+e/s*(1/(y-Q/a)-(1-s)/(y-A/a))
    y0=bisect(slope,65,85,digits)
    return y0,eval_mix(s,y0)
def cases():
    lt(t3,cap*c5.y(x))
    # Direct first interval and highest cost of a two-date deviation.
    t=c5.y(x)
    lt(44,t,45)
    lt(t3,cap*44)
    lt(t1,Y(c0,I(44),I('.25')))
    lt(t2,Y(c1,I(44),I('.25')))
    lt(t2,Y(c2,I(44),I('.25')),Y(c2,I(57),I('.39')),t3)
    for cell in cells[:2]:
        lt(second(I(44),I('.25'),cell),second(I(44),I('.25'),cells[2]))
    lt(f3(I('.39'),I(44)),0,f3(I('.25'),I(57)))
    lt(Y(c3,I(85),I('.39')),t3)
    lt(Y(c5,I(85),I(1)),Q)
    # For u >= 85, both restricted aggregate maxima decrease.
    for idx,z0 in [(3,t4),(5,Q)]:
        s,L0,U0=cells[idx]
        w=clip(L0,Y(s,I(85),I(1)),U0)
        lt(s.fixed(w).f(x,I(85)),'.100')
        lt(s.fixed(w).y(x),85)
    # Competitors outside cells 3 and 5.
    for i in [0,1,2,4,6]:
        lt(aggregate(*cells[i])[2],'.095')
    lt(aggregate(type(c0)(0,h,H),I(210),x*cap*cap)[2],0)
    lt(t4,A,Q,T)
    lt(c5.V(Q),V0(A))
    lt(Q,cap*69)
    for cell in cells[:5]:
        s,_,rr=cell
        lt(s.V(rr),c5.V(Q))
        lt(second(I(69),I('.75'),cell),log(I(69)-Q/a)+I('.75')*d*c5.V(Q))
    # Exact breakpoints.
    u25=bisect(lambda y:f3(I('.25'),y),44,57,35)
    p25=c5.f(x,u25);p3=c5.f(x,t)
    b3=bisect(lambda s:f3(s,t),'.25','.39',30)
    bQ=bisect(lambda s:mixbest(s,25)[1]-p3,'.75','.8',21)
    y1,pQ=mixbest(I(1))
    lt(V0(R),V0(U))
    lt(69,y1,mixbest(I('.75'))[0],72,85)
    lt(mixbest(I('.25'))[0],85)
    lt('.1046',p25,p3,pQ,'.13235')
    lt(mixbest(I('.39'))[1],p25)
    lt(mixbest(I('.75'))[1],p3,mixbest(I('.77'))[1])
    lt('.38599707',b3,'.38599708')
    lt('.76098116',bQ,'.76098117')
    lt('.38599',b3,'.38601')
    lt('.76098',bQ,'.76099')
    print('Price at .25, plateau and 1',p25,p3,pQ)
    print('Plateau endpoints',b3,bQ)
    return p25,p3,pQ

def geometry():
    lt(I('1.12')*129,I('1.12')*134,U)
    lt(R,a*d*129)
    lt(c6.V(I(210)),V0(R))
    for s0 in cells:
        lt(second(I(129),I('.25'),s0),log(I(129)-U/a)+I('.25')*d*V0(R))
    lt(e/(I(129)-U/a),1/(a*x-129))
    lt(1/(a*x-134),d/(I(134)-R/a))
    lt(gain(I(134)/x)+e*I('.052'),'.1046')
    lt('.13235',gain(I(129)/x)+e*F(a*d))
    lt(F(I(120)/x)+d*D,F(I(129)/x)+d*F(a*d))
    # Invariant derivative interval and strict curvature.
    lt(-I('.12'),1/(1-t3/(a*T))-(1+e*h))
    lt(1/(1-Q/(a*T))-(1+e*h),'.32')
    lt(d*I('.4')+(C+d*I('.4'))*(e*I('.4')+I('.12'))/(M-e*I('.4')),'.4')
    lt(d*I('.6')+(C-d*I('.6'))*(e*I('.6')+I('.32'))/(M+e*I('.6')),'.6')
    step=exp(I('.02'))
    P=(a-1)*(h+I('.4'))
    lt(1,d*(a/step-1)*(h-I('.6')))
    lt(e*P,1)
    rlb=(1-e*a*(h+I('.4'))/(1+e*h-I('.12')))/(1-e*(a/step-1)*(h+I('.4')))
    lt(0,rlb)
    lt((d*P-1)/((d-e)*P),rlb*rlb)
    print('Concavity comparison',(d*P-1)/((d-e)*P),rlb*rlb)


def prove():
    # Original price interval, barriers and all-path bound.
    lt(1,100,143,145,T,z,U,209,210,Q/r0,t7)
    lt('.0001',c3.f(I(143),t3))
    lt(0,c3.f(I(100),t3))
    lt(0,c5.f(I(209),Q),c5.f(I(210),Q))
    lt('-.007',c5.f(T,Q))
    lt('.29',Q/210,Q/T,'.8')
    lt('.29',t3/143,t3/100,'.8')
    lt(x*cap,209)
    lt(gain(I(143)/x)+e*D,'.032')
    lt(I('.007')*C/(M*(1-d)-e*C),'.014')
    lt(F(a*d)+d*I('.014'),'.052')
    lt(F(I(100)/120)+d*D,'.052')
    lt(F(I(120)/x)+d*D,'-.09')
    lt(r0,I(120)/x,1,a*d)
    lt(e*D,'.013')
    # A lower offer at date zero. At date one every smaller transfer loses.
    for first,weight,required,cut,vmax in [
        (61,'.225','.0916','135.5','-.018'),
        (57,'.25','.1032',134,'-.0286'),
        (51,'.30','.1162',132,'-.0434')]:
        u=I(first)
        lt(t3,cap*u)
        payoff=log(u-t3/a)+I(weight)*d*c3.V(t3)
        for cell in cells[:3]:
            s,_,upper=cell
            lt(s.V(upper),c3.V(t3))
            lt(second(u,I(weight),cell),payoff)
        offer=c5.f(x,u)
        lt(gain(I(cut)/x)+e*I('.052'),required,offer)
        lt(F(I(cut)/x)+d*I('.052'),vmax)
        print('Tomorrow at least',weight,'first offer',offer,'first transfer below',cut,
              'value below holding by more than',-I(vmax))
    lt(I('1.10')*(x-I(143)/a),x-I(134)/a)
    # The two-date unrestricted upper bound on deviation rewards.
    amax=None
    for i,cl in enumerate(cells):
        w,t,mx=aggregate(*cl)
        if i==3:
            assert w is t3
            lt('.12213',mx,'.12214')
        if i==5:
            assert w is Q
            lt(1,t,cap*x)
            lt(Q,cap*t)
            lt('.1323438',mx,'.1323439')
            amax=mx
        else:lt(mx,'.123')
        print('Two-date offer',i,mx)
    w,t,high=aggregate(type(c0)(0,h,H),I(210),x*cap*cap)
    lt(high,0)
    lt(gain(I(130)/x)+e*I('.052'),amax)
    lt(F(I(130)/x)+d*I('.052'),'-.059')
    # A strict successful path under the entire treatment interval.
    lt(1,y,cap*x)
    lt(1,z,cap*y)
    lt(T,z,U,210)
    lt(c5.f(z,Q),0)
    now,value=path(y,z)
    lt(amax,'.133','.1389',now)
    lt(0,cap*y-I(160))
    for rate in [I('.225'),I(1)]:
        ok=log(y-z/a)+rate*d*V0(z)
        losses=[]
        for cl in cells:
            penalty=ok-second(y,rate,cl)
            lt('.013',penalty)
            losses.append(penalty)
        print('Tomorrow at',rate,'smallest payoff advantage',min(losses,key=lambda q:q.lo))
    print('Two decisions to 160, current gain',now,'discounted gain',value)

    lt(c3.f(x,t3),0)
    lt(c5.f(x,Q),0)
    lt(c3.f(I(160),t3),0)

# Upper and lower end states for the inverse equations, found numerically.
# Integer intervals below check only what is needed about each candidate.
seeds=[
    ('159.49999999', '161.505141536323463847816625242330197644927584738321', '161.505141536298871022787880438354468686490618513703'),
    ('159.5', '161.505141536323463848861879974236217513570165328383', '161.505141536298871023954013021599351619073829078644'),
    ('159.50000001', '161.50514153632346384990713470629327206256280750418', '161.505141536298871025120145605012735546281672856562'),
]
def inverse(y,V,offer):
    u,v=offer
    t=exp(e*(v-V))
    lt(0,t,1)
    return (y-t*u)/(a*(1-t))

prices=[(t3,c3.V(t3)),(Q,c5.V(Q))]
def at_target(target,hi,lo):
    vals=[]
    for up in [True,False]:
        y=I(hi if up else lo)
        lt(T,y,U)
        V=V0(y)+(C*log(U/y) if up else 0)
        V=(upper if up else lower)(V)
        for _ in range(120):
            t=inverse(y,V,prices[1])
            l=(lower if up else upper)(t)
            lt(T,l,y,I('1.02')*l)
            V=(upper if up else lower)(log(l-y/a)+d*V)
            y=l
        diff=log(y/I(target))
        err=I(4)*point(max(diff.hi,-diff.lo))
        vals.append(upper(V+err) if up else lower(V-err))
    return box(vals[1],vals[0])

def backwards():
    Hs=[at_target(*xy) for xy in seeds]
    y=I('159.5')
    hv=Hs[1]
    diff=I('1e-8')
    hp=box((Hs[2]-hv)/diff,(hv-Hs[0])/diff)
    lt(0,hp)
    print('Target value and right derivative',hv,hp)
    for n in range(26):
        # g_n inverse cost just binding at the utility-maximizing second transfer.
        ystar=(y+1/(d*hp))/a
        cost=log((1-ystar/(a*x))/k)+e*(log(ystar-y/a)+d*hv-V0(x))

        yield n+2,y,ystar,cost,hv,hp
        xs=[inverse(y,hv,price) for price in prices]
        j=1 if xs[0]<xs[1] else 0
        lt(xs[1-j],xs[j])
        w=xs[j];u=prices[j][0]
        lt(R,w,y,I('1.02')*w)
        if j:lt(T,w)
        else:lt(w,T)
        fac=a*(y-u)/(a*w-u)/(1-e*(a*w-y)*hp)
        hp=a/(a*w-y)+(d*hp-1/(a*w-y))*fac
        hv=log(w-y/a)+d*hv
        y=w

def peak_price(beta):
    t=c5.y(x)
    if beta<I('.39'):
        u=bisect(lambda v:f3(beta,v),44,57,25)
        if t<u:return c5.f(x,u)
        lt(u,t)
    if beta<I('.75'):return c5.f(x,t)
    candidate=mixbest(beta,18)[1]
    if candidate<c5.f(x,t):return c5.f(x,t)
    lt(c5.f(x,t),candidate)
    return candidate

def wtest(profile,pt,ymin,ymax):
    y0,y1=I(ymin),I(ymax)
    lt(129,y0,y1,134)
    # The lower test uses one of the target preimages as an actual continuation.
    # The upper test uses a supporting tangent there, maximizing without a bound.
    def payout(y,z,H):return cons(y/x)+e*(log(y-z/a)+d*H-V0(x))
    proof=False
    for n,r,s,cost,H,Hp in profile[12:]:
        if payout(y0,r,H)>pt:proof=True;break
    assert proof
    proof=False
    for n,r,s,cost,H,Hp in profile[12:]:
        z=a*y1-1/(d*Hp)
        if payout(y1,z,H+Hp*(z-r))<pt:proof=True;break
    assert proof
    gap=(pt-(1-b)*cons(box(y0,y1)/x))/b
    assert exp(gap/h)<I('.989')
    if ymax=='129.674':assert exp(gap/h)<I('.98')
    print('Optimal first balance',ymin,ymax,'Welfare excess',gap,'Annuity ratio',exp(gap/h))
def timings():
    p25,p3,p1=cases()
    geometry()
    G=list(backwards())
    print('Dates, required second balances, critical first balances, treatment cutoffs')
    for n,r,s,cost,H,Hprime in G:
        if n<14 or n>26:continue
        lt(129,s,134)
        if n==14:
            lt(cost,p25)
            continue
        if n==26:
            lt(p1,cost)
            continue
        lt(p25,cost,p1)
        if n<=20:
            lt(cost,p3)
            bracket=('.25','.38')
        else:
            lt(p3,cost)
            bracket=('.77','1')
        # Bisection of a central value, with final recheck against the full interval.
        mid=point((cost.lo+cost.hi)//2)
        rt=bisect(lambda rr:peak_price(rr)-mid,*bracket,9)
        l=point(rt.lo-N//10**9)
        u=point(rt.hi+N//10**9)
        lt(peak_price(l),cost,peak_price(u))
        print(n,r,s,box(l,u))
    for spec in [(p25,'133.332','133.334'),(p3,'131.048','131.049'),(p1,'129.673','129.674')]:
        wtest(G,*spec)
prove()
timings()
