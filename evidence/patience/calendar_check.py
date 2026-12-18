"""Arithmetic for the finite versus permanent result and its regularity tests.
Run python3 -I -B calendar_check.py alongside duration_check.py and its inputs.
All comparisons use outward integer intervals. Displayed endpoints are rounded.
"""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
if not __debug__:raise SystemExit("Assertions required.")
with redirect_stdout(StringIO()):
    base=run_path(str(Path(__file__).with_name('duration_check.py')))
    rows=base['table']()
for n in 'I N box iv a d b e eold h k H p rho r t1 t2 t3 Q T R U A c0 c1 c2 c3 c4 c5 c6 gain cons F G ell m D log exp V0 price offer f y lt bisect'.split():globals()[n]=base[n]
X=I(145); Y=I('139.5'); Z=I(160)
def old_price(x):
    return max(c3.f(x,t3),c5.f(x,Q))
def baseline_calendar():
    ot=base['original']
    target=ot['at_target'](*ot['seeds'][1])
    print("Target absolute value",target)
    t=I('159.5');v=target
    for i in range(1,39):
        left,right=[ot['inverse'](t,v,u) for u in ot['prices']]
        k0=0 if left>right else 1
        lt([right,left][k0],[left,right][k0])
        u=[left,right][k0]
        if k0==1:lt(T,u)
        else:lt(u,T)
        lt(R,u,t,I('1.02')*u)
        v=log(u-t/a)+d*v
        t=u
        if i in (4,12,37,38): print('Old predecessor',i,t,v)
        if i==37:lt(145,"145.0852",t,"145.0853")
        if i==38:lt("144.9838",t,"144.9840",145)
def check_markov():
    y1=U;v=V0(U);L=I('.6')
    for n in range(1,10):
        y1,v,L=base['inverse_bound'](n,y1,v,L)
        lt("147.14",y1,160)
        print('S predecessor',n,y1,v-V0(y1))
    lt('149.48',y1)
    base['calendar_barrier'](y1,v-V0(y1),L)
def park():
    inv=base['inverse_bound']
    v1=base['original']['at_target'](*base['original']['seeds'][1])
    yy=I('159.5')
    for n in range(4):
        x1=max(base['original']['inverse'](yy,v1,quote) for quote in base['original']['prices'])
        v1=log(x1-yy/a)+d*v1;yy=x1
    L=I('.6')
    for t in range(1,5):
        yy,v1,L=inv(t,yy,v1,L)
    val=log(Y-yy/a)+d*v1
    lt('.0289',val-V0(Y))
    lt('.0012',G(yy/Y)+e*(v1-V0(yy))-price(5,Y))
    print('Five-step suffix at 139.5, first transfer',yy,'value excess',val-V0(Y))
    print('Acting gap',G(yy/Y)+e*(v1-V0(yy))-price(5,Y))

def entrance():
    # Uniform cost of a last large withdrawal.
    prices=[(3,'-.0661','-.0660'),(5,'-.0463','-.0462'),(5,'-.0254','-.0253'),
            (5,'-.0092','-.0091'),(5,'.00369','.00370')]
    for j,(i,L,H0) in enumerate(prices,1):
        z,v=offer(j,i)
        both=price(j,X,True)
        w=both[(i-3)//2]
        lt(L,w,H0)
        lt(both[(5-i)//2],w)
        print('Remaining',j,'best competing transfer',z,'consumption',X-z/a,
              'absolute continuation value',v,'gain',w)
    lt('-.00079',old_price(X),'-.00078')
    lt('-.000147',price(5,Y),'-.000146')
    lt('-.06261',price(1,Y),'-.06260')
    lt('-.05525',G(X/Y),'-.05524')
    lt('-.05525',G(X/Y),0)
    lt(0,F(X/Y))
    lt('-.0021',old_price(Z),'-.0020')
    lt('-.00069',gain(I('1.0005')),0)
    lt(log(I('1.0005'))*196,log(Z/X),log(I('1.0005'))*197)
    lt(price(1,Y),G(I('143.5')/Y))
    lt(R,I('143.5'),X,T,Z,U)
    lt(c3.f(I('143.5'),t3),0)
    lt(0,F(I('143.5')/Y))
    K0=1/((a-1)*eold)
    r=I('143.5')/Y
    lt('16.886',1/((a-1)*e),'16.887',
       '18.242',r/(e*(a-r)),'18.243','18.315',K0,'18.316')
    lt(d*(d*h-1/(a-1)),d*h-r/(a-r))
    print('Old local slope cutoff',K0,'final restoration requirement',r/(e*(a-r)))

def supporting_bounds():
    M=1/(a-1)-eold*h
    c=d*h-1/(a-1)
    J=(c+d)/(M-eold)
    lt(0,D,'.138')
    lt(eold*h,1/(a-1))
    lt(d+eold*c/M,1)
    lt(d+(eold+I('.185'))*J,1)
    lt('-.185',I('.2')/(a*exp(D)-I('.2'))-eold*h)
    lt(e*(h+1),1/(2*a-1))
    lt(I('.8')*exp(D/ell),1)
    for x in [I('54'),I('40'),I(36)]:lt(x,A)
    lt(t3,54,A,T)
    lt(Q/209,Q/U,'.8')
    lt('.29',t3/R,t3/100,'.8')
    lt(I('1.44')*I('159.5'),A*t1)
    lt(t3,X,T,I('159.5'),U)
    lt(0,c3.f(I(100),t3),I('.007'))
    lt(0,c5.f(I(209),Q))
    lt('-.007',c5.f(T,Q))
    lt('-.12',t3/(a*T-t3)-eold*h)
    lt(Q/(a*T-Q)-eold*h,'.32')
    lt(0,I('.6')*d,d*h-exp(I('.02'))/(a-exp(I('.02'))))
    lt(gain(exp(I('.02')))+eold*D,'-.007')
    lt(0,I('.4')*d+(c+I('.4')*d)*(I('.4')*eold+I('.12'))/(M-I('.4')*eold),'.4')
    lt(I('.6')*d+(c-I('.6')*d)*(I('.6')*eold+I('.32'))/(M+I('.6')*eold),'.6')
    lt(0,I('1.44')*X,209,250)
    lt('-.067',t3/(a*R-t3)-eold*h)
    oldJ=base['original']['base']['B']
    lt(t3/(a*oldJ-t3)-eold*h,'.09')
    lt(I('.138'),I('.6')*log(R/100))
    lt(I('.138'),log(I(209)/U))
    # No increase under permanent treatment.
    z,v=offer(5,5)
    L=bisect(lambda x:log(x-z/a)+e*v-p*log(k*x),139,140,16)
    lt('139.6842',L,'139.6843')
    lt(0,z/(a*160-z)-e*h)
    lt('.29',z/160,z/L,'.8')
    lt(X/exp(price(5,X)/m),'144.60')
    lt(4*I('1.6')-1,(1-1/(a*I('1.75')))/eold)
    print('Permanent attraction point',L,'uniform first upper bound',X/exp(price(5,X)/m))
    print('First separated old switch at',t2,'from',c0.y(t2),'to',c1.y(t2))

def run():
    entrance()
    supporting_bounds()
    baseline_calendar()
    park()
    check_markov()
    print('All comparisons passed.')
if __name__=='__main__':run()
