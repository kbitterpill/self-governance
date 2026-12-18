from pathlib import Path
from math import sqrt,log,ceil

from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor



base=Path(__file__).resolve().parent
wd=base
ink='#162D42'; muted='#506577'; green='#006F63'; ochre='#AC581C'; gray='#D1DEE1'
title="The whole payoff set of the repeated prisoner's dilemma"
d1=(3*sqrt(33)-11)/16
d2=12/(9+sqrt(465))
d3=.447783718
dstar=.498688695913414

def chart(name,w,h):
    return canvas.Canvas(str(wd/(name+'.pdf')),pagesize=(w,h),invariant=True,pageCompression=1)

def text(c,x,y,s,size=9,align='l',color=ink,bold=False):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    {'l':c.drawString,'r':c.drawRightString,'c':c.drawCentredString}[align](x,y,s)

def lines(c,pts,color=ink,width=1,dash=()):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.setDash(dash)
    c.setLineJoin(1)
    path=c.beginPath()
    for i,(x,y) in enumerate(pts):
        (path.moveTo if i==0 else path.lineTo)(x,y)
    c.drawPath(path)
    c.setDash()

def marker(c,x,y,r,color=green):
    c.setFillColor(HexColor(color))
    c.circle(x,y,r,stroke=0,fill=1)

def sample(d,points=False):
    if d>=.5: return 3,2
    if d<=d1: return 2.5,2
    a=(1-d)/d; b=a/2; L=2*(1-d)
    def data(x):
        D=x-b; Q=x+b; E=x-L
        if d<=d2: return L*D/b,L*D/Q, x,0
        k=(x-a)/E
        y=2*L*D/(Q+sqrt(Q*Q-4*k*L*D))
        return L,y,a,k*y
    lo,hi=(1.5,a) if d<=d2 else ((sqrt(465)-3)/12,5/3)
    for _ in range(58):
        x=(lo+hi)/2
        x1,y1,_,_=data(x)
        val=L+d*(x1+y1-b)-x if d<=d3 else 4-2*x-(x-L)/y1
        if val>0: lo=x
        else: hi=x
    D=x-b; Q=x+b
    x1,y1,x0,y0=data(x)
    t2=(Q+sqrt(Q*Q-4*L*D))/2
    t=L*D/t2
    if points:
        chain=[(x,0),(x1,y1)]
        while len(chain)<80:
            x2,y2=L*D/(Q-x1),L*D/(Q-y1)
            if d<dstar and x2+y2<=x1+y1:break
            chain.append((x2,y2))
            x1,y1=x2,y2
        return chain,[(y,x) for x,y in chain]
    if d>=dstar: return 1+2*t,6
    alpha=(x0-t)/(t2-x0); beta=(t-y0)/(t2-y0); rho=t/t2
    n=1
    while (alpha-beta)*(1-alpha*beta*rho*rho**(2*n))<2*alpha*beta*(1+rho)*rho**n:
        n+=1
        assert n<350
    w=rho**n
    return 1+2*t+(t2-t)*w*(alpha-beta-2*w*alpha*beta)/((1+w*alpha)*(1-w*beta)),(2*n+3 if n>=2 else (5 if d<d2 else 4))

def value_figure():
    c=chart('values',454,234)
    px=lambda d:34+400*(d-.25)/.25
    py=lambda y:35+154*(y-2.5)/.5
    text(c,1,220,'Best equal payoff per player',11,bold=True)
    for off,label,col,dash in [(0,'Pure prescriptions',muted,()),(137,'Private mixing allowed',green,()),(300,'Delegation bound',ochre,(4,2))]:
        lines(c,[(off+1,204),(off+21,204)],col,1.8,dash)
        text(c,off+27,201,label,9,color=col)
    for y in [2.5,2.6,2.7,2.8,2.9,3.0]:
        lines(c,[(34,py(y)),(434,py(y))],gray,.55)
        text(c,27,py(y)-3,f'{y:.1f}',9,'r',muted)
    for d in [.25,.30,.35,.40,.45,.50]:
        x=px(d)
        text(c,x,21,f'{d:.2f}',9,'c',muted)
    text(c,234,3,'Discount factor',9.2,'c',ink,True)
    ds=sorted(set([.25+i*.25/720 for i in range(721)]+[d1,d2,d3,dstar,.48]))
    lines(c,[(px(d),py(1+(2-2*d)/(1.5-2*d))) for d in ds],ochre,1.7,(4,2.3))
    lines(c,[(34,py(2.5)),(434,py(2.5))],muted,1.6)
    lines(c,[(px(d),py(sample(d)[0])) for d in ds],green,2.1)
    lines(c,[(px(d1),py(2.5)+2),(px(d1)-18,py(2.5)+16),(px(d1)-45,py(2.5)+16)],muted,.6)
    text(c,px(d1)-49,py(2.5)+13,'Gains begin at 0.3896',9,'r',green,True)
    marker(c,px(d1),py(2.5),2.7)
    marker(c,px(.48),py(2.82),3.1)
    text(c,px(.48)+5,py(2.82)-12,'2.82',9.5,'l',green,True)
    marker(c,434,py(3),2.9)
    c.setStrokeColor(HexColor(muted)); c.setFillColor(HexColor("#FFFFFF"));c.setLineWidth(1)
    c.circle(434,py(2.5),2.7,stroke=1,fill=1)
    c.showPage();c.save()

def sets_figure():
    c=chart('sets',454,156)
    for i,(d,label) in enumerate([(.391,'Both mix'),(.48,'One mixes'),(.499,'Infinitely many corners')]):
        x0=12+152*i
        X,Y=sample(d,True)
        xmap=lambda x:x0+63*x
        ymap=lambda y:18+63*y
        text(c,x0,143,f'{label}',9,bold=True)
        text(c,x0,130,f'Discount {d:g}',8.5,color=muted)
        lines(c,[(xmap(0),ymap(5/3)),(xmap(1),ymap(1)),(xmap(5/3),ymap(0))],muted,.75,(2,2))
        path=c.beginPath(); path.moveTo(xmap(0),ymap(0))
        pos=X+Y[::-1]
        for x,y in pos:path.lineTo(xmap(x),ymap(y))
        path.close()
        c.setFillColor(HexColor('#D3ECE7'))
        c.drawPath(path,stroke=0,fill=1)
        lines(c,[(xmap(0),ymap(1.7)),(xmap(0),ymap(0)),(xmap(1.7),ymap(0))],muted,.6)
        lines(c,[(xmap(x),ymap(y)) for x,y in pos],green,1.35)
        lines(c,[(xmap(0),ymap(1.5)),(xmap(1.5),ymap(0))],ochre,.7,(1.7,2))
        for x,y in X[:5]+Y[:5]:marker(c,xmap(x),ymap(y),1.55)
        text(c,xmap(0),6,'0',7.5,'c',muted)
        text(c,xmap(1.5),6,'1.5',7.5,'c',muted)
        text(c,xmap(0)-3,ymap(1.5)-2,'1.5',7,'r',muted)
    c.showPage();c.save()

def memory_figure():
    c=chart('memory',454,177)
    px=lambda t:29+328*(t-2)/10
    py=lambda m:31+115*m/250
    text(c,1,161,'Minimum number of instructions',10.5,bold=True)
    for m in [0,50,100,150,200,250]:
        lines(c,[(29,py(m)),(357,py(m))],gray,.5)
        text(c,23,py(m)-3,str(m),8,'r',muted)
    for j in (2,4,6,8,10,12):
        text(c,px(j),17,'10',8,'c',muted)
        text(c,px(j)+5,20,'-'+str(j),6,'l',muted)
    text(c,197,2,'Distance below the critical discount',8.5,'c',ink,True)
    pts=[]
    for i in range(1001):
        z=2+i/100
        m=sample(dstar-10**(-z))[1]
        if i: pts.append((px(z),pts[-1][1]))
        pts.append((px(z),py(m)))
    lines(c,pts,green,1.25)
    for below,idx in [(.498688,93),(.4986886959,217)]:
        x=px(-log(dstar-below,10));y=py(idx)
        marker(c,x,y,2.8)
        text(c,x-4,y+4,str(idx),8.7,'r',green,True)
    lines(c,[(372,26),(372,149)],gray,.8)
    text(c,411,134,'At the limit',9,'c',ochre,True)
    text(c,411,108,'6',24,'c',ochre,True)
    text(c,411,95,'instructions',8.5,'c',muted)
    lines(c,[(387,py(6)),(436,py(6))],ochre,1.6)
    marker(c,411,py(6),3,ochre)
    c.showPage();c.save()


if __name__=="__main__":
    value_figure()
    memory_figure()
    sets_figure()
