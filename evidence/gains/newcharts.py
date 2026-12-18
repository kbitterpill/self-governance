"""Generate the vector figures in the research paper. Requires reportlab."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from math import sqrt,log1p
from pathlib import Path
import os
os.chdir(Path(__file__).resolve().parent)
ink="#19364A"; teal="#006F68"; rust="#AF431F"; text="#273B49"; muted="#516979";light="#D6E0DF";sheet="#EDF4F3"
def new(name,H):
    c=canvas.Canvas(name+'.pdf',pagesize=(448,H),invariant=1)
    c.setTitle(name)
    c.setLineCap(1)
    return c
def label(x,y,s,sz=9.2,color=text,strong=False,align='l'):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold' if strong else 'Helvetica',sz)
    {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[align](x,y,s)
def dot(x,y,color=teal):
    c.setFillColor(HexColor(color));c.circle(x,y,2.4,stroke=0,fill=1)
def line(points,col=ink,lw=.75,dash=False):
    c.setStrokeColor(HexColor(col));c.setLineWidth(lw)
    c.setDash([3,2] if dash else [])
    p=c.beginPath();p.moveTo(*points[0])
    for pair in points[1:]:p.lineTo(*pair)
    c.drawPath(p)
def end():
    c.showPage();c.save()
def curve(t0,t1,x,y,F,col,lw=1.7,dash=False):
    line([(x(t0+(t1-t0)*i/240),y(F(t0+(t1-t0)*i/240))) for i in range(241)],col,lw,dash)
def bisection(f):
    l=0; h=1-1e-15
    for _ in range(66):
        m=(l+h)/2
        if f(m)>0:h=m
        else:l=m
    return (l+h)/2
def I(z):
    if z<1e-4: return .5+z/3+z*z/4+z**3/5+z**4/6
    return (-log1p(-z)-z)/(z*z)
def D(z):
    if z<1e-4: return 2/3+z/9
    return (1-I(z)/(1/(1-z)-I(z)))/z
def equal(p):
    if p<=1/6: return .5+p
    return 4*p*(sqrt(1+1/(2*p))-1)
def optimum(p):
    if p==0 or p>=9/32:return equal(p)
    z=bisection(lambda z:p*D(z)*(2+(1-z)*D(z))-I(z)*(1-z*D(z))**2)
    t=D(z)
    return (1+p*t*t/(I(z)*(1-z*t)))/(1+t)

# The favorable-agenda and adverse-welfare frontier.
def wcut(x):
    d=bisection(lambda d:(1-x)*2*d*(1+d)-(1-d*d*x)**2-d*d*(1-x)*(1-d*d*x))
    return (1+d*d*(1-x)/(1-x*d*d))/(1+d)
c=new('frontier',168)
label(2,155,'Same potential gain, different priorities',10,ink,True)
def row(y,t,parts):
    label(3,y+2,t,8.5,ink,True)
    x=28
    for frac,col,cap in parts:
        c.setFillColor(HexColor(col))
        l=161*frac
        c.rect(x,y-3,l,17,fill=1,stroke=0)
        if cap:
            label(x+l/2,y+2,cap,8,'#ffffff' if col!=light else ink,False,'c')
        x+=l
label(3,136,'Three blocks in the limit',8.8,muted)
row(116,'A',[(.5,teal,'A only  50%'),(.5,light,'Shared  50%')])
row(97,'B',[(.5,light,'Shared  50%'),(.5,rust,'B only  50%')])
label(3,73,'Two blocks wanted by both',8.8,muted)
row(53,'A',[(.75,teal,'75%'),(.25,rust,'25%')])
row(34,'B',[(.25,teal,'25%'),(.75,rust,'75%')])
label(3,9,'Each row shows one person’s valuation.',8,muted)
label(230,155,'The price in the worst case',10,ink,True)
label(230,136,'Loss in percentage points',8.7,muted)
xx=lambda v:261+v/.20*171
yy=lambda u:35+u/.45*90
for u in (0,.1,.2,.3,.4):
    line([(xx(0),yy(u)),(xx(.20),yy(u))],light,.52)
    label(255,yy(u)-2.5,f'{u:.1f}',8,muted,False,'r')
for x in (0,.05,.10,.15,.2):
    label(xx(x),22,f'{x:.0%}',8,muted,False,'c')
curve(0,.2,xx,yy,lambda x:100*(wcut(0)-wcut(x**2)),teal,1.9)
p10=100*(wcut(0)-wcut(.01))
line([(xx(.1),yy(0)),(xx(.1),yy(p10))],rust,1,True)
dot(xx(.10),yy(p10),rust)
label(xx(.10)-4,yy(p10)+15,'0.10 pp',8.8,rust,True,'r')
line([(xx(.10)-6,yy(p10)+12),(xx(.10),yy(p10)+3)],rust,.75)
label(345,7,'Increase in gain on the first agenda',8.3,muted,False,'c')
end()

c=new('twocut',161)
label(4,148,'The old award schedule',10,ink,True)
label(240,148,'A layer made of two cutoffs',10,ink,True)
vals=[.91,.83,.71,.55,.36,.21,.12,.04]
for panel in range(2):
    x0=30 if panel==0 else 264
    xx=lambda j: x0+21*j
    yy=lambda v:31+96*v
    for v in (0,.5,1):
        label(xx(0)-6,yy(v)-2.5,f'{v:g}',8,muted,False,'r')
        line([(xx(0),yy(v)),(xx(8),yy(v))],light,.55)
    for j,z in enumerate(vals if not panel else [1,1,1,.5,.5,0,0,0]):
        c.setFillColor(HexColor(teal if not panel or z==1 else '#819BA9'))
        c.rect(xx(j)+1,yy(0),19,96*z,fill=1,stroke=0)
        label(xx(j+.5),18,str(j+1),8,muted,False,'c')
    if not panel:
        for pos in [.3,.7]:
            line([(xx(0),yy(pos)),(xx(8),yy(pos))],rust,.95,True)
            label(xx(8)+4,yy(pos)-2.5,str(pos),8,rust)
    else:
        for pos in [3,5]:
            line([(xx(pos),yy(0)),(xx(pos),yy(1)+3)],rust,.9,True)
        label(xx(4),yy(.5)+6,'½',9,ink,True,'c')
    label(xx(4),3,'Higher to lower relative value',8.2,muted,False,'c')
end()
