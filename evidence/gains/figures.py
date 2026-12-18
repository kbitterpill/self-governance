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
c=new('the-bound',178)
for panel in range(2):
    left,width=(29,175) if panel==0 else (264,173)
    label(left-27,165,["Welfare guaranteed","Gain from relaxing equality"][panel],10,ink,True)
    x=lambda p: left+width*2*p
    if not panel:
        y=lambda r:36+118*(r-.5)/.35
        ticks=[(.5,"50%"),(.6,"60%"),(.7,"70%"),(.8,"80%")]
    else:
        y=lambda r:36+118*r/4.35
        ticks=[(0,"0"),(1,"1"),(2,"2"),(3,"3"),(4,"4 pp")]
    for u,s in ticks:
        label(left-5,y(u)-3,s,8,muted,align='r')
        line([(left,y(u)),(left+width,y(u))],light,.53)
    for v,t in [(0,'0'),(.1,'10%'),(.2,'20%'),(.3,'30%'),(.4,'40%'),(.5,'50%')]:
        label(x(v),23,t,8,muted,align='c')
    v=9/32
    line([(x(v),36),(x(v),151)],muted,.7,True)
    label(left+width/2,6,"Smaller initial share",9,muted,align='c')
    if not panel:
        curve(0,.5,x,y,optimum,teal,2.1)
        curve(0,9/32,x,y,equal,rust,1.7,True)
        label(x(.5)-1,y(optimum(.5))-24,"82.84%",8.3,teal,True,'r')
        label(x(.015),y(.727),"Best total",8.8,teal,True)
        line([(x(.105),y(.72)),(x(.143),y(optimum(.143)))],teal,.7)
        label(x(.313),y(.563),"Equal gains",8.8,rust,True)
        line([(x(.310),y(.568)),(x(.16),y(equal(.16)))],rust,.7)
        dot(x(v),y(.75))
    else:
        curve(0,v,x,y,lambda p:100*(optimum(p)-equal(p)),teal,2)
        line([(x(v),36),(x(.5),36)],teal,2)
        dot(x(v),36)
        label(x(v)+6,139,"9/32",9,ink,True)
        label(x(v)+6,126,"cutoff",8.6,muted)
        label(x(v)+6,71,"No loss",8.7,teal,True)
        label(x(v)+6,59,"from equality",8.7,teal,True)
        dot(x(.10),y(100*(optimum(.1)-equal(.1))),rust)
        label(x(.127),y(3.63),'3.41 pp',8.4,rust,True)
end()

c=new('the-move',165)
label(2,151,'Moving the second person\'s stakes',10,ink,True)
label(446,151,'Reported shares of total value',8.8,muted,False,'r')
L,W=97,340
def band(y,vals,sign,neutral=False):
    label(69,y+6,sign,9,ink,True,'r')
    s=L
    for i,v in enumerate(vals):
        col=[teal, '#749694' if not neutral else '#697E88',ink][i]
        c.setFillColor(HexColor(col))
        c.rect(s,y,W*v-.9,19,stroke=0,fill=1)
        label(s+W*v/2,y+5.8,('%g'%(100*v))+'%',8.4,'#FFFFFF',True,'c')
        s+=W*v
label(2,129,'Before',9.2,muted,True)
band(105,[.6,.2,.2],"A")
band(84,[.3,.1,.6],"B")
label(2,59,'After',9.2,muted,True)
band(35,[.6,.2,.2],"A",True)
band(14,[.2,.2,.6],"B",True)
label(243,63,'B moves 10% from the first item to the second',8.6,muted,False,'c')
end()

c=new('surplus',158)
for k in range(2):
    origin=[26,260][k]
    x=lambda d:origin+181*d
    y=(lambda v:31+102*v) if k==0 else (lambda v:31+102*(v-.8)/.2)
    label(origin-24,145,["Gain over the outside lottery","Share of the maximum total"][k],10,ink,True)
    for v in ([0,.25,.5,.75,1.] if k==0 else [.8,.85,.9,.95,1.]):
        line([(origin,y(v)),(x(1),y(v))],light,.55)
        label(origin-5,y(v)-2.8,('%g'%v if not k else '%d%%'%round(100*v)),8,muted,align='r')
    for d in [0,.25,.5,.75,1.]:
        label(x(d),19,'%g'%d,8,muted,align='c')
    label(x(.5),3,"Disagreement",9,muted,align='c')
    if not k:
        curve(0,1,x,y,lambda d:d,rust,1.3,True)
        curve(0,1,x,y,lambda d:d*d,teal,1.9)
        label(x(.10),y(.59),"Known values",8.8,rust,True)
        label(x(.55),y(.13),"Truthful",8.8,teal,True)
        line([(x(.55),y(.18)),(x(.49),y(.49**2))],teal,.7)
    else:
        d0=sqrt(2)-1
        curve(0,1,x,y,lambda d:(1+d*d)/(1+d),teal,2)
        dot(x(d0),y(2*d0),rust)
        label(x(d0)+3,y(2*d0)+28,"82.84%",9.4,rust,True)
        line([(x(d0)+3,y(2*d0)+24),(x(d0),y(2*d0)+5)],rust,.8)
end()
