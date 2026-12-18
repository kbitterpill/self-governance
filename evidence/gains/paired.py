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
from math import log,exp
def rect(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,fill=1,stroke=0)
def textbox(x,y,t,color=ink,center='l',sz=9.5):
    c.setFont('Helvetica-Bold',sz)
    w=c.stringWidth(t)
    dx=0 if center=='l' else -w if center=='r' else -w/2
    rect(x+dx-2,y-1,w+4,sz+3,'#FFFFFF')
    label(x,y,t,sz,color,True,center)


c=new('two-values',164)
x=lambda s:24+340*(s-.5)
y=lambda t:18+258*(t-.5)
A=lambda v:max(v,(-v+sqrt(4-3*v*v))/2)
B=lambda v:max(v,-v+sqrt(2-2*v*v))
def region(lo,hi,col):
    points=[]
    for f,idx in [(lo,range(251)),(hi,range(250,-1,-1))]:
        for i in idx:
            v=i/250
            points.append((x((1+v)/2),y((1+min(1.,f(v)))/2)))
    path=c.beginPath()
    path.moveTo(*points[0])
    for a,b in points[1:]:path.lineTo(a,b)
    path.close()
    c.setFillColor(HexColor(col))
    c.drawPath(path,stroke=0,fill=1)
color1='#DFEBF2';color2='#FAE2CE';color3='#B8E4D8'
region(lambda v:v,A,color1)
region(A,B,color2)
region(B,lambda v:1,color3)
for L,C in [(A,ink),(B,teal)]:
    line([(x(.5+v/2),y(.5+L(v)/2))for v in (i/500 for i in range(501))if v<=L(v)<=1 and L(v)>v],C,1)
line([(x(.5),y(.5)),(x(.5),y(1)),(x(1),y(1)),(x(.5),y(.5))],muted,.7)
label(1,153,'Higher value t',9.5,ink,True)
for p in [.5,.75,1]:
    label(18,y(p)-3,format(p,'.2g'),8.4,muted,False,'r')
    label(x(p),7,format(p,'.2g'),8.4,muted,False,'c')
label(x(.7),6.5,'Lower value s',8.5,ink,True,'r')
for s,t,C in [(.6,.99,rust),(.8,.95,teal)]:
    dot(x(s),y(t),C)
for Y,col,title,L1,L2 in [(133,color3,'Both can gain','Each can beat the square rule','if gains may differ.'),(85,color2,'One must give something up','Any increase in total value cuts','the higher valuer below the rule.'),(37,color1,'Equality costs nothing here','The square rule maximizes both','the total and geometric mean.')]:
    rect(219,Y-1,10,10,col)
    label(237,Y,title,10.25,ink,True)
    label(237,Y-13,L1,9.2,text)
    label(237,Y-24,L2,9.2,text)
end()
