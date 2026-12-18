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


lo=.5;hi=1
for _ in range(60):
    u=(lo+hi)/2
    if u*(1+log(u/(1-u))/2)<1:lo=u
    else:hi=u
k=(lo+hi)/2
c=new("individual",142)
label(0,129,"First person's gain when only good one matters to that person",10,ink,True)
x=lambda s:31+397*(s-.5)/.5
y=lambda s:27+s*416
for v in [0,.1,.2]:
    line([(x(.5),y(v)),(x(1),y(v))],light)
    label(20,y(v)-3,format(v,'.1f'),9,muted,False,'r')
line([(x(k),y(0)),(x(k),y(.20))],muted,.65,True)
for s in [.5,.6,k,.8,.9,1]:
    label(x(s),14,'c' if s==k else format(s,'.1f'),9.5,ink,s==k,'c')
curve(.5,1,x,y,lambda s:max(0,k/(2*s)-.5),teal,2.8)
curve(.5,k,x,y,lambda s:k/(2*s)-.5,rust,1.2,True)
dot(x(k),y(0),rust)
textbox(x(.549),y(.177),"Required",rust,'l',9.4)
textbox(x(.74),y(.123),"Half is enough",teal,'l')
label(x(.74),y(.078),"No additional gain is needed",9.2,text)
label(x(.74),y(.078)-12,"once the other report reaches c.",9.2,text)
label(231,1,"Other person's value of good one",9.2,text,False,'c')
end()
