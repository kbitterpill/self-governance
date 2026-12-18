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


c=new("word",99)
label(0,87,"One copy of the first law replaces one copy of the second",10,ink,True)
for y,t in [(61,'Opponent'),(38,'First test'),(15,'Second test')]:
    label(1,y+1,t,9.2,text,True)
    for i in range(10):
        b=i<2 or 5<=i<8
        alt=(i==2 and y==38)or (i==8 and y==15)
        a=b or alt
        x=85+i*35+6*(i>=5)
        rect(x,y-4,32,17,rust if alt else teal if a else sheet)
        label(x+16,y+1,('a' if a else 'b')+('1'if i<5 else '2'),9.1,'#ffffff' if a else text,True,'c')
end()
c=new('arcs',196)
for i,(name,g,a,b) in enumerate([('Reversed priorities',.16,.7,.3),('Unequal stakes',.2,.9,.5)]):
    x=lambda t:17+230*i+147*t
    y=lambda t:22+147*t
    label(17+230*i,185,name,9.7,ink,True)
    line([(x(0),y(1)),(x(1),y(1)),(x(1),y(0))],light,.7)
    line([(x(0),y(1)),(x(0),y(0)),(x(1),y(0))],muted,.7)
    line([(x(0),y(0)),(x(1),y(1))],light,.8)
    curve(0,1-g,x,y,lambda s:(sqrt((1-g)*s)+sqrt(g*(1-s)))**2,rust,1.5,True)
    line([(x(0),y(0)),(x(0),y(g))],rust,1.1,True)
    line([(x(1-g),y(1)),(x(1),y(1))],rust,1.1,True)
    line([(x(0),y(0)),(x(b),y(a)),(x(1),y(1))],teal,1.75)
    dot(x(b),y(a))
    label(x(b)+5,y(a)-13,'('+str(b)+', '+str(a)+')',9.1,ink,True)
    for z in [0,1]:label(x(z),y(0)-11,str(z),8,muted,False,'c')
    label(x(0)-7,y(1)-2,'1',8,muted,False,'r')
    label(x(.52),y(.25),'Gain  '+str(g),10,teal,True)
end()
