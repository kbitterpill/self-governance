"""One point for each announced duration. See duration_check.py."""
from pathlib import Path
import reportlab, math
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
for name in ('Vera','VeraBd'):
    pdfmetrics.registerFont(TTFont(name,str(Path(reportlab.__file__).parent/'fonts'/(name+'.ttf'))))
navy='#193447';teal='#007462';rust='#a44222';gray='#536874';grid='#d6e2e5'
c=canvas.Canvas('duration-figure.pdf',pagesize=(460,175),invariant=True)
c.setTitle("When the ten percent goal can first be reached")
def label(x,y,s,sz=8,bold=False,color=navy,align=0):
    c.setFont('VeraBd' if bold else 'Vera',sz)
    c.setFillColor(HexColor(color))
    [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,s)
def line(x1,y1,x2,y2,w=.5,color=grid):
    c.setLineWidth(w);c.setStrokeColor(HexColor(color));c.line(x1,y1,x2,y2)
def dot(x,y,r=1.7,color=teal):
    c.setFillColor(HexColor(color))
    c.circle(x,y,r,stroke=0,fill=1)

def n(t):
    if t<4:return [38,13,7,4][t]
    return t+(0 if t<=10 else 1 if t<=13 else 2 if t<=18 else 3 if t<=36 else 4)
def X(t):return 25+8.05*t
def Y(n):return 26+2.70*n
def area(l,r):
 c.setFillColor(HexColor('#e7f4ed'))
 c.rect(X(l),26,X(r)-X(l),130,stroke=0,fill=1)
label(0,164,'Decisions until wealth can first exceed 159.50',10,True)
area(3.55,10.45)
for j in [0,10,20,30,40]:
 line(25,Y(j),X(42),Y(j))
 label(19,Y(j)-3,str(j),8,False,gray,2)
for i in [0,4,10,15,20,25,30,35,40]:
 line(X(i),26,X(i),Y(48),.35)
 label(X(i),13,str(i),8,False,gray,1)
line(X(0),Y(0),X(42),Y(42),.75,gray)
for i in range(43):
 dot(X(i),Y(n(i)),1.9 if i>0 else 2.5,teal if 4<=i<=10 else (rust if i<4 else navy))
label(35,Y(38)-2,'38 with no change',8.3,True,rust)
label(X(4.4),Y(30),'Only durations 4 through 10',8.4,True,teal)
label(X(4.4),Y(26.4),'allow success by expiry',8.4,True,teal)
line(X(7),Y(24.7),X(7),Y(10),.5,teal)
label(X(42)+7,Y(46)-3,'First success',8.2,True,navy)
label(X(42)+7,Y(42)-4,'Expiry',8.2,False,gray)
label(194,1,'Number of decisions with greater patience',8.2,False,gray,1)
c.showPage();c.save()
