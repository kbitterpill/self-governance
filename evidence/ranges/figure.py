import io,contextlib
from pathlib import Path
import reportlab
fonts=Path(reportlab.__file__).parent/"fonts"
from ten_ranges import *
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
pdfmetrics.registerFont(TTFont("Vera",str(fonts/"Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraBold",str(fonts/"VeraBd.ttf")))
from reportlab.lib.colors import HexColor
with contextlib.redirect_stdout(io.StringIO()):
    cs=run()
points=[]
for i in range(-920,81):
    t=I(i)/20
    u=1+h*t
    # The full action maximum is used for the 21 marked observations.
    # For drawing, exclude cells far away only via the exact upper scores.
    p=sign_at(cs,t)
    points.append((i/20,(p.l+p.r)/(2*N)))
tests=[-45,-43,-41,-38.5,-36.5,-34,-32,-29.5,-27.5,-25,-23,-20.5,-18,-15.5,-13,-10.5,-7.5,-5,-2,0,3]
assert min(y for x,y in points)>-1.5 and max(y for x,y in points)<1.55
def draw(name):
 c=canvas.Canvas(name,pagesize=(456,166),invariant=1)
 c.setTitle("The ten saving intervals")
 navy='#193447';teal='#007763';rust='#a4421e';gray='#526977';grid='#d4dfe3'
 def txt(x,y,s,sz=8.5,bold=False,color=navy,align=0):
  c.setFont('VeraBold' if bold else 'Vera',sz)
  c.setFillColor(HexColor(color))
  [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,s)
 def line(x1,y1,x2,y2,w=.5,color=grid):
  c.setLineWidth(w);c.setStrokeColor(HexColor(color));c.line(x1,y1,x2,y2)
 X=lambda t:29+(t+46)*8.32
 Y=lambda p:85+35.5*p
 txt(1,154,'Gain from a lapse over holding steady',10.8,True)
 txt(455,154,'21 certified comparisons',8.6,False,gray,2)
 txt(28,138,'Every equilibrium reduces assets',8.6,True,rust)
 txt(445,138,'Saving is possible',8.6,True,teal,2)
 for y in [-1,0,1]:
  line(25,Y(y),450,Y(y),.6 if y else .8,grid if y else gray)
  txt(19,Y(y)-2.6,['-1','0','+1'][y+1],8,False,gray,2)
 for t in [-45,-40,-35,-30,-25,-20,-15,-10,-5,0]:
  line(X(t),36,X(t),32.8,.6,gray)
  txt(X(t),22,str(t),7.8,False,gray,1)
 txt(235,3,'Starting assets in the rescaled coordinate t',8.6,False,navy,1)
 c.setLineCap(1)
 for (x,y),(u,v) in zip(points,points[1:]):
  if y*v>=0:line(X(x),Y(y),X(u),Y(v),1.27,teal if y+v<0 else rust)
  else:
   w=x-y*(u-x)/(v-y)
   line(X(x),Y(y),X(w),Y(0),1.27,teal if y<0 else rust)
   line(X(w),Y(0),X(u),Y(v),1.27,teal if v<0 else rust)
 for t in tests:
  y=dict(points)[t]
  c.setFillColor(HexColor(teal if y<0 else rust));c.setStrokeColor(HexColor('#ffffff'));c.setLineWidth(.75)
  c.circle(X(t),Y(y),2.55,stroke=1,fill=1)
 c.showPage();c.save()
draw('regions.pdf')
