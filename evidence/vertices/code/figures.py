"""Optional vector diagram. The source distribution includes its rendered version."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from itertools import product
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
for family in ("Vera","VeraBd"):
    pdfmetrics.registerFont(TTFont(family,str(Path(reportlab.__file__).parent/"fonts"/(family+".ttf"))))
ink="#162f40";teal="#00695e"; mist="#e4f2ed"; burnt="#ae531d"; clay="#fcecdc";gray="#56717e"
out=Path(__file__).resolve().parents[1]/"figures"
out.mkdir(exist_ok=True)
def color(s):return HexColor(s)
def text(x,y,s,h=11,c=ink,b=False,center=False):
    cv.setFont('VeraBd' if b else 'Vera',h)
    cv.setFillColor(color(c));(cv.drawCentredString if center else cv.drawString)(x,y,s)
def line(x,y,a,b,c,w=1.6,dash=False):
    cv.setLineWidth(w);cv.setStrokeColor(color(c))
    cv.setDash([4,3] if dash else []);cv.line(x,y,a,b);cv.setDash([])
def node(x,y,s,kind):
    edge,fill,tc=[(teal,teal,"#ffffff"),(teal,mist,teal),(burnt,clay,burnt),(ink,"#ffffff",ink)][kind]
    cv.setFillColor(color(fill));cv.setStrokeColor(color(edge));cv.setLineWidth(1.5)
    cv.circle(x,y,15,fill=1,stroke=1)
    text(x,y-3.5,s,10.5,tc,True,True)
cv=canvas.Canvas(str(out/"cube.pdf"),pagesize=(490,196),invariant=1)
cv.setTitle('One replacement at weight one third')
def pos(x,y,z):return (23+156*x+65*z,25+103*y+44*z)
P=(0,0,0);T=(1,1,0)
for a in product(range(2),repeat=3):
    for j in range(3):
        if a[j]:continue
        b=tuple(int(k==j) or a[k] for k in range(3))
        special=P in (a,b) or T in (a,b)
        line(*pos(*a),*pos(*b),burnt if T in (a,b) else gray if P in (a,b) else teal,1.6,special)
for a in product(range(2),repeat=3):
    t=3 if a==P else 2 if a==T else 0 if sum(a)%2 else 1
    node(*pos(*a),["1/3","2/3","T","P"][t],t)
line(282,9,282,188,"#c5d8d5",.7)
for y,label,description,k in [(161,'Removed occurrence','at the original position',3),(116,'Erased anchor','in the small vertex',2),(71,'All four odd corners','take the same value',0),(26,'Two even corners','take its complement',1)]:
    node(310,y,["1/3","2/3","T","P"][k],k)
    text(334,y+2,label,10.1,ink,True);text(334,y-12,description,10.2,gray)
cv.showPage();cv.save()
