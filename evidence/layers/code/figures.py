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
def dot(x,y,s,face,fg="#ffffff",r=9):
    cv.setFillColor(color(face));cv.circle(x,y,r,fill=1,stroke=0)
    text(x,y-3,s,8.4,fg,True,True)

def example():
    global cv
    cv=canvas.Canvas(str(out/"ten.pdf"),pagesize=(500,230),invariant=1)
    cv.setTitle("The only two completions of ten records")
    C=[(1,0,1,0),(1,0,1,0),(0,1,2,0),(0,2,1,0),(2,1,1,2),(3,1,1,0),(2,3,2,0),(4,0,2,0),(4,3,1,2),(0,4,1,0)]
    text(0,216,"Ten layers",11,ink,True)
    text(188,216,"First table",10,teal,True)
    text(326,216,"Second table",10,burnt,True)
    for h,(a,b,u,v) in enumerate(C):
        x=4+h*49.6
        text(x+20,193,str(h+1),9,gray,True,True)
        rows,cols=sorted((a,b)),sorted((u,v))
        for k in (0,1):
            y=163-88*k
            f=teal if k==0 else burnt
            back=mist if k==0 else "#fceee3"
            cv.setFillColor(color(back));cv.roundRect(x-2,y-48,43.8,67,6,fill=1,stroke=0)
            for first,second in ((a,v if k else u),(b,u if k else v)):
                i=rows.index(first);j=cols.index(second)
                line(x+6+28*i,y-2,x+6+28*j,y-28,f,1.45)
            for i in range(2):
                dot(x+6+28*i,y,"R"+str(rows[i]),f)
                dot(x+6+28*i,y-30,"C"+str(cols[i]),"#ffffff",f)
    text(3,6,"Both tables use each displayed label once in its layer. The lines give the paired cells.",9.2,gray)
    cv.save()

def network():
    global cv
    cv=canvas.Canvas(str(out/"network.pdf"),pagesize=(500,162),invariant=1)
    cv.setTitle("One cycle from three disjoint edges")
    text(7,146,"Three selected edges",10,ink,True)
    text(220,146,"Connections inside a shared network",10,ink,True)
    # A schematic, not a wiring diagram.
    cv.setFillColor(color("#eff4f5"));cv.roundRect(189,13,292,118,8,stroke=0,fill=1)
    for i in range(3):
        y=113-40*i;x=38
        f=teal if i<2 else burnt
        line(x,y,117,y,f,2.4)
        line(117,y,219,y,gray,1.1)
        cv.setStrokeColor(color(gray));cv.setLineWidth(1.1)
        cv.bezier(8,y,6,y+25,230,y+18,444,y+18)
        line(8,y,x,y,gray,1.1)
        line(444,y+18,444,y,gray,1.1)
        dot(x,y,"R"+str(i+1),f)
        dot(117,y,"C"+str(i+1),f)
    for i in range(3):
        y=113-40*i
        cv.setStrokeColor(color(ink));cv.setLineWidth(1.8)
        cv.bezier(219,y,325,y,338,113-40*((i+1)%3),444,113-40*((i+1)%3))
        dot(219,y,"I"+str(i+1),ink)
        dot(444,y,"O"+str(i+1),ink)
    text(32,5,"Rows",8,gray)
    text(95,5,"Columns",8,gray)
    text(196,5,"Input terminals",8,gray)
    text(404,5,"Output terminals",8,gray)
    cv.save()

if __name__=='__main__':
    example()
    network()
