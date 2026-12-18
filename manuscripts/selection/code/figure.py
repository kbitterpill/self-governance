"""Static vector figure for the accompanying mathematical paper."""
from math import exp, log, sqrt, pi
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
font_root=Path(reportlab.__file__).resolve().parent/"fonts"
for name in ("Vera","VeraBd"):
    pdfmetrics.registerFont(TTFont(name,str(font_root/(name+".ttf"))))
figs=Path(__file__).resolve().parents[1]/"figures"
figs.mkdir(exist_ok=True)
ink, sea, slate, grid, rust=[HexColor(t) for t in ("#152b3a","#00695e","#48606e","#cedada","#a44e30")]
def place(x,y,s,size=10,c=slate,align="l",bold=False):
    p.setFont("VeraBd" if bold else "Vera",size)
    p.setFillColor(c)
    (p.drawString if align=="l" else p.drawCentredString if align=="m" else p.drawRightString)(x,y,s)
def line(x,y,u,v,c=grid,lw=.55):
    p.setStrokeColor(c);p.setLineWidth(lw)
    p.line(x,y,u,v)
def curve(xs,ys,c=sea,lw=2.0):
    path=p.beginPath();path.moveTo(xs[0],ys[0])
    for x,y in zip(xs[1:],ys[1:]):path.lineTo(x,y)
    p.setStrokeColor(c);p.setLineWidth(lw);p.setLineJoin(1)
    p.drawPath(path,stroke=1,fill=0)
def dot(x,y,c=sea):
    p.setFillColor(c);p.circle(x,y,3.2,stroke=0,fill=1)
def axes(left,right,bottom,top,xlims,ylims,xt,yt):
    X=lambda x:left+(right-left)*(x-xlims[0])/(xlims[1]-xlims[0])
    Y=lambda y:bottom+(top-bottom)*(y-ylims[0])/(ylims[1]-ylims[0])
    for t,l in yt:
        line(left,Y(t),right,Y(t),slate if t==0 else grid)
        place(left-7,Y(t)-3,l,9,slate,"r")
    for t,l in xt:
        line(X(t),bottom,X(t),bottom-3,slate)
        place(X(t),bottom-15,l,9.3,slate,"m")
    return X,Y

def terms(m,k=195):
    r=k/m-k
    a=k/(k+2*r)
    s=sqrt(1-a*a)
    d=2*k/(9*k+6)+k/(12*k+1)
    Z=(1+s)/s*(1/3+1/(36*k)+2*(1+4/(9*k))/(9*(1-1/(3*r))))
    L=a/(1+s)/sqrt(2*pi)*(1+Z/k)/(1+d/k)
    first=(L+.008)/(1+L/sqrt(k))
    second=.006+(.2821+.010*m/(2*m-1)+.25*sqrt((1-m)/k))*sqrt(1-m)/(1-.399*sqrt((1-m)/k))
    return first,second
p=Canvas(str(figs/"bounds.pdf"),pagesize=(520,248),invariant=1,initialFontName="Vera")
place(43,232,"Scaled loss needed for the two comparisons",12,ink,bold=True)
place(503,232,"195 slots",10,slate,"r")
X,Y=axes(43,502,44,211,(.55,.95),(.065,.178),[(.55,"55%"),(.65,"65%"),(.72,"72%"),(.78,"78%"),(.85,"85%"),(.95,"95%")],[(.07,".07"),(.09,".09"),(.11,".11"),(.13,".13"),(.15,".15"),(.17,".17")])
p.setDash([3.5,3])
line(X(.78),44,X(.78),Y(.15),slate,.85)
p.setDash([])
floor=.153+.060/sqrt(195)
line(43,Y(floor),502,Y(floor),ink,1.6)
for j,col,lo,hi in [(0,sea,.55,.78),(1,rust,.78,.95)]:
    xs=[lo+(hi-lo)*i/250 for i in range(251)]
    ys=[terms(x)[j] for x in xs]
    curve([X(x) for x in xs],[Y(y) for y in ys],col,2.2)
place(X(.56),Y(floor)+5,"Proved lower bound     0.1573",9.8,ink,bold=True)
place(X(.638),Y(.118),"Time transfer",10,sea,"m",True)
place(X(.878),Y(.124),"Urn rule",10,rust,"m",True)
place(X(.786),Y(.080),"Switch at 78%",9,slate)
place(272,7,"Share of offers that can be taken",10,ink,"m")
p.showPage()
p.save()
