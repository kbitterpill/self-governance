"""Recreate the static boundary plot with ReportLab. No data inputs."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

file = Path(__file__).resolve().parents[1]/"figures"/"boundary.pdf"
file.parent.mkdir(exist_ok=True)
c = Canvas(str(file),pagesize=(500,215),invariant=1)
c.setTitle("A lower bound on expected saving")
c.setAuthor("")
navy,green,muted,edge,dot = "#152B3A","#00695E","#466074","#D7E3E5","#AE4E24"
def label(x,y,s,col=navy,sz=10,face="Helvetica",anchor="left"):
    c.setFont(face,sz)
    c.setFillColor(HexColor(col))
    {"left":c.drawString,"mid":c.drawCentredString,"right":c.drawRightString}[anchor](x,y,s)
def line(x,y,w,z,col=edge,width=.7):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(col))
    c.line(x,y,w,z)
X = lambda j: 36+106*j
Y = lambda t: 35+5.35*t
def bound(j):
    # Gross return first 1+j/100, then 1.04. First consumption 104, next cash 154.
    alpha=(100/(100+j)-25/26)/(1-25/26)
    return 52*alpha/(1+alpha)
label(6,202,"Balance after the second purchase, including interest",muted,10,"Helvetica-Bold")
for t in [0,5,10,15,20,25]:
    label(27,Y(t)-3,str(t),muted,9,anchor="right")
    line(X(0),Y(t),X(4),Y(t))
for j in range(5):
    label(X(j),19,str(j)+"%",muted,9,anchor="mid")
label(249,2,"First return when the later return is 4%",muted,10,"Helvetica",anchor="mid")
poly=c.beginPath()
poly.moveTo(X(0),Y(0))
for i in range(401):
    j=i/100
    poly.lineTo(X(j),Y(bound(j)))
poly.close()
c.setFillColor(HexColor("#E5F2F0"))
c.drawPath(poly,fill=1,stroke=0)
for i in range(1,401):
    j=i/100
    line(X(j-.01),Y(bound(j-.01)),X(j),Y(bound(j)),green,2.35)
c.setDash(3,2)
line(X(2),Y(1.04),X(2),Y(bound(2)),muted,1)
c.setDash([])
for t,col in [(bound(2),green),(1.04,dot)]:
    c.setFillColor(HexColor(col))
    c.circle(X(2),Y(t),3.4,fill=1,stroke=0)
label(X(2)+8,Y(bound(2))+4,"Forecast above 17.10",green,11,"Helvetica-Bold")
label(X(2)+8,Y(1.04)+5,"Actual 1.04",dot,11,"Helvetica-Bold")
label(50,69,"Forecast error required",green,10,"Helvetica-Bold")
label(50,55,"if actual saving is in this region",muted,9)
label(352,168,"No conclusion from",muted,9)
label(352,156,"this bound alone",muted,9)
c.setFillColor(HexColor("#FFFFFF"))
c.setStrokeColor(HexColor(green))
c.setLineWidth(1.6)
c.circle(X(0),Y(26),2.7,fill=1,stroke=1)
c.save()
