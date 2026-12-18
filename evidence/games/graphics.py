from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
ink='#192E39'
teal='#006E6B'
muted='#45636E'
amber='#994217'
light='#D4E1E1'
paper='#F0F6F5'
def fill(c,col): c.setFillColor(HexColor(col))
def text(c,x,y,s,size=9.5,face='Helvetica',color=ink,anchor='c'):
    c.setFont(face,size)
    fill(c,color)
    (c.drawString if anchor=='l' else c.drawRightString if anchor=='r' else c.drawCentredString)(x,y,s)
def line(c,x,y,x1,y1,col=light,weight=.6):
    c.setLineWidth(weight); c.setStrokeColor(HexColor(col))
    c.line(x,y,x1,y1)
def block(c,x,y,w,h,col):
    fill(c,col)
    c.rect(x,y,w,h,stroke=0,fill=1)
from math import atan2, sin, cos
warm='#FAF1EB'
def arrow(c,x,y,u,v,col=muted):
    line(c,x,y,u,v,col,1.1)
    a=atan2(v-y,u-x)
    for h in (-.5,.5):
        line(c,u,v,u-5*cos(a+h),v-5*sin(a+h),col,1.1)

def box(c,x,y,w,h,bg=paper,r=7):
    fill(c,bg); c.roundRect(x,y,w,h,r,stroke=0,fill=1)

bd='Helvetica-Bold'
reg='Helvetica'


from math import pi
def disc(c,x,y,col=teal,r=2.3):
    fill(c,col); c.circle(x,y,r,fill=1,stroke=0)
def dotpath(c,pts,col,w=1.7):
    c.setLineCap(1);c.setLineJoin(1)
    p=c.beginPath();p.moveTo(*pts[0])
    for x,y in pts[1:]:p.lineTo(x,y)
    c.setStrokeColor(HexColor(col));c.setLineWidth(w);c.drawPath(p,fill=0,stroke=1)


def create(file,h):
    c=Canvas(file+'.pdf',pagesize=(466,h),invariant=True);c.setTitle(file);return c
def end(c):c.showPage();c.save()

def summary():
    c=create('gap',139)
    for left,title,amount,explanation,last,fg,bg in (
        (0,'PROGRAM NEVER STOPS','0.65','The opening can be sustained.','No public lottery is needed.',teal,paper),
        (239,'PROGRAM STOPS','At most 0.60','The opening is impossible.','Even with public lotteries.',amber,warm)):
        box(c,left,0,227,137,bg)
        x=left+14
        text(c,x,114,title,9.3,bd,fg,'l')
        text(c,x,76,amount,25,bd,ink,'l')
        text(c,x,57,'Best payoff to player 1',10,reg,muted,'l')
        text(c,x,32,explanation,10.7,bd,fg,'l')
        text(c,x,16,last,10.5,reg,ink,'l')
    end(c)

def shape():
    c=create('boundary',177)
    X=lambda x:25+412*x
    Y=lambda y:21+(y-.4)*76
    xs=[i/500 for i in range(501)]
    h=lambda x:2-x-max(x-.25,0)**2
    for i in [0,.25,.5,.75,1]:
        line(c,X(i),Y(.4),X(i),Y(h(i)),light,.6)
        text(c,X(i),6,('%g'%i),9.4,reg,muted)
    dotpath(c,[(X(x),Y(h(x))) for x in xs],ink,1.3)
    for l,r,color in [(0,.25,teal),(.4,.401,teal),(.48,.481,teal)]:
        line(c,X(l),Y(h(l)),X(r),Y(h(r)),color,2.5)
    for xx,caption,off in [(.125,'Linear helper',-29),(.4005,'Curved helper',29),
                            (.48,'Computation',-45),(.65,'Opening',34)]:
        x,y=X(xx),Y(h(xx));color=amber if xx==.65 else teal
        disc(c,x,y,color,3.6)
        line(c,x,y+5*(1 if off>0 else -1),x,y+off,color,.9)
        text(c,x,y+off+(3 if off>0 else -11),caption,10,bd,color)
    text(c,X(.985),Y(2)+6,'Player 2',9.4,reg,muted,'r')
    text(c,X(.985),Y(2)-7,'is on the vertical axis.',9.4,reg,muted,'r')
    text(c,X(.01),Y(.4)+6,'Player 1',9.4,bd,ink,'l')
    end(c)

def branches():
    c=create('branches',158)
    box(c,0,39,114,80,paper)
    text(c,57,96,'Promise today',10.8,bd,teal)
    text(c,57,74,'(x, f(x))',13,bd,ink)
    text(c,57,55,'Both players mix.',9.6,reg,muted)
    for i,(name,note) in enumerate([('Return','Same promise'),('Program','Next instruction'),('Check','Verify a condition'),('Other rows','Keep the frontier sharp')]):
        y=138-i*39
        arrow(c,117,79,192,y,muted)
        box(c,197,y-15,268,31,paper if i!=2 else warm,5)
        text(c,209,y-4,name,10.8,bd,amber if i==2 else teal,'l')
        text(c,308,y-4,note,10.3,reg,ink,'l')
    end(c)
def inputs():
    c=create('inputs',122)
    for x,y,w,title,sub,fg,bg in [
        (0,62,118,'Opening','13 / 20',teal,paper),
        (161,62,124,'Load','Fraction = 1',teal,paper),
        (330,62,136,'Program','Read counter 1',teal,paper),
        (330,2,136,'Completion','Zero at entry',teal,paper),
        (130,2,154,'Unending loop','Positive at entry',amber,warm)]:
        box(c,x,y,w,48,bg)
        text(c,x+w/2,y+29,title,10.8,bd,fg)
        text(c,x+w/2,y+13,sub,9.7,reg,ink)
    arrow(c,122,86,157,86);arrow(c,289,86,326,86)
    arrow(c,398,61,398,51);arrow(c,329,65,284,30,amber)
    end(c)
def make():summary();shape();branches();inputs()

