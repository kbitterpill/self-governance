"""Vector figures for the manuscript. Tested with ReportLab 4.4.10."""
from pathlib import Path
from math import hypot
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

BASE=Path(__file__).resolve().parents[1]
navy='#10384A'
green='#006E64'
mango='#A1441C'
mint='#D9F0EC'
light='#FBE9DD'
gray='#526675'
rule='#C4D5D8'
white='#FFFFFF'
W=462

def paper(name,h):
    global c
    c=canvas.Canvas(str(BASE/(name+'.pdf')),pagesize=(W,h),invariant=1,pageCompression=1)
    c.setTitle(name)
    c.setAuthor('Anonymous')
    c.setLineCap(1)
def label(x,y,t,color=navy,sz=10,bold=False,at='center',ital=False):
    font='Helvetica-Bold' if bold else 'Helvetica-Oblique' if ital else 'Helvetica'
    c.setFillColor(HexColor(color))
    c.setFont(font,sz)
    f={'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[at]
    f(x,y-sz*.34,t)
def line(a,b,co=navy,width=1,dash=()):
    c.setDash(dash)
    c.setStrokeColor(HexColor(co)); c.setLineWidth(width)
    c.line(*a,*b)
    c.setDash([])
def rect(x,y,w,h,co):
    c.setFillColor(HexColor(co)); c.rect(x,y,w,h,fill=1,stroke=0)
def node(v,s='',color=navy,r=9):
    c.setStrokeColor(HexColor(color)); c.setFillColor(HexColor(white))
    c.setLineWidth(1.4); c.circle(*v,r,fill=1,stroke=1)
    if s: label(*v,s,color,sz=9,bold=True)
def arrow(a,b,t,off=(0,8),co=navy,pad=10,ts=10):
    x,y=a; X,Y=b; z=hypot(X-x,Y-y); u=(X-x)/z; v=(Y-y)/z
    X-=pad*u; Y-=pad*v
    line((x+pad*u,y+pad*v),(X,Y),co,1.3)
    p=c.beginPath(); p.moveTo(X,Y); p.lineTo(X-5*u+2.5*v,Y-5*v-2.5*u)
    p.lineTo(X-5*u-2.5*v,Y-5*v+2.5*u); p.close()
    c.setFillColor(HexColor(co)); c.drawPath(p,stroke=0,fill=1)
    label((a[0]+b[0])/2+off[0],(a[1]+b[1])/2+off[1],t,co,ts,True)
def fork():
    paper('fork',112)
    s=(14,53); v=(101,53); u=(180,87); w=(180,19); t=(261,53)
    arrow(s,v,'23')
    arrow(v,u,'92',(-6,8),green)
    arrow(u,t,'1',(6,8),green)
    arrow(v,w,'1',(-6,-8),mango)
    arrow(w,t,'110',(6,-8),mango)
    for pt,txt,co in [(s,'s',navy),(v,'v',navy),(u,'',green),(w,'',mango),(t,'t',navy)]:
        node(pt,txt,co)
    label(302,105,'Value of the prize',gray,9,True,at='left')
    for y,k,r,col,fg in [(84,'Below 120.6','Quit',light,mango),(62,'120.6 to <132','Start',mint,green),(40,'132 to <138.6','Quit',light,mango),(18,'138.6 and up','Start',mint,green)]:
        rect(300,y-9,159,18,col)
        label(307,y,k,navy,10,False,'left');label(450,y,r,fg,10,True,'right')
    c.save()

def gates():
    paper('gates',124)
    label(2,114,'READ A BIT',green,9,True,'left')
    label(234,114,'COMBINE TWO INPUTS',green,9,True,'left')
    line((216,8),(216,116),rule,.8)
    p=(18,32); q=(100,83); r=(184,32)
    arrow(p,q,'0',(-6,7),green)
    arrow(q,r,'a + w',(7,7),green)
    arrow(p,r,'a',(0,-10))
    for pt,v in [(p,'v'),(q,'u'),(r,'next')]:node(pt,v,green if pt==q else navy,11)
    p=(246,52); q=(318,52); u=(385,52); t=(318,92); b1=(448,84); b2=(448,20)
    arrow(p,q,'low - d',(0,-10),ts=9)
    arrow(q,t,'d',(-10,0),mango)
    arrow(q,u,'0',(0,-10))
    arrow(u,b1,'0',(-5,7),green);arrow(u,b2,'0',(-5,-7),green)
    for pt,v,col in [(p,'',navy),(q,'',navy),(u,'',navy),(t,'t',mango),(b1,'1',green),(b2,'2',green)]:
        node(pt,v,col)
    label(246,30,'out',gray,9)
    c.save()

def curve():
    paper('curve',145)
    X=lambda z:35+405*(z-1)/2.4
    Y=lambda r:32+(r-1)*85
    rect(X(1),Y(1),X(2)-X(1),85,'#F0F6F6')
    rect(X(3),Y(1),X(3.4)-X(3),85,'#F0F6F6')
    for r in (1,1.5,2):
        line((X(1),Y(r)),(X(3.4),Y(r)),rule,.75)
        label(27,Y(r),f'{r:g}',gray,9,at='right')
    label(35,134,'Largest limiting price jump',navy,10,True,'left')
    for z in (1,1.5,2,2.5,3,3.4):
        label(X(z),21,f'{z:g}',gray,9)
    label(237,7,'Ratio c of highest to lowest valuation',gray,9.5)
    for z in [2,3]:
        line((X(z),Y(1)),(X(z),Y(2)),gray,.7,(2,3))
    def func(z):
        h=(3+z)/4
        return 2 if z<=2 else min(2,max(1,3-z/h,(2*h-z)/(h-1)))
    p=c.beginPath();p.moveTo(X(1),Y(2))
    for j in range(1,481):
        z=1+j/200
        p.lineTo(X(z),Y(func(z)))
    c.setStrokeColor(HexColor(green));c.setLineWidth(2.2);c.drawPath(p)
    label(X(1.5),Y(1.66),'Full factor of two',green,10,True)
    label(X(2.63),Y(1.83),'Smaller jump',green,10,True)
    label(X(3.2),Y(1.45),'Factor',green,9,True)
    label(X(3.2),Y(1.29),'one',green,9,True)
    c.save()

def blocks():
    paper('blocks',155)
    # s=1/4, u=16, M=4. Use explicit truth rows, then negations.
    data=[]; outcomes=[]
    for bits in [[0,1,0,0],[1,0,0,1]]:
        data += [0]*40 + bits + [1]*20 + [0]*52 + [1-b for b in bits] + [1]*8
    score=[-5.5]
    for b in data:score.append(score[-1]+b-.25)
    assert [score[j] for j in range(0,257,64)]==[-5.5,-.5,-5.5,.5,-5.5]
    X=lambda x:33+x*1.595
    Y=lambda y:115+y*4.1
    for j in [0,128]:
        rect(X(j),21,X(j+64)-X(j),102,'#F0F6F6')
    label(33,143,'Excess accepted length over target',navy,10,True,'left')
    for v in [0,-5.5,-10,-15]:
        line((X(0),Y(v)),(X(256),Y(v)),gray if not v else rule,1 if not v else .6,() if not v else (2,3))
        label(26,Y(v),f'{v:g}',gray,9,at='right')
    for i,b in enumerate(data):
        rect(X(i),17,1.61,7,green if b else '#D3DCE0')
    for j in (64,128,192):
        line((X(j),18),(X(j),120),rule,.6,(2,2))
    path=c.beginPath();path.moveTo(X(0),Y(score[0]))
    for j,s in enumerate(score[1:],1):path.lineTo(X(j),Y(s))
    c.setStrokeColor(HexColor(navy));c.setLineWidth(1.55);c.drawPath(path)
    for i,k,col in [(64,'-0.5',mango),(192,'+0.5',green)]:
        c.setFillColor(HexColor(col));c.circle(X(i),Y(score[i]),3,fill=1,stroke=0)
        label(X(i)+14,128,k,col,10,True)
    for x,t in [(64,'First choice, 1 of 4'),(192,'Second choice, 2 of 4')]:
        label(X(x),6,t,navy,9,True)
    c.save()

def market():
    paper('market',165)
    def probability(x,c):
        return (max(0,min(c*x,132)-max(x,120.6))+max(0,c*x-max(x,138.6)))/((c-1)*x)
    for left,lo,hi,floor,vals,xtick,ytick,title in [
        (29,110,141,0,[(1.1,navy)],[110,120,130,140],[0,.5,.95],'Completion by cash offer'),
        (270,119.4,121,.90,[(1.099,green),(1.101,mango)],[119.5,120,120.5,121],[.90,.925,.95,.975],'Close-up near the first peak')]:
        X=lambda x:left+(x-lo)*184/(hi-lo)
        Y=lambda p:34+102*(p-floor)/(1-floor)
        label(left,154,title,navy,10,True,'left')
        for y in ytick:
            line((left,Y(y)),(left+184,Y(y)),gray if y==.95 else rule,.85,(2,3) if y==.95 else ())
            label(left-4,Y(y),f'{100*y:g}%',gray,8.5,at='right')
        for x in xtick:
            label(X(x),22,f'{x:g}',gray,8.5)
        label(left+92,8,'Cash offer',gray,9)
        for val,col in vals:
            points=set([lo,hi,120.6,132,138.6,120.6/val,132/val,138.6/val])
            points.update(lo+(hi-lo)*j/500 for j in range(1,500))
            path=c.beginPath()
            for x in sorted(points):
                if x<lo or x>hi: continue
                y=probability(x,val)
                if x==lo: path.moveTo(X(x),Y(y))
                else: path.lineTo(X(x),Y(y))
            c.setStrokeColor(HexColor(col)); c.setLineWidth(1.6)
            c.drawPath(path)
            x=132/val; y=probability(x,val)
            c.setFillColor(HexColor(col));c.circle(X(x),Y(y),2.7,fill=1,stroke=0)
        if left==29:
            label(X(115),Y(.74),'c = 1.10',navy,8,True)
            c.setFillColor(HexColor(navy));c.circle(X(138.6/1.005),Y(.95),2.7,fill=1,stroke=0)
        else:
            label(X(120.53),Y(.966),'c = 1.099',green,8.5,True)
            label(X(120.58),Y(.913),'c = 1.101',mango,8.5,True)
    c.save()

if __name__=='__main__':
    fork()
    gates()
    curve()
    blocks()
    market()
