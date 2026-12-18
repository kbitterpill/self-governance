"""Rebuild the two illustrative vector figures after checking scalar_check.py.
Needs ReportLab with its bundled Vera fonts. Plotted values use floating
point. Proofs and endpoint brackets do not depend on this script.
"""
from pathlib import Path
from math import log10
import reportlab
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont

out=Path(__file__).resolve().parents[1]/'figures'
out.mkdir(exist_ok=True)
for font in ('Vera','VeraBd'):
    fm.registerFont(TTFont(font,str(Path(reportlab.__file__).parent/'fonts'/(font+'.ttf'))))

ink,sea,warm,grey,grid,tint,white=[HexColor('#'+a) for a in
        '152B3A 00695E A34511 415D69 CBD8D7 E0F2ED FFFFFF'.split()]
def create(stem):
    global c
    c=canvas.Canvas(str(out/(stem+'.pdf')),pagesize=(520,212),invariant=True,initialFontName='Vera')
    c.setTitle(stem)
    c.setAuthor('Self-Governance Research')
def text(x,y,value,size=8.5,color=ink,align='left',bold=False):
    c.setFont('VeraBd' if bold else 'Vera',size)
    c.setFillColor(color)
    f={'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[align]
    f(x,y,value)
def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,y,w,h,stroke=0,fill=1)
def path(points,col,width=1.7,dashes=None):
    c.setLineWidth(width)
    c.setStrokeColor(col)
    c.setDash(dashes or [])
    v=c.beginPath()
    v.moveTo(*points[0])
    for p in points[1:]:v.lineTo(*p)
    c.drawPath(v)
    c.setDash([])
def line(x0,y0,x1,y1,col=grid,width=.6,dash=None):
    path([(x0,y0),(x1,y1)],col,width,dash)
def dot(x,y,col,openpoint=False,r=2.55):
    c.setFillColor(white if openpoint else col)
    c.setStrokeColor(col);c.setLineWidth(1.15)
    c.circle(x,y,r,fill=1,stroke=1)
def tag(x,y,s,col,dash=None):
    line(x,y+2.6,x+16,y+2.6,col,1.7,dash)
    text(x+21,y,s,8,col)
def axis(i,title,xrange,yrange,xticks,yticks,xtitle,shade=None):
    ll=39+260*i;rr=ll+205;b=43;t=163
    trans=lambda coords,limits:lambda a:coords[0]+(coords[1]-coords[0])*(a-limits[0])/(limits[1]-limits[0])
    xp=trans((ll,rr),xrange)
    yp=trans((b,t),yrange)
    text(ll-25,192,title,10.2,ink,bold=True)
    if shade:rect(xp(shade[0]),b,xp(shade[1])-xp(shade[0]),t-b,tint)
    for yy,label in yticks:
        line(ll,yp(yy),rr,yp(yy),grey if yy==0 else grid,.75 if yy==0 else .5)
        text(ll-6,yp(yy)-2.7,label,7.9,grey,'right')
    for xx,label in xticks:
        line(xp(xx),b,xp(xx),b-3,grey)
        text(xp(xx),b-14,label,7.8,grey,'center')
    text((ll+rr)/2,7,xtitle,8.4,grey,'center')
    return xp,yp,ll,rr

R,delta,gamma=1.04,.97,.25
def score(x,beta,hold):
    eta=beta*delta
    m=(eta*R)**4
    q=1 if hold else max(1,(m*R+x)/(R+m))
    G=(R-x)**.75/(1-delta*x**.75)
    return 1e4*((R-x)**.75-(R-q)**.75+eta*((1-delta)*x**.75*G-(R*q-x)**.75))

def margin():
    create('delay-test')
    for i,beta in enumerate((.687,.688)):
        a,b=1.0319,1.03432
        ticks=[(t,f'{t:.3f}')for t in (1.032,1.033,1.034)]
        xp,yp,L,H=axis(i,('A    The delay that holding misses','B    When growth first becomes possible')[i],
            (a,b),(-2.60,1.12),ticks,[(t,str(t))for t in (-2,-1,0,1)],'Candidate growth factor',
            None if not i else (1.032638035629455,1.033561327941025))
        if i==0:
            tag(L,175,'Holding only',warm,[4,2]); tag(L+100,175,'Best delay',sea)
        else:
            tag(L,175,'Best delay',sea)
            rect(L+92,174,14,7,tint);text(L+111,175,'Passing factors',8,grey)
        for hold in ([True,False] if i==0 else [False]):
            vals=[]
            for j in range(501):
                x=a+(b-a)*j/500
                y=score(x,beta,hold)
                assert -2.60<y<1.12
                vals.append((xp(x),yp(y)))
            path(vals,warm if hold else sea,1.65,[4,2] if hold else [])
        text(L+3,yp(.77),'Weight '+str(beta),8.3,ink,bold=True)
        if i:
            for x in (1.032638035629455,1.033561327941025):
                dot(xp(x),yp(0),sea,False,2.3)
        else:
            x=1.0337
            line(xp(x),yp(score(x,beta,True)),xp(x),yp(score(x,beta,False)),grey,.7,[1.4,1.4])
            for hold in [True,False]:dot(xp(x),yp(score(x,beta,hold)),warm if hold else sea,r=2.3)
    c.showPage();c.save()

def choices():
    create('two-rules')
    x,r=1.032638035629455,.542651079615115
    m=(.688*delta*R)**4
    phi=x*(m+R-x)/(m*R)
    act=lambda k:max(x,(m*R*k+x*x)/(R+m))
    xp,yp,L,H=axis(0,'A    Within one step of the saving rule',(1,x),(-.08,1.72),
          [(1,'1'),(1.01,'1.01'),(1.02,'1.02'),(x,'1.03264')],[(v,f'{v:.1f}') for v in (0,.5,1.,1.5)],
          'Current wealth')
    text(L,175,'Next wealth above 1.032638…, ×1,000',8.1,grey)
    Y=lambda k:yp((act(k)-x)*1000)
    line(xp(phi),yp(0),xp(phi),yp(1.42),grey,.7,[2,2])
    path([(xp(k),Y(k)) for k in [1,phi,x]],sea,2.)
    dot(xp(1),Y(1),sea);dot(xp(phi),Y(phi),sea)
    dot(xp(x),Y(x),sea,True)
    text(xp(phi)-6,yp(1.36),'Switch at 1.02442',8,ink,'right',True)
    text(xp(1.011),yp(.15),'Constant target',8,sea,'center')
    xp,yp,L,H=axis(1,'B    Wealth from the same starting point',(0,10),(-2.82,.32),
          [(d,str(d)) for d in range(0,11,2)],[(log10(z),str(z)) for z in (1,.1,.01,.002)],'Periods elapsed')
    tag(L,175,'Saving',sea);tag(L+80,175,'Proportional',warm,[4,2])
    for z,col in [(x,sea),(r,warm)]:
        coords=[(xp(i),yp(i*log10(z)))for i in range(11)]
        path(coords,col,1.7,[4,2] if z==r else [])
        for point in coords[1:]:dot(*point,col,r=1.65)
    text(H-4,yp(-.23),'1.37874',8.3,sea,'right',True)
    text(xp(7.7),yp(-2.68),'0.00221',8.3,warm,'right',True)
    line(xp(7.9),yp(-2.62),xp(9.65),yp(-2.62),warm,.7)
    text(L+4,yp(-1.94),'Log scale',7.6,grey)
    c.showPage();c.save()
if __name__=='__main__':margin();choices()
