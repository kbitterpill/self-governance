"""Certificates for the joint welfare boundary after subdivision.

Standard Python 3.11 or later. Exact fractions bound each function over
an entire interval at a time. The logarithm uses an explicit remainder.
The two-ratio classification and transfer to arbitrary lists are proofs
in the text. Here we check the algebra and the three-ratio example.
"""
from fractions import Fraction as F

class Band:
    def __init__(self,a,b=None):
        self.lo,self.hi=F(a),F(a if b is None else b)
        assert self.lo<=self.hi
    def __add__(self,y):
        y=band(y)
        return Band(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):return Band(-self.hi,-self.lo)
    def __sub__(self,y):return self+-band(y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        y=band(y)
        p=(self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi)
        return Band(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        assert self.lo*self.hi>0
        return Band(1/self.hi,1/self.lo)
    def __truediv__(self,y):return self*band(y).inv()
    def __rtruediv__(self,y):return self.inv()*y
    def __pow__(self,n):
        assert n>=0
        a=Band(1)
        for i in range(n):a*=self
        return a
    def within(self,L,H):
        assert F(L)<self.lo<=self.hi<F(H),(float(self.lo),float(self.hi))

def band(x):
    return x if isinstance(x,Band) else Band(x)

def log_bound(z):
    # z>=1. Enclose 2 atanh((z-1)/(z+1)) at both endpoints.
    assert z.lo>=1
    def calc(v):
        x=(v-1)/(v+1)
        p=2*sum(x**(2*i+1)/(2*i+1) for i in range(10))
        return p,p+2*x**21/(21*(1-x*x))
    return Band(calc(z.lo)[0],calc(z.hi)[1])

def data(r):
    a,b,c=12-11*r,12-r,12+3*r
    g=(1-r*r)*(13*r+444)/(3*b*(r+4)*a)
    L=-2*r/(1-r*r)+13/(13*r+444)+1/b-1/(4+r)+11/a
    dL=-2*(1+r*r)/(1-r*r)**2-169/(13*r+444)**2+1/b**2+1/(4+r)**2+121/a**2
    f=(1/r**2-1)/8
    df=-1/(4*r**3)
    ddf=3/(4*r**4)
    h=4*r/a+a/b-a/c-2*log_bound(c/b)
    dh=48/a**2-120/b**2+168/c**2-2*(3/c+1/b)
    ddh=1056/a**3-240/b**3-1008/c**3+18/c**2-2/b**2
    return g-F(49,144),g*L,g*(L*L+dL),f*h,df*h+f*dh,ddf*h+2*df*dh+f*ddh

def poly(r):
    return 1163*r**3+16412*r*r-21792*r+6912

def three():
    left,mid,right=F('0.595'),F('0.625'),F('0.65')
    assert F(12,31)<left<mid<right
    assert poly(left)>0>poly(mid) and poly(right)>0
    a=F(193,144)
    d=F('.00035')
    assert (a+d)**2-F('.031')**2<a*a
    assert d/F('.031')<F('.012')
    assert F('.012')*a/(1-F('.012')**2)<F('.031')
    # The high-radius branch is strictly concave in the gap coordinate.
    n=600
    for i in range(n):
        r=Band(left+(right-left)*i/n,left+(right-left)*(i+1)/n)
        m,dm,ddm,j,dj,ddj=data(r)
        dm.within('-.03','.03')
        ddm.within('-2','-.70')
        j.within('.031','.036')
        dj.within('.045','.06')
        ddj.within('-.16','.16')
    assert F('-.70')*F('.045')+F('.03')*F('.16')<0
    m,dm,_,j,_,_=data(Band(mid))
    m.within('.00033','.00034')
    dm.within('-.002','0')
    assert m.hi+F('.002')**2/(2*F('.70'))<d
    # A concrete improvement over the best single radius for Nash.
    # Half the rule r=5/8, half r=0.
    assert (a+m.lo/2)**2-(j.hi/2)**2>a*a
    print("Strict mixing, derivative bounds and the interior tangent verified.")

def algebra():
    # Recompute the two maximizing prefixes. Test the rational identities
    # at more points than the degrees after clearing denominators.
    for k in range(1,40):
        r=F(k,40)
        h=lambda v:1+(F(v,12)-1)*r
        g=lambda t,s:F((t-s)**2,24**2)*(1-r*r)/(h(t)*h(s))
        assert (10/h(1)>14/h(9))==(r>F(12,31))
        assert 14/h(1)>10/h(13)
        old=(g(23,9)+g(15,1))/2-F(49,144)
        new=(g(11,1)+g(15,1))/2-F(49,144)
        assert old==49*r*r*(407*r*r-752)/(144*(r*r-16)*(121*r*r-144))
        assert new==-poly(r)/(144*(r-12)*(r+4)*(11*r-12))
        m,_,_,j,_,_=data(Band(r))
        assert m.lo==m.hi==new
        R=lambda v:h(v)/h(1)
        # Difference of normalized imbalances of the reflected and
        # original intervals, written once as separate logarithms.
        f=(1-r*r)/(8*r*r)
        Fgap=lambda v:f*(R(v)-1/R(v)-2*log_bound(Band(R(v))))
        v=Fgap(15)-Fgap(11)
        assert max(v.lo,j.lo)<=min(v.hi,j.hi)
    # Two different costs with two relative valuations.
    for t,s,sign in [(F('.99'),F('.6'),-1),(F('.95'),F('.8'),1)]:
        x,y=2*t-1,2*s-1
        assert x*x+x*y+y*y>1
        assert (x*x+2*x*y+3*y*y-2)*sign>0

if __name__=='__main__':
    if not __debug__:raise SystemExit("Enable assertions.")
    algebra()
    three()
