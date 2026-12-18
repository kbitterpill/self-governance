"""Independent identities and bounds for the general-discount supplement.
No attempt is made to materialize thousands of redundant auxiliary labels.
"""
from fractions import Fraction as F
from math import ceil
if not __debug__:raise RuntimeError("Keep assertions enabled")
Z,I=F(0),F(1)
def validate(d):
    eta=1-d;A=F(1,4);h=eta/100;tau=eta/100
    K=ceil(200/eta);n=ceil(10/eta)
    r=F(1000)*(K+1)/eta
    w=1/(100*r)
    assert w==eta/(100000*(K+1))
    l=h/2+A
    q=A+2*h
    b=A+4*h
    assert 2*w<h/2
    assert q+w/16<b
    D=eta/100
    radius=F(1)+eta/50
    T=A+h
    def f(x):
        return 2-x-tau*(max(x-T,0)**2-max(x-1,0)**2)
    def cap(x):return 1+2*tau*max(Z,min(x,I)-T)
    assert 1-eta/4>d*radius
    assert (K+1)/r==eta/1000
    assert eta/100>d*radius*(K+1)*w
    assert 100*radius*w<F(1,2)
    assert eta*A+5*h+eta/2000<F(31,100)*eta
    theta=eta/10000
    for s1 in (-7,-1,Z,F(5,7),I):
        for s2 in (-7,Z,I):
            sq=theta*(s1*s1+s2*s2)
            Q=(1-sq)/(K*K)
            L=1-2*theta-Q
            ma=radius*(1+14*theta+1/F(K))/(1-2*theta-F(1,K*K))
            assert 0<Q and 0<L and 0<ma<=1+eta/10
            for c in (F(3,4),q+w/32,b):
                p1=b+w/(80*K)
                p2=b+w/(60*K)
                center=q+w/32
                slope=(cap(c)-theta*s1*cap(p1)-theta*s2*cap(p2)+Q*K*cap(center))/L
                assert 0<slope<=ma and d*slope<1
                data=[(p1,s1,theta),(p2,s2,theta),(center,-K,Q),(l+w/8,slope,L)]
                for dx in (Z,-w/(200*K),w/(200*K)):
                    x=c+dx
                    assert all(y+k*dx>=A for y,k,v in data)
                    assert q<=(center-K*dx)<=q+w/16
                    assert l<=l+w/8+slope*dx<=l+w/4
                    assert sum(v*(f(y+k*dx)-f(y)) for y,k,v in data)==f(x)-f(c)
                    rho=F(1,2)+100*(f(x)-f(c))
                    assert 0<rho<1
                    H0=eta*f(c)-D/2
                    F0=H0+d*f(x)
                    total=Z
                    for y,k,v in data:
                        ai=H0+D+d*(f(c)-f(y))+d*f(y+k*dx)-F0
                        assert ai>0
                        total+=rho*v*ai
                        assert 0<(1-d*k)/r<=eta/1000
                    assert F0+total==f(x)
    for i in {0,n//2,n-1}:
        beta=F(n+i+1,n+i)
        width=w*F(n+i,4*n)
        assert beta*width==w*F(n+i+1,4*n)
        assert 1<beta<=1+eta/10 and d*beta<1
        m=1/beta
        for x in (l,l+width/2,l+width):
            z=l+beta*(x-l)
            assert m*(f(z)-f(l))==f(x)-f(l)
            assert slope<1/d
    assert F(2*n,n)==2
    print("Discount",d,"K",K,"L stages",n,"relative graph slack",float(1-eta/4-d*radius))
if __name__=="__main__":
    for d in (F(1,100),F(1,16),F(1,2),F(2,3),F(9,10),F(99,100),F(9999,10000)):
        validate(d)
