"""Integer interval proof of a 10-range witness in the BRY game.
Run python3 -I -B ten_ranges.py beside switches.txt. The file is proof data.
All bounds affecting a decision are outward integer bounds. Finite formulas
and the contract between this checker and the economic proof are in the note.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O.")

N = 10**140


def up(x, y):
    return -((-x)//y)


@lru_cache(None)
def floor_root(x, k):
    """Floored kth root of x/N, multiplied by N, verified exactly."""
    assert x >= 0
    a = x * (N**(k-1))
    if not a:
        return 0
    if k == 24:
        # Three exact square roots reduce the exponent to three.
        b, n = isqrt(isqrt(isqrt(a))), 3
    else:
        b, n = a, k
    # A short integer Newton iteration. The final check bears the proof.
    r = 1 << up(b.bit_length(), n)
    while True:
        w = ((n-1)*r+b//(r**(n-1)))//n
        if w >= r:
            break
        r = w
    assert r**k <= a < (r+1)**k
    return r


class I:
    def __init__(self, x):
        assert not isinstance(x, float)
        a = Fraction(x)*N
        self.l = a.numerator//a.denominator
        self.r = up(a.numerator, a.denominator)

    @classmethod
    def make(cls, l, r):
        assert l <= r
        z = cls.__new__(cls)
        z.l, z.r = l, r
        return z

    def __add__(self, b):
        b = iv(b)
        return I.make(self.l+b.l, self.r+b.r)

    __radd__ = __add__

    def __neg__(self):
        return I.make(-self.r, -self.l)

    def __sub__(self, b):
        return self+(-iv(b))

    def __rsub__(self, b):
        return iv(b)+(-self)

    def __mul__(self, b):
        b = iv(b)
        p = [x*y for x in (self.l,self.r) for y in (b.l,b.r)]
        return I.make(min(p)//N, up(max(p),N))

    __rmul__ = __mul__

    def __truediv__(self,b):
        b = iv(b)
        assert b.l > 0
        return self * I.make(N*N//b.r, up(N*N,b.l))

    def __rtruediv__(self,b):
        return iv(b)/self

    def __lt__(self, b):
        return self.r < iv(b).l

    def __gt__(self, b):
        return self.l > iv(b).r

    def __repr__(self):
        # Decimal bounds also round outward for display.
        def fmt(t):
            return ('-' if t < 0 else '+')+str(abs(t)//10**6)+'.'+str(abs(t)%10**6).zfill(6)
        return '['+fmt((self.l*10**6)//N)+', '+fmt(up(self.r*10**6,N))+']'


def iv(x):
    return x if isinstance(x,I) else I(x)


def root(x,k=24):
    x=iv(x)
    return I.make(floor_root(x.l,k),floor_root(x.r,k)+1)


def mx(values):
    return I.make(max(x.l for x in values),max(x.r for x in values))


def clip(x,l,u):
    return I.make(max(l.l,min(x.l,u.l)),max(l.r,min(x.r,u.r)))


# All parameters are exact rational numbers. We bound k^s as D*(1+eps^3)^s.
s=I('1/24')
gamma=1-s
D=I('1e-16')
eps=I('1e-384')
k=eps+eps*eps*eps*eps
a=1/(1-k)
d=1-eps
Kratio=root(1+eps*eps*eps)
ks=D*Kratio
P1=gamma+D*D*I('24/23')
G=(1+eps*P1)/Kratio-D  # eD/eps
h=D/gamma
assert I('.9999')<G<1
assert N>10**110
assert 1/a+(1+eps*eps*eps)/root(a*G,23)/(a*G)>I('1.5')


class Cell:
    # Exact scaled continuation A*(z-M)^s + B over a contiguous cell.
    def __init__(self, l,u,A,M,B):
        self.l,self.u,self.A,self.M,self.B=map(iv,(l,u,A,M,B))
        assert self.l<self.u and self.A>0
        base=a*G*self.A
        self.q=base*root(base,23)  # q=(a G A)^(24/23)
        self.denom=1+eps*self.q/a

    def V(self,z):
        return self.A*root(z-self.M)+self.B

    def target(self,x):
        z=(self.M+self.q*x)/self.denom
        return clip(z,self.l,self.u)

    def switch(self,z):
        return (z-self.M)/self.q + eps*z/a

    def score(self,x):
        z=self.target(x)
        # ( (x-eps*z/a)^s - x^s )/eps + G V(z).
        # Enclose the first divided difference at the midpoint of the
        # clipped target by the mean value theorem, then enclose the change
        # using the slope of the entire score. Cancellation is important.
        assert x>I('.24') and z>0 and z<6
        mid=(z.l+z.r)//2
        v=I.make(mid,mid)
        def neg_slope(w):
            c=x-eps*w/a
            return -s*root(c)/(a*c)
        left=neg_slope(v)
        right=-s*root(x)/(a*x)
        central=G*self.V(v)+I.make(left.l,right.r)*v
        dy=z-self.M
        slope=neg_slope(z)+s*G*self.A*root(dy)/dy
        return central+slope*I.make(z.l-mid,z.r-mid)

    def pin(self,l,u,Dn):
        return Cell(l,u,1,eps*self.l/a,d*D*self.V(self.l)-ks*Dn)

    def interior(self,l,u,Dn):
        return Cell(l,u,(1+d*D*self.A*root(self.q))/root(self.denom),
                    eps*self.M/a,d*D*self.B-ks*Dn)


def level0():
    q=(a*G)*root(a*G,23)
    x=1/a+(1+eps*eps*eps)/q
    lo=Cell(1,x,1,1/a,-ks)
    hi=Cell(x,5,(1+d*D*root(q))/root(1+eps*q/a),1/(a*a),-ks*(1+d))
    assert lo.l<lo.u<hi.u and hi.l>I('1.5')
    # At the first scale the upper formula remains valid to 600,
    # and no target beyond 5 can be optimal.
    assert hi.switch(5)>2
    return [lo,hi]


def next_level(cells,i,anchors,Dn):
    left,right=I('.25')+I('.01')*i,2-I('.01')*i
    # The ordered list specifies a candidate upper envelope. Each bracket
    # must straddle a genuine switch. No rounded root is taken on faith.
    controls=[(0,left)]
    for token in anchors.split():
        j,t=token.split(':')
        j=int(j)
        m,old=controls[-1]
        assert m<j<len(cells)
        w=I('1e-'+str(90-2*i))
        lo,hi=I(t)-w,I(t)+w
        assert old<lo<hi<right
        assert cells[m].score(lo)>cells[j].score(lo), (i,m,j,'left')
        assert cells[m].score(hi)<cells[j].score(hi), (i,m,j,'right')
        interval=I.make(lo.l,hi.r)
        assert cells[m].target(interval)<cells[j].target(interval)
        for l in range(m+1,j):
            assert cells[l].score(interval)<cells[m].score(interval), (i,l,'skipped')
        controls.append((j,interval))
    assert controls[-1][0]==len(cells)-1
    output=[]
    for a0,(j,l) in enumerate(controls):
        u=controls[a0+1][1] if a0+1<len(controls) else right
        cell=cells[j]
        # If this cell wins, it never uses a right endpoint, so no
        # missing one-sided endpoint is ever prescribed.
        assert cell.switch(cell.u)>u
        entering=cell.switch(cell.l)
        if entering<l:
            output.append(cell.interior(l,u,Dn))
        elif entering>u:
            output.append(cell.pin(l,u,Dn))
        else:
            assert l<entering<u, (i,j,'join')
            output.append(cell.pin(l,entering,Dn))
            output.append(cell.interior(entering,u,Dn))
    return output


def sign_at(cells,r):
    u=1+h*r
    # At i=26 the outside constant after division by eps is G*(k^s/D)*D^2.
    best=mx([c.score(u) for c in cells])
    return ((best+G*Kratio*D*D)/root(u)-P1)/(D*D/23)


def run():
    cells=level0()
    rows=Path(__file__).with_name('switches.txt').read_text().strip().splitlines()
    assert len(rows)==25
    Dn=I(1)
    for i,row in enumerate(rows,1):
        Dn=Dn*D
        cells=next_level(cells,i,row,Dn)
    # Bound the entire optimal correspondence on the chart via monotonicity.
    for u in (1-46*h,1+4*h):
        best=mx([cell.score(u) for cell in cells])
        for cell in cells:
            if cell.score(u).r>=best.l:
                assert 1-46*h<cell.target(u)<1+4*h
    # Consecutive test points alternate forced decline and possible saving.
    twice=[-90,-86,-82,-77,-73,-68,-64,-59,-55,-50,-46,-41,-36,-31,-26,
           -21,-15,-10,-4,0,6]
    assert all(x<y for x,y in zip(twice,twice[1:]))
    for i,j in enumerate(twice):
        val=sign_at(cells, I(j)/2)
        assert (val>I('.5') if i%2==0 else val<I('-.5')), (i,j,val)
        print(f"{j/2:6.1f}    {val}    {'failure' if i%2==0 else 'saving'}")
    assert (1+3*h)/(1-45*h)<1+I('1e-14')
    assert 1+3*h<I('1.01') and 1-45*h>I('.99')
    return cells


if __name__=='__main__':
    run()
