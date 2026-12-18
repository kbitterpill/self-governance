"""Exact arithmetic checks for the displayed examples. Python 3.10+."""
from fractions import Fraction as F
from forecast import account,unrestricted_cutoff,root_bracket

if not __debug__:
    raise RuntimeError("Run this verification without optimization.")

R,r=F("1.04"),F("1.02")
first=account(104,153,R,r,R)
assert first['cash_at_first_date']==F(13004,51)
assert first['cash_at_second_date']==154
assert first['price_only_forecast_strictly_above']==F(325,19)
assert first['with_longer_transfer_strictly_above']==F(52,3)
assert first['after_ban_first_purchase_at_least']==153
assert first['fixed_transfer_compensation_at_least']==F(49,52)
same=account(104,153,R,R,R)
assert same['finite_commitment_forecast_strictly_above']==F(1300,233)
assert same['after_ban_first_purchase_at_least']==153
assert same['must_err_if_finite_commitments']
assert unrestricted_cutoff(104,153,R)==F(8281,500000)
lo,hi=root_bracket(104,154,R)
assert lo<unrestricted_cutoff(104,154-lo/R,R)
assert hi>=unrestricted_cutoff(104,154-hi/R,R)
assert F("0.01689")<lo<hi<F("0.01690")
print("Both opening records, forecast floors, compensation and the weaker test agree.")

D,A,a=F("1.035"),F(10)**-5,F(10)**-11
discount=D/R
bound=3/(1-discount)
g=D/A-1
assert 0<a<A<D<R and A*bound<1/(32*R)
z=F(154,104)
y=F(153,104)
T=(z-y)*R
assert z==1+1/(2*R) and T==F(1,100)

def check_price(rate, sigma, cstar, tau):
    assert z>cstar>=y and sigma>1 and sigma*a<A
    assert rate*(D-g*sigma*a)>R*sigma
    assert 0<z-rate*(cstar-1)<1
    assert tau==0 or rate/R<tau<1
    assert (D-g*sigma*a)>1 and (z-1)*R<1
    # Reconstruct every affine piece of the first objective above c=1.
    def u(c):
        return min(c,F(1))+a*(sigma*max(F(0),min(c,y)-1)+tau*max(F(0),min(c,cstar)-y))
    def W(s):
        assert 0<=s<=1+F(3,4)/R
        return s if s<=1 else 1+D*(s-1)-g*(u(s)-1)
    m=1+z/rate
    candidates={F(1),y,cstar,m}
    candidates|={m-b/rate for b in [F(1),y,cstar,z]}
    def payoff(c):
        return u(c)+a/R*W(rate*(m-c))
    assert all(payoff(c)<max(payoff(F(1)),payoff(cstar))
               for c in candidates if c not in {1,cstar})
    diff=(payoff(F(1))-payoff(cstar))*R/a
    algebra=(D-1)*(z-1)+rate*(cstar-1)-(R+g*a)*(sigma*(y-1)+tau*(cstar-y))
    assert diff==algebra
    assert u(cstar)<3 and W(z)>u(z)
    return diff

l,rhs=F("1.014"),F("1.01505")
j=F("153.5")/104
tau=F(".99")
fl=check_price(r,l,j,tau)
fr=check_price(r,rhs,j,tau)
assert fl>0>fr
root=l+fl/(fl-fr)*(rhs-l)
assert check_price(r,root,j,tau)==0
assert check_price(R,l,y,F(0))>0
print("The opening global deviation comparison changes sign at",root,
      "in the auxiliary utility. The constant-return comparison is strict.")

# Section B.1. Reproduce a member of the sequence, including both discount
# maximizations, by a finite affine-vertex check in wealth and saving.
R=F(2);D=F(3,2);d=D/R
eps=F(1,1000)
kap=F(1,128)
A=1-eps; b=A-eps/4; g=(D-A)/(A-b)
H=1+3*eps/4; M=A+eps**4; j=kap*eps
t=(M-A+2*R*(1-M)*j)/(A*(d*H-1)+M*(1-1/R))
z=1+t/R
w0=1-2*j+z/R
w1=1-j+z/R
wp=1+z/R
assert A<M<b*H<A*H<1 and b*D>1
assert z/R<1<z<w0<w1<wp
assert t>0 and 2*A*(1+g)*(1-M)*j<M*(1-A)*(w0-z)
def u0(c):
    assert c>=0
    return H*min(c,t)+max(0,min(c,F(1))-t)+M*max(0,c-1)
def val(w):
    if w<=1:
        return u0(w)
    return u0(F(1))+D*H*(min(w,z)-1)+M*max(0,w-z)+(1+g)*(1-M)*min(2*j,max(0,w-w0))
def opt(w,k):
    knots={F(0),t,F(1),z,w0,wp,R*w,R*(w-t),R*(w-1)}
    choices={s:u0(w-s/R)+k/R*val(s) for s in knots if 0<=s<=R*w}
    f=max(choices.values())
    return f,{s for s,v in choices.items() if v==f}
knots={F(0),t,F(1),z,w0,wp,w1}
wealths=knots|{s/R+c for s in knots for c in [F(0),t,F(1)]}
for w in wealths:
    actual,_=opt(w,A)
    tempting,_=opt(w,b)
    assert val(w)==(1+g)*actual-g*tempting
assert opt(z,A)[1]=={t} and opt(w1,A)[1]=={z}
print("The finite comparisons for the opposite-order example hold exactly.")

