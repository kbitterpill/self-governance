"""Separate high-precision consistency checks for k=1,2,3, and fixed cutoffs.
This is a diagnostic. The rigorous interval proof uses bounds.cpp and tail.py.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
getcontext().prec=60
S=2**58
e=D(1).exp()
b2=(e**2-e)/(D(1-e+e**2).sqrt()-1)
q1=1-1/e
def bracket(fun,a,b):
    assert fun(a)*fun(b)<0
    z=fun(a)
    for _ in range(180):
        mid=(a+b)/2
        if fun(mid)*z>0:
            a=mid
        else:
            b=mid
    return (a+b)/2

# 1<x<=e gives x^2 Q2=(x-log x)^2.
# e<x<=b2 gives x^2 Q2=(e-1)^2+q1[(x-1)^2-(e-1)^2].
# V3's integrating factor then uses an elementary primitive on both pieces.
def middle(x):
    h=(e-1)**2*(1-q1)
    return h*(x-x.ln()) + q1*(x**3/3-D(3)*x**2/2+3*x-x.ln())
def last(x):
    return (1-2/b2)*(x**3/3-x**2/2)
def diff3(x):
    q=((e-1)**3+3*(middle(b2)-middle(e)+last(x)-last(b2)))/x**3
    return q-(1-3/x)
b3=bracket(diff3,b2,b2+1)
selected=[1,2,3,8,16,64,256,1024,4096,16384]
rows={int(i):(D(l)/S,D(h)/S) for i,l,h in
      (line.split() for line in Path("trace.big").read_text().splitlines())
      if int(i) in selected}
for j,b in enumerate((e,b2,b3),1):
    assert rows[j][0] < b-j < rows[j][1]
    print(j,"cutoff",str(1/b)[:20])
print("For display, midpoints of intervals for adaptive inverse cutoffs")
print("firms  fixed risk  news risk   reduction(%)   news efficiency")
for j,(l,h) in rows.items():
    f=1/e if j==1 else bracket(lambda x:(1+x*x.ln())**j+j*x-1,
                               D(1)/j-D(1)/j**2,D(1)/j)
    s=1-j*f
    t=1-j/(D(j)+(l+h)/2)
    if j>1:
        assert t<s
    print(f"{j:5d}  {s:.8f}  {t:.8f}  {(1-t/s)*100:10.5f}  {(1-t)/(1-q1**j):12.8f}")
