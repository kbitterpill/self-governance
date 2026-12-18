"""Reproduce the common two-cutoff policy on finite discrete examples.

Each offer is a dict {nonnegative reward: probability}, with probabilities
as integers, Fractions, or strings like "1/7". The target u must be rational.
Use --help for examples. The printed lower endpoint is a finite-precision
implementation, not the exact real root used in the theorem.
"""
from fractions import Fraction as Q
from math import comb
from argparse import ArgumentParser


def prepare(laws, k):
    vals=[]
    if k<1:
        raise ValueError("Capacity must be positive")
    for law in laws:
        if any(isinstance(v,float) or isinstance(p,float) for v,p in law.items()):
            raise ValueError("Use exact input")
        a={Q(v):Q(p) for v,p in law.items() if Q(p)!=0}
        if not a or min(a)<0 or min(a.values())<0 or sum(a.values())!=1:
            raise ValueError("Each label must have a finite nonnegative law")
        vals.append(a)
    if len(vals)<k:
        raise ValueError("With fewer than k offers just take them all")
    vals.extend([{Q(0):Q(1)}]*(max(0,2*k-len(vals))))
    return vals


def qualify(laws,q):
    values=sorted(set().union(*(set(law) for law in laws)),reverse=True)
    if q<0 or q>len(laws):
        raise ValueError("Mass outside the list")
    for v in values:
        eq=sum(law.get(v,Q(0)) for law in laws)
        if q<=eq:
            z=q/eq
            break
        q-=eq
    def frac(t):
        return Q(t>v)+z*(t==v)
    x=[sum(p*frac(t) for t,p in law.items()) for law in laws]
    y=[sum(t*p*frac(t) for t,p in law.items()) for law in laws]
    return v,z,x,y


def expected_count(probs,k):
    # Keep probabilities of counts strictly less than k.
    c=[Q(1)]+[Q(0)]*(k-1)
    for p in probs:
        c=[m*(1-p)+p*z for m,z in zip(c,[Q(0)]+c[:-1])]
    return k-sum((k-i)*m for i,m in enumerate(c))


def benchmark(laws,k):
    v=sorted(set().union(*(set(l) for l in laws)))
    prev=H=Q(0)
    for t in v:
        x=[sum(p for v,p in l.items() if v>=t) for l in laws]
        H+=(t-prev)*expected_count(x,k)
        prev=t
    return H


def survival(early,late,k,theta,omit=None):
    """Exact integral of P(fewer than k previous proposals) on each side.

    Conditional on the switch, the probabilities at time t are affine on
    each side. Store the polynomial in the Bernstein basis of that segment.
    """
    s=[theta*x for x in early]
    z=[p+(1-theta)*b for p,b in zip(s,late)]
    def area(left,right):
        a=[[Q(int(j==0))] for j in range(k)]
        d=0
        for i,(p,q) in enumerate(zip(left,right)):
            if i==omit:continue
            nxt=[[Q(0)]*(d+2) for _ in range(k)]
            for j in range(k):
                for l in range(d+1):
                    c=a[j][l]
                    prev=a[j-1][l] if j else Q(0)
                    nxt[j][l]+=(c+p*(prev-c))*Q(d+1-l,d+1)
                    nxt[j][l+1]+=(c+q*(prev-c))*Q(l+1,d+1)
            a=nxt
            d+=1
        return sum(map(sum,a))/(d+1)
    return theta*area([Q(0)]*len(s),s),(1-theta)*area(s,z)


def calibrate(laws,k,u,steps=45):
    if not 0<u<1:raise ValueError("Need a target in (0,1)")
    u=Q(u)
    a=k*u
    theta=u/(1+u)
    v,z,early,_=qualify(laws,a)
    def used(b):
        late=qualify(laws,b)[2]
        return expected_count([theta*x+(1-theta)*y
                               for x,y in zip(early,late)],k)
    lo,hi=a,Q(len(laws))
    if used(lo)>a or used(hi)<a:
        raise ValueError("The requested target does not bracket a root")
    for _ in range(steps):
        b=(lo+hi)/2
        if used(b)<=a:lo=b
        else:hi=b
    return a,theta,lo,hi,used(lo),used(hi)


def evaluate(laws,k,a,theta,b):
    v,tie,early,y=qualify(laws,a)
    w,late_tie,late,z=qualify(laws,b)
    cache={}
    value=Q(0)
    for i,(p,q) in enumerate(zip(early,late)):
        if (p,q) not in cache:
            cache[p,q]=survival(early,late,k,theta,i)
        s,t=cache[p,q]
        value+=s*y[i]+t*z[i]
    D=sum(survival(early,late,k,theta))
    return value,D,((v,tie),(w,late_tie))


def example(name):
    if name=="forty":
        return [{256:"1/4000",1:"499/4000",0:"7/8"}]*40
    if name=="unequal":
        return [{80:"1/50",0:"49/50"},{5:"1/2",0:"1/2"},
                {3:"3/5",0:"2/5"},{3:"1/3",1:"2/3"},
                {1:"3/4",0:"1/4"}]
    raise ValueError(name)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("example",choices=["unequal","forty"],nargs="?",default="unequal")
    args=parser.parse_args()
    k=2
    vals=prepare(example(args.example),k)
    a,theta,lo,hi,x,y=calibrate(vals,k,Q(3,4))
    H=benchmark(vals,k)
    V,D,cuts=evaluate(vals,k,a,theta,lo)
    print("Real offers",len(example(args.example)),"Early probability",theta)
    print("Late total mass",float(lo),"bracket width",float(hi-lo))
    print("Expected utilization count bracket",float(x),float(y))
    for side,(v,t) in zip(("Early","Late"),cuts):
        print(side,"cutoff",v,"tie probability",float(t))
    print("Availability lower bound",float(D))
    print("Hindsight",float(H),"Online",float(V),"Ratio",float(V/H))
    if x>a or y<a:raise ArithmeticError('root outside bracket')
    if k==2 and V/H<Q(3,4)-Q(1,10**10):
        raise ArithmeticError('unexpected lower endpoint')

if __name__=="__main__":
    main()
