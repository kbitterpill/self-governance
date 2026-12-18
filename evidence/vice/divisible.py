"""The habit can be cut as finely as one likes. Brute force against the closed formulas.

Payoff sets scale with the size of the habit, V(m)=m V(1), so one polygon is enough.
The evening side may keep any of 600 fractions of the habit (a grid from 1 down to 0.002)."""
import random, math
from brute import hull, clip

def brute(chi,D,d,grid,iters=3000,tol=1e-11):
    big=10*chi/(1-D); P=hull([(0,0),(0,big),(big,0),(big,big)])
    for it in range(iters):
        wmin=min(p[0] for p in P)
        dev=max(a+d*t*wmin for a in (0,1) for t in (0.0,1.0))
        eve=[]
        for a in (0,1):
            for t in grid:
                Q=clip(P,lambda p:a+d*t*p[0]-dev)
                eve+=[(a+d*t*p[0],a*chi+D*t*p[1]) for p in Q]
        eve=hull(eve); cmax=max(p[1] for p in eve)
        N=clip(hull(eve+[(p[0]+cmax-p[1],cmax) for p in eve]),lambda p:cmax-p[1])
        s=lambda R,c:max(c[0]*p[0]+c[1]*p[1] for p in R)
        mv=max(abs(s(N,c)-s(P,c)) for c in ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)))
        P=N
        if mv<tol: break
    return P,it

def formula(chi,D,d):
    """(kind, what is left after one evening, smallest planner cost, largest evening payoff), per unit of habit"""
    beta=1/(1-d); B=chi/(1-D); q=(1-D)/(D*(1-d))
    if chi>=1/d:
        rho=(1-D)/(chi*d*(1-d)); th=((1+d*rho)-math.sqrt((1+d*rho)**2-4*D*rho))/(2*D)
        kap=B-beta/d/th
        return "stop at once",th,beta+kap,B-kap
    if chi>q: return "cut down",q/chi,beta+chi,D*B
    return "nothing",1.0,B,beta

if __name__=="__main__":
    random.seed(7); worst=0; kinds={}
    grid=[0.002**(k/599) for k in range(600)]
    for n in range(60):
        d=random.uniform(.2,.9); D=random.uniform(d,.97); chi=random.choice([random.uniform(1,1/d),random.uniform(1/d,4/d)])
        kind,th,cmin,umax=formula(chi,D,d)
        g=sorted(set(grid+[th,th*d,min(1,th/d)]),reverse=True)
        P,it=brute(chi,D,d,g)
        e=max(abs(min(p[1] for p in P)-cmin)/cmin,abs(max(p[0] for p in P)-umax)/umax)
        kinds.setdefault(kind,[0,0.0]); kinds[kind][0]+=1; kinds[kind][1]=max(kinds[kind][1],e)
        if e>1e-6: print("mismatch",round(d,4),round(D,4),round(chi,4),kind,th,cmin,min(p[1] for p in P),umax,max(p[0] for p in P),it)
    for k,v in kinds.items(): print(f"{k}: {v[0]} random cases, largest relative error {v[1]:.1e}")
