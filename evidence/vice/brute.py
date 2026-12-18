"""Brute force: all subgame-perfect equilibrium payoffs (W, C) of the giving-up game with whole units.

W = what the evening side gets, C = what the planning side pays, both from a morning on, discounted.
Sets are convex polygons (public lotteries allowed). Nothing from the theory is used:
start from a huge set and apply one day of play again and again.
State: how many units of the habit are left (or, in two_vices.py, which ones).
"""
import sys

def hull(P):
    P=sorted(set((round(x,13),round(y,13)) for x,y in P))
    if len(P)<=2: return P
    def half(Q):
        h=[]
        for p in Q:
            while len(h)>=2 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0])<=1e-15: h.pop()
            h.append(p)
        return h
    lo=half(P); up=half(P[::-1])
    return lo[:-1]+up[:-1]

def clip(P,f):
    """part of the polygon where f>=0, f affine"""
    if not P: return []
    if len(P)==1: return P if f(P[0])>=-1e-12 else []
    out=[]
    n=len(P)
    for i in range(n):
        p,q=P[i],P[(i+1)%n]; a,b=f(p),f(q)
        if a>=-1e-12: out.append(p)
        if (a>1e-12 and b<-1e-12) or (a<-1e-12 and b>1e-12):
            t=a/(a-b); out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    return hull(out)

def solve(states,gain,harm,succ,D,d,iters=4000,tol=1e-12,reward0=None):
    """states: list; gain/harm: dict; succ[s]: states reachable by giving something up (including s).
    reward0: if given, a reward for reaching the empty state that an outsider enforces (paid next morning)."""
    big=10*max(1.0,max(harm.values()))/(1-D)
    V={s:hull([(0,0),(0,big),(big,0),(big,big)]) for s in states}
    for it in range(iters):
        wmin={s:min(p[0] for p in V[s]) if V[s] else None for s in states}
        new={}; move=0
        for s in states:
            # best the evening side can do by itself, followed by its worst continuation
            dev=max(a*gain[s]+d*wmin[t] for a in (0,1) for t in succ[s] if wmin[t] is not None)
            eve=[]
            for a in (0,1):
                if a==1 and gain[s]==0: continue
                for t in succ[s]:
                    Q=V[t]
                    if reward0 is not None and t==states[0] and s!=states[0]:
                        Q=[(p[0]+reward0,p[1]+reward0) for p in Q]
                    Q=clip(Q,lambda p:a*gain[s]+d*p[0]-dev)
                    eve+= [(a*gain[s]+d*p[0],a*harm[s]+D*p[1]) for p in Q]
            eve=hull(eve)
            cmax=max(p[1] for p in eve)          # worst that can happen to the planner after it pays nothing
            # morning treat x>=0 moves the pair along (1,1); the planner must not prefer to pay nothing
            P=hull(eve+[(p[0]+cmax-p[1],cmax) for p in eve])
            P=clip(P,lambda p:cmax-p[1])
            new[s]=P
            def supp(P,c): return max(c[0]*p[0]+c[1]*p[1] for p in P)
            for c in ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)):
                move=max(move,abs(supp(P,c)-supp(V[s],c)))
        V=new
        if move<tol: break
    return V,it

if __name__=="__main__":
    def units(n,chi,D,d,help_last=False):
        S=list(range(n+1)); g={s:float(s) for s in S}; h={s:chi*s for s in S}
        succ={s:list(range(s+1)) for s in S}
        return solve(S,g,h,succ,D,d,reward0=(1/(1-d) if help_last else None))
    D,d=0.8,0.6
    for chi,help_last in ((1.25,False),(1.25,True),(1.6,False),(1.7,False),(3.0,False)):
        V,it=units(8,chi,D,d,help_last)
        print(f"harm {chi}, guarantee for the last unit: {help_last}  ({it} rounds)")
        for s in range(1,9):
            P=V[s]; B=chi*s/(1-D); bet=s/(1-d)
            print(f"  {s} units: evening side {min(p[0] for p in P):.4f}..{max(p[0] for p in P):.4f}"
                  f"  planner pays {min(p[1] for p in P):.4f}..{max(p[1] for p in P):.4f}   (no agreement: {bet:.4f}, {B:.4f})")
