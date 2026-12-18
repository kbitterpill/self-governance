"""A habit that can be started again.

One habit (pleasure 1, harm chi per evening) that can only be dropped as a whole. After it is gone, the doer can
start again: that costs it c points of effort one evening, and the habit is back from the next week on.
Brute force over all equilibria (W = doer's value, C = planner's cost, from a morning on) against the formulas
   c_low = d(1-D chi)/(D-d) (or 0),   c_high = d(beta + D(B-beta)),
   planner's cost = chi + D beta + D(D-d) max(0, d beta - c) / (d(1-D))   for c_low <= c <= c_high,
                    B otherwise.                                     [chi <= D/d, theta = beta/(D B) < 1]
For D/d < chi < 1/d the upper limit lies between c_high and d B (no closed form is claimed).
Second part: a list of favors whose end is not known. After each favor another one follows with chance r, otherwise
never again. Formula: the favors can be done iff r >= p/(D h)."""
import random
from brute import hull, clip
def reopen(chi,D,d,c,iters=6000,tol=1e-11):
    B=chi/(1-D); big=40*B; V={s:hull([(0,0),(0,big),(big,0),(big,big)]) for s in "HN"}
    sup=lambda P,k:max(k[0]*p[0]+k[1]*p[1] for p in P)
    for it in range(iters):
        w={s:min(p[0] for p in V[s]) for s in V}; N={}; mv=0
        opts={"H":[(a,a*chi,t) for a in (0.0,1.0) for t in "HN"],"N":[(0.0,0.0,"N"),(-c,0.0,"H")]}
        for s in "HN":
            dev=max(g+d*w[t] for g,h,t in opts[s]); eve=[]
            for g,h,t in opts[s]:
                eve+=[(g+d*p[0],h+D*p[1]) for p in clip(V[t],lambda p:g+d*p[0]-dev)]
            eve=hull(eve); top=max(p[1] for p in eve)
            N[s]=clip(hull(eve+[(p[0]+top-p[1],top) for p in eve]),lambda p:top-p[1])
            for k in ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)): mv=max(mv,abs(sup(N[s],k)-sup(V[s],k)))
        V=N
        if mv<tol: break
    return V
def formula(chi,D,d,c):
    beta=1/(1-d); B=chi/(1-D); lo=max(0.0,d*(1-D*chi)/(D-d)); hi=d*(beta+D*(B-beta))
    return lo,hi,(chi+D*beta+D*(D-d)*max(0.0,d*beta-c)/(d*(1-D)) if lo<=c<=hi else B)
def unknown_end(p,h,D,d,r,iters=6000,tol=1e-11):
    """gains (doer, planner) against no agreement; state 'one favor is available'; afterwards: again w.p. r, else over"""
    big=40*h/(1-D); V=hull([(0,0),(0,big),(big,0),(big,big)]); sup=lambda P,k:max(k[0]*q[0]+k[1]*q[1] for q in P)
    for it in range(iters):
        nxt=[(r*q[0],r*q[1]) for q in V]; w=min(q[0] for q in V); wn=min(q[0] for q in nxt); dev=max(d*w,-d*p+d*wn)
        eve=[(d*q[0],D*q[1]) for q in clip(V,lambda q:d*q[0]-dev)]
        eve+=[(-d*p+d*q[0],D*h+D*q[1]) for q in clip(nxt,lambda q:-d*p+d*q[0]-dev)]
        eve=hull(eve); lo=min(q[1] for q in eve)
        N=clip(hull(eve+[(q[0]+q[1]-lo,lo) for q in eve]),lambda q:q[1]-lo)
        mv=max(abs(sup(N,k)-sup(V,k)) for k in ((1,0),(-1,0),(0,1),(0,-1),(1,1))); V=N
        if mv<tol: break
    return max(q[0]+q[1] for q in V)
if __name__=="__main__":
    D,d,chi=.8,.6,1.25; print("example: limits %.4f and %.4f"%formula(chi,D,d,0)[:2])
    for c in (0,.5,1,1.5,2,3,3.29,3.31,4):
        V=reopen(chi,D,d,c); print(f"  effort {c:5.2f}: eight games cost the planner {8*min(p[1] for p in V['H']):8.4f}   formula {8*formula(chi,D,d,c)[2]:8.4f}")
    random.seed(3); bad=0; n=0; spread=[]
    while n<40:                      # harm between D/d and 1/d: the upper limit lies between c_high and d B
        d=random.uniform(.3,.85); D=random.uniform(d+.03,.95); chi=random.uniform(D/d,1/d); beta=1/(1-d); B=chi/(1-D)
        if beta>=.98*D*B or chi<1.02: continue
        n+=1; low,top=formula(chi,D,d,0)[1],d*B; lo,hi=.5*low,1.2*top
        for _ in range(18):
            m=(lo+hi)/2
            if min(p[1] for p in reopen(chi,D,d,m)["H"])<B-1e-6: lo=m
            else: hi=m
        bad+= not (low*(1-1e-4)<=lo<=top*(1+1e-4)); spread.append((lo-low)/(top-low))
    print(f"40 random habits with harm between D/d and 1/d: upper limit outside [c_high, d*B] in {bad} cases; it lies {min(spread):.2f} to {max(spread):.2f} of the way up")
    D,d,chi=.8,.6,1.25
    random.seed(11); worst=0; n=0
    while n<60:
        d=random.uniform(.3,.85); D=random.uniform(d+.03,.95); top=min(D/d,1/d)
        chi=random.uniform(1.02,top) if top>1.02 else 0
        if not chi or 1/(1-d)>=.98*D*chi/(1-D): continue
        n+=1; lo,hi,_=formula(chi,D,d,0); db=d/(1-d)
        for c in (lo*.97,lo+.03*(db-lo),(lo+db)/2,db,(db+hi)/2,hi*.99,hi*1.01):
            V=reopen(chi,D,d,c); worst=max(worst,abs(min(p[1] for p in V["H"])/formula(chi,D,d,c)[2]-1))
    print(f"60 random habits, 7 efforts each: largest relative difference {worst:.1e}")
    print("unknown end, the games: first chance of another one that works (formula 0.5):",end=" ")
    lo,hi=.2,.9
    for _ in range(14):
        r=(lo+hi)/2
        if unknown_end(2.5,6.25,.8,.6,r)>1e-6: hi=r
        else: lo=r
    print(f"{hi:.4f}"); bad=0
    for _ in range(60):
        d=random.uniform(.3,.9); D=random.uniform(d,.95); p=random.uniform(.3,2); h=p/D*random.uniform(1.1,6); r=p/(D*h)
        a,b=unknown_end(p,h,D,d,min(1,r*1.02)),unknown_end(p,h,D,d,r*.98)
        bad+= (a<1e-6)+(b>1e-6)
    print("60 random cases just above and just below the formula: contradictions",bad)
