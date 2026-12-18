"""One-off favors of any kind (chapters, errands, a game deleted). Each favor has a price p (the treat the doer
needs next morning) and a worth h to the planner (counted from next morning). Brute force over all equilibria of
random finite lists and of lists that may go on, against the rule
      p_t <= E[ D (h_{t+1}-p_{t+1}) + D^2 (h_{t+2}-p_{t+2}) + ... ].
States: favor number i is available (i=0..n-1), done in order; after the last one the list starts again with chance r
the next morning (r=0: a known end)."""
import random
from brute import hull, clip
def solve(p,h,D,d,r,iters=5000,tol=1e-11,help_last=False):
    n=len(p); S=list(range(n+1)); big=20*(max(h)+max(p))/(1-D)
    # payoffs measured from 'no favor is ever done': doer gain W>=0, planner gain G>=0
    V={s:hull([(0,0),(0,big),(big,0),(big,big)]) for s in S}
    sup=lambda R,c:max(c[0]*q[0]+c[1]*q[1] for q in R)
    for it in range(iters):
        T=dict(V); T[n]=hull([((1-r)*a[0]+r*b[0],(1-r)*a[1]+r*b[1]) for a in V[n] for b in V[0]])
        N={};mv=0
        for s in S:
            wm=min(q[0] for q in T[s]); dev=d*wm
            if s<n:
                pay=p[s] if (help_last and s==n-1) else 0.0
                wn=min(q[0] for q in T[s+1])+pay; dev=max(dev,-d*p[s]+d*wn)
            eve=[(d*q[0],D*q[1]) for q in clip(T[s],lambda q:d*q[0]-dev)]
            if s<n:
                Q=[(q[0]+pay,q[1]-pay) for q in T[s+1]]
                eve+=[(-d*p[s]+d*q[0],D*h[s]+D*q[1]) for q in clip(Q,lambda q:-d*p[s]+d*q[0]-dev)]
            eve=hull(eve); lo=min(q[1] for q in eve)
            # a treat x moves (W,G) to (W+x,G-x); the planner must keep at least lo
            N[s]=clip(hull(eve+[(q[0]+q[1]-lo,lo) for q in eve]),lambda q:q[1]-lo)
            for c in ((1,0),(-1,0),(0,1),(0,-1),(1,1)): mv=max(mv,abs(sup(N[s],c)-sup(V[s],c)))
        V=N
        if mv<tol: break
    return V
if __name__=="__main__":
    random.seed(5); known=0; yes=no=bad=0
    for _ in range(150):
        n=random.randint(1,6); d=random.uniform(.3,.9); D=random.uniform(d,.97)
        p=[random.uniform(.2,2) for _ in range(n)]; h=[x*random.uniform(1.1,12) for x in p]
        V=solve(p,h,D,d,0.0); known=max(known,max(max(q[0]+q[1] for q in V[s]) for s in range(n)))
        # with a guarantee for the last favor: can all be done, one a week, without delay?
        rule=all(p[t]<=sum(D**(j-t)*(h[j]-p[j]) for j in range(t+1,n)) for t in range(n-1))
        V=solve(p,h,D,d,0.0,help_last=True); all_done=sum(D**(j+1)*(h[j]-p[j]) for j in range(n))
        reached=max(q[1] for q in V[0])>all_done-1e-7
        yes+=rule; no+=not rule; bad+=reached!=rule
    print(f"150 random lists with a known end: largest joint gain in any equilibrium {known:.1e}")
    print(f"same lists, guarantee for the last favor only: rule (1) allows all favors without delay in {yes} cases and not in {no}; brute force disagrees in {bad}")
