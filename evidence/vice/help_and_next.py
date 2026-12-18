"""Three more claims, each against brute force that does not use the theory.
1. A guarantee for one step only: it matters which step.
2. New temptations that turn up by chance.
3. Two severe vices: which one is kept."""
import random, math
from brute import hull, clip, solve

def run(S,g,h,succ,D,d,help_step=None,price=0.0,arrive=None,p=0.0,iters=6000,tol=1e-11):
    """help_step=(s,t): outsider enforces 'price' next morning if the limit goes from s to t.
    arrive[s]: state after one more vice has turned up (chance p each morning)."""
    big=20*max(h.values())/(1-D); V={s:hull([(0,0),(0,big),(big,0),(big,big)]) for s in S}
    supp=lambda R,c:max(c[0]*q[0]+c[1]*q[1] for q in R)
    for it in range(iters):
        if arrive is None: T=V
        else: T={s:hull([((1-p)*a[0]+p*b[0],(1-p)*a[1]+p*b[1]) for a in V[s] for b in V[arrive[s]]]) for s in S}
        wmin={s:min(q[0] for q in T[s]) for s in S}; N={}; mv=0
        for s in S:
            def paid(t): return price if help_step==(s,t) else 0.0
            dev=max(a*g[s]+d*(wmin[t]+paid(t)) for a in (0,1) for t in succ[s])
            eve=[]
            for a in (0,1):
                for t in succ[s]:
                    Q=[(q[0]+paid(t),q[1]+paid(t)) for q in T[t]]
                    Q=clip(Q,lambda q:a*g[s]+d*q[0]-dev)
                    eve+=[(a*g[s]+d*q[0],a*h[s]+D*q[1]) for q in Q]
            eve=hull(eve); cmax=max(q[1] for q in eve)
            N[s]=clip(hull(eve+[(q[0]+cmax-q[1],cmax) for q in eve]),lambda q:cmax-q[1])
            for c in ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)): mv=max(mv,abs(supp(N[s],c)-supp(V[s],c)))
        V=N
        if mv<tol: break
    return V
cmin=lambda V,s:min(q[1] for q in V[s])

def units(n): return list(range(n+1)),{s:list(range(s+1)) for s in range(n+1)}

if __name__=="__main__":
    D,d,chi=0.8,0.6,1.25; beta=1/(1-d); B=chi/(1-D); n=8
    print("1. Eight units. A guarantee for one step only (from k to k-1). Cheapest cost for the planner, starting at 8:")
    S,succ=units(n)
    for k in range(1,9):
        V=run(S,{s:float(s) for s in S},{s:chi*s for s in S},succ,D,d,(k,k-1),beta)
        left=k-1
        # cheapest conceivable cost if 'left' units stay for good and the rest is sold
        stay=[s for s in S if abs(cmin(V,s)-B*s)<1e-7]
        print(f"   help for step {k}->{k-1}: {cmin(V,8):.3f}   (no help {B*8:.0f})   sizes that can never shrink: {stay}")
    random.seed(3); bad=0; tried=0
    for _ in range(40):
        d=random.uniform(.2,.85); D=random.uniform(d,.97); chi=random.uniform(1,1/d); beta=1/(1-d); B=chi/(1-D); th=beta/(D*B)
        n=random.randint(2,7); S,succ=units(n)
        V=run(S,{s:float(s) for s in S},{s:chi*s for s in S},succ,D,d,(1,0),beta); tried+=1
        works=cmin(V,2)<B*2-1e-6
        if th<=1/(1+D) and not all(cmin(V,s)<B*s-1e-6 for s in range(1,n+1)): bad+=1
        if works!=(th<=1/(1+D)): bad+=1
    print(f"   random economies: {tried}, contradictions to 'all units can go if theta<=1/(1+D)': {bad}")

    print("2. New vices turn up with chance p a week (at most 5 at a time). Example economy.")
    D,d,chi=0.8,0.6,1.25; beta=1/(1-d); B=chi/(1-D); pstar=beta*(1-D)/(D*(B-beta)); print(f"   formula: enough if p >= {pstar:.4f}")
    S,succ=units(5); arr={s:min(5,s+1) for s in S}
    for p in (0.10,0.15,0.16,0.1667,0.17,0.25):
        V=run(S,{s:float(s) for s in S},{s:chi*s for s in S},succ,D,d,arrive=arr,p=p)
        W=run(S,{s:float(s) for s in S},{s:chi*s for s in S},{s:[s] for s in S},D,d,arrive=arr,p=p)
        sold=chi+D*beta                                   # cost of one vice that is given up in its first week
        ideal=(chi+D*beta)+D*p*sold/(1-D)
        print(f"   p={p:.4f}: cost from one vice {cmin(V,1):.4f}   never giving anything up {cmin(W,1):.4f}   every new one goes at once {ideal:.4f}")

    print("3. Two severe vices. Which one is kept?")
    random.seed(11); ok=0; tot=0
    for _ in range(200):
        d=random.uniform(.3,.85); D=random.uniform(d,.97); b=1/(d*(1-d))
        g={1:random.uniform(.3,1),2:random.uniform(.3,1)}; h={i:g[i]/d*random.uniform(1.0,6) for i in (1,2)}; G=g[1]+g[2]
        sec=lambda i:h[i]>=((1-D)*G+(D-d)*g[i])*b
        if not(sec(1) and sec(2)): continue
        cost={}
        for keep in (1,2):
            S=["0",str(keep),"12"]; gg={"0":0.0,str(keep):g[keep],"12":G}; hh={"0":0.0,str(keep):h[keep],"12":h[1]+h[2]}
            V=run(S,gg,hh,{"0":["0"],str(keep):["0",str(keep)],"12":["0",str(keep),"12"]},D,d); cost[keep]=cmin(V,"12")
        tot+=1; less=1 if g[1]<g[2] else 2
        ok+= cost[less]<=cost[3-less]+1e-8
    print(f"   {tot} random pairs in which either one could secure the other: keeping the less tempting one is cheaper in {ok}")
