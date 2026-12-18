"""New vices turning up by chance: does the threshold approach the formula as more of them may pile up?"""
from help_and_next import run, units, cmin
D,d,chi=0.8,0.6,1.25; beta=1/(1-d); B=chi/(1-D); pstar=beta*(1-D)/(D*(B-beta))
print(f"formula: {pstar:.4f}")
for cap in (3,5,8,11):
    S,succ=units(cap); arr={s:min(cap,s+1) for s in S}; lo,hi=0.10,0.40
    def works(p):
        g={s:float(s) for s in S}; h={s:chi*s for s in S}
        V=run(S,g,h,succ,D,d,arrive=arr,p=p,tol=1e-9); W=run(S,g,h,{s:[s] for s in S},D,d,arrive=arr,p=p,tol=1e-9)
        return cmin(V,1)<cmin(W,1)-1e-4
    for _ in range(9):
        m=(lo+hi)/2
        if works(m): hi=m
        else: lo=m
    print(f"at most {cap:2d} at a time: giving up becomes possible between p={lo:.4f} and {hi:.4f}")
