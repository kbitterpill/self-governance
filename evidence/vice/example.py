"""Every number used in the note. D, d: how much next week counts for the planner and the doer."""
import math
D,d=0.8,0.6; beta=1/(1-d); q=(1-D)/(D*(1-d))
def cost(limits,treats,chi,play=True):
    return sum(D**t*(treats[t]+(chi*limits[t] if play else 0)) for t in range(len(limits)))
chi=1.25; B=chi/(1-D)
print("a game is worth",beta,"to the doer and costs the planner",B,"| theta",q/chi,"| 1/d",1/d,"| D/d",D/d)
print("nobody helps:",8*B)
L=[8,4,2,1,0]; T=[0,10,5,2.5,2.5]; print("help with the last game 8,4,2,1,0:",cost(L,T,chi))
print("  what the planner still hopes for on the first treat day: %.2f (due: 10), second %.2f (due 5), third %.2f (due 2.5)"%tuple((B-beta)*x for x in (D*2+D**2+D**3,D+D**2,D)))
print("help with the first game only:",cost([8],[0],chi)+D*beta+D*7*B)
L=[8*.5**t for t in range(200)]; T=[0]+[beta*(L[t]-L[t+1]) for t in range(199)]; print("fine cuts 8,4,2,1,1/2,...: %.4f, formula %.4f"%(cost(L,T,chi),8*(beta+chi)))
print("contract:",8*beta)
print("a new one at least every %.2f weeks"%(D*(B-beta)/(beta*(1-D))))
lo=max(0,d*(1-D*chi)/(D-d)); hi=d*(beta+D*(B-beta)); way=lambda c:8*(chi+D*beta+D*(D-d)*max(0,d*beta-c)/(d*(1-D)))
print("way back: limits %.2f and %.2f; worth the effort by itself up to %.2f; cost at effort 0, 1.5, 3.3: %.2f %.2f %.2f"%(lo,hi,d*beta,way(0),way(1.5),way(3.3)))
print("   failing to pay costs the planner %.1f, paying costs %.1f"%(D*8*B,8*beta))
r=beta/(D*B); S=D*(B-beta)/(1-D*r); print("unknown end: chance needed %.2f; treat if another game comes up: %.2f"%(r,S))
chi=3.0; B=chi/(1-D); rho=(1-D)/(chi*d*(1-d)); th=((1+d*rho)-math.sqrt((1+d*rho)**2-4*D*rho))/(2*D); y=beta/d/th
print("harm 3: theta %.4f, planner's cost %.2f, no agreement %.0f"%(th,8*(beta+B-y),8*B))
L=[8*th**t for t in range(200)]; T=[0]+[(1-d*th)*L[t]/(d*(1-d)) for t in range(199)]
print("   limits",[round(x,2) for x in L[:5]],"treats",[round(x,2) for x in T[:5]],"cost %.4f"%cost(L,T,chi,False))
# whole games, harm 3: smallest total loss by going up from zero
kap={0:0.0}; best={}
def wmax(m): return B*m-kap[m]
for m in range(1,9):
    k=0.0
    for _ in range(5000):
        kap[m]=k; opt=[]
        for a,om in ((0,beta/d),(1,beta)):
            for m2 in range(1,m+1):
                if wmax(m2)>=om*m-1e-12: opt.append(((chi-1)*a*m+D*kap[m2]+(D-d)*om*m,a,m2))
        new=min(opt); best[m]=new[1:]
        if abs(new[0]-k)<1e-14: break
        k=new[0]
m=8; path=[8]
while best[m][1]!=m: m=best[m][1]; path.append(m)
print("whole games, harm 3: cost %.4f, path %s, plays on the way: %s"%(8*beta+kap[8],path,[best[x][0] for x in path]))
