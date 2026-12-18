"""Exact comparisons in The Last Vice. All intervals and prices use rational arithmetic."""
from fractions import Fraction as F

def start():
    d,D=F(3,5),F(4,5)
    beta,B=1/(1-d),F(5,4)/(1-D)
    assert (beta,B)==(F(5,2),F(25,4))
    assert beta/(D*B)==F(1,2)
    # A guarantee for the final unit supplies that unit only. Enumerate all
    # consecutive deletion schedules that end by deleting exactly one game.
    def compositions(k):
        if k==0:
            yield ()
        for n in range(1,k+1):
            for after in compositions(k-n):yield (n,)+after
    def residuals(xs):
        return [sum(D**j*(B-beta)*n for j,n in enumerate(xs[t+1:],1))-beta*x for t,x in enumerate(xs[:-1])]
    possible=[xs+(1,) for xs in compositions(7) if min(residuals(xs+(1,)))>=0]
    def discounted_cost(xs):
        return 8*B-sum((B-beta)*n*D**i for i,n in enumerate(xs,1))
    assert min((discounted_cost(xs),xs) for xs in possible)==(F(29744,1000),(4,2,1,1))
    assert residuals((4,2,1,1))==[F(32,100),F(2,5),F(1,2)]
    assert 8*B==50 and discounted_cost((1,))==47
    upper=d*(beta+D*(B-beta))
    assert upper==F(33,10)
    for c,cost in [(F(0),42),(F(3,2),26),(upper,26)]:
        v=max(0,d*beta-c)
        initial=beta-v
        flow=v*(1-d)/d
        assert initial+d*flow/(1-d)==beta
        continuation=initial+D*flow/(1-D)
        assert continuation<=D*B
        assert 8*(F(5,4)+D*continuation)==cost
    # Reopening above the ceiling is strictly dominated even at the maximal reward.
    assert -(upper+F(1,100))+d*(beta+D*(B-beta))<0
    print("Eight games: no help 50, first reward 47, last reward 29.744, reversible 26.")
    print("Reopening ceiling 3.3 per game. Surplus and incentive inequalities agree.")

if __name__=='__main__':
    if not __debug__: raise SystemExit("Keep assertions enabled")
    start()
