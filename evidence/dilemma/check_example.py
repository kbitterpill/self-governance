"""Check the four instructions, both unilateral comparisons and the exact price.
No imports from the proof or the diagram generator are required.
"""
from fractions import Fraction as q
d=q(12,25)
V={'B':(q(13,8),0),'P':(q(26,25),q(39,50))}
V.update({s.lower():v[::-1] for s,v in V.copy().items()})
R={
 'B':(0,1,{'CC':{'b':1},'CD':{'B':1},'DC':{'P':q(25,36),'B':q(11,36)},'DD':{'B':1}}),
 'P':(q(3,4),1,{'CC':{'P':q(25,27),'B':q(2,27)},'CD':{'B':1},'DC':{'b':1},'DD':{'B':1}})
}
for s,(p,z,transition) in R.copy().items():
    R[s.lower()]=(z,p,{k[::-1]:{i.swapcase():m for i,m in v.items()} for k,v in transition.items()})
G={'CC':(1,1),'CD':(-q(1,2),2),'DC':(2,-q(1,2)),'DD':(0,0)}
for s,(p,z,transition) in R.items():
    for branch in G:
        assert sum(transition[branch].values())==1 and min(transition[branch].values())>=0
    for i,own,opp in [(0,p,z),(1,z,p)]:
        vals=[]
        for action in 'CD':
            value=0
            for other,mass in [('C',opp),('D',1-opp)]:
                branch=(action+other) if i==0 else (other+action)
                value+=mass*((1-d)*G[branch][i]+d*sum(prob*V[child][i] for child,prob in transition[branch].items()))
            vals.append(value)
        assert max(vals)==V[s][i]==own*vals[0]+(1-own)*vals[1]
assert 1+sum(V['P'])==q(141,50)
print("Four-instruction example at 12/25: equal original payoff",1+sum(V['P']))

