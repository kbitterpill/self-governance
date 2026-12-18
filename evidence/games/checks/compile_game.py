"""A rational two-player stage table, two guard payments and exact public
instruction generation. No shared randomization and no unobserved signals.
This module constructs finite examples and exact prefixes. It is not a
decision algorithm. All iteration limits apply only to the sample checks.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from itertools import product
from collections import deque
from pathlib import Path
from math import prod
from argparse import ArgumentParser
import json

if not __debug__: raise RuntimeError("Leave all arithmetic checks enabled")

O,I,H=F(0),F(1),F(1,2)
d,D,pi=F(1,16),F(1,20),H
penalty,extra=F(10000),F(200)
opening=F(13,20)
q0,q1=F('0.400'),F('0.401')
l0,l1=F('0.120'),F('0.130')
weight=F(1,1024)
primes=(2,3,5,7)
# A conditional decrement enters halt on zero. Otherwise it enters a
# self-loop. The input is encoded by two prices in the same fixed table.
SAMPLE=(('test',2,'halt',1),('jump',1))

def f(x):return 2-x-max(O,x-F(1,4))**2
def m(x):return 1+2*max(O,x-F(1,4))
def pair(x):return x,f(x)
def affine(u,v,r):return u+r*(v-u)
def midpoint(u,v):return (u+v)/2
def frac(i,j):return F(i,j)
def price(n):return F(2,14**n)
def good(x,S):
    if x.numerator!=1:return False
    den=x.denominator
    for p in S:
        while den%p==0:den//=p
    return den==1
def checkname(p):return "check"+str(p)
def prime_set(p):return tuple(q for q in primes if q!=p)

@dataclass(frozen=True)
class Branch:
    loc: object
    a: F
    slope: F
    mass: F

@dataclass
class Block:
    name: str
    loc: object
    lo: F
    hi: F
    requests: tuple    # loc, image of reference first pay, slope
    guard: int=0       # 1 if increment, -1 if exit, 0 otherwise

    reference: F | None=None
    def __post_init__(self):
        self.c=c=midpoint(self.lo,self.hi) if self.reference is None else self.reference
        assert self.lo<=c<=self.hi and max(c-self.lo,self.hi-c)<=F(1,400)
        assert O<self.lo<=self.hi<1 and self.hi-self.lo<=F(1,200)
        assert len(self.requests)<=2
        branches=[Branch(self.loc,c,I,O)]
        if self.loc=='L':
            branches += [Branch('L',midpoint(l0,l1),F(2),H),Branch('zero',O,O,H)]
        else:
            branches += [Branch(t,a,s,weight) for t,a,s in self.requests]
            q=(1-sum(r.mass*r.slope**2 for r in branches))/4
            zq=q0+2*(c-self.lo) if self.loc=='Q' else midpoint(q0,q1)
            branches.append(Branch('Q',zq,F(2),q))
            rem=1-sum(r.mass for r in branches)
            slope=(m(c)-sum(r.mass*m(r.a)*r.slope for r in branches))/rem
            assert rem>F('.74') and abs(slope)<4
            branches.append(Branch('L',midpoint(l0,l1),slope,rem))
        self.branches=tuple(branches)
        assert sum(r.mass for r in branches)==1
        assert max(abs(r.slope) for r in branches)<=7
        assert min(r.mass for r in branches[1:])>=weight
        self.b0=(1-d)*f(c)-pi*D
        self.nrows=len(branches)
        self.testsA=3+int(bool(self.guard))
        self.testsB=len(branches)-1+int(self.loc=='open')
    def q(self,x):return H+20*(x-self.c)
    def children(self,x):
        return tuple(r.a+r.slope*(x-self.c) for r in self.branches)
    def p(self,y):
        rho=pi+(1-d)*(y-f(self.c))/D
        return (1-rho,)+tuple(rho*r.mass for r in self.branches[1:])
    def cell(self,i,j):
        """Regular cell. Outputs are current contributions, not flow units."""
        r=self.branches[i]
        x=self.c-d*r.a+(1-d*r.slope)*(j-H)/20
        y=self.b0 if i==0 else self.b0+D+d*(f(self.c)-f(r.a))
        return x,y
    def atest(self,k,j,z):
        if k==0:return self.lo
        if k==1:return self.c+(j-H)/20
        if k==2:return self.hi+(j-self.q(self.hi))/4
        assert self.guard and k==3
        return self.c-F(1,40)+F(j)/20+self.guard*(1-z*j)/100
    def btest(self,k,i):
        if k==len(self.branches)-1:
            assert self.loc=='open'
            return f(opening)
        r=self.branches[k+1]
        return f(self.c)+D/(1-d)*(F(i==k+1)/r.mass-pi)
    def admissible(self,x,z):
        if not self.lo<=x<=self.hi:return False
        r=self.q(x)
        return all(self.atest(k,r,z)<=x for k in range(self.testsA))

@dataclass(frozen=True)
class Action:
    block: str
    role: str
    index: int
    special: bool=False
    @property
    def name(self):
        return str(self.block)+'/'+self.role+'/'+str(self.index)

class Game:
    """Compile a finite counter program into a game family."""
    def __init__(self,program=SAMPLE,complete=True,compact=True):
        self.program=program;self.complete=complete
        self.index={loc:i for i,loc in enumerate(['load',*range(len(program)),
                       'halt',*(checkname(r) for r in (0,2,3,5))])}
        self.step=F(1,10000*len(self.index))
        self.blocks={};self.locations={}
        special={'inc-load':I,'exit-load':I,'op0-zero':F(1,7),'check2-times7':F(1,7),'halt':F(1,49)} if compact and program==SAMPLE else {}
        def insert(name,loc,l,h,*req,guard=0):
            # req in local units: next location, slope, intercept
            assert O<=l<=h<=I
            outs=[]
            c=special.get(name,midpoint(l,h))
            for end,s,b in req:
                s,b=F(s),F(b)
                assert max(abs(s),O)<=7
                assert all(O<=s*v+b<=I for v in (l,h))
                outs.append((end,self.X(end,s*c+b),s))
            return self.add(Block(name,loc,self.X(loc,l),self.X(loc,h),tuple(outs),guard,self.X(loc,c)))
        self.add(Block('open','open',opening,opening,(('load',self.X('load',I),O),)))
        insert('inc-load','load',O,I,('load',F(1,14),O),guard=1)
        insert('exit-load','load',O,I,(0,F(1,7),O),guard=-1)
        for t,op in enumerate(program):
            n='op'+str(t)
            if op[0]=='jump':insert(n,t,O,I,(op[1],F(1,7),O))
            elif op[0]=='inc':
                p=op[1];assert p in (2,3,5)
                insert(n,t,O,I,(op[2],F(1,7*p),O))
            else:
                assert op[0]=='test' and op[1] in (2,3,5)
                p=op[1]
                insert(n+'-zero',t,O,I,(op[2],F(1,7),O),(checkname(p),I,O))
                insert(n+'-positive',t,O,F(1,p),(op[3],F(p,7),O),(checkname(0),p,O))
        if complete:insert('halt','halt',O,I)
        for omit in (0,2,3,5):
            loc=checkname(omit)
            insert(loc+'-end',loc,I,I)
            for p in prime_set(omit):insert(loc+'-times'+str(p),loc,O,F(1,p),(loc,p,O))
        for t,l,h in [('Q',q0,q1),('L',l0,l1)]:
            self.add(Block(t+'0',t,l,midpoint(l,h),(),reference=l if t=='Q' else None))
            self.add(Block(t+'1',t,midpoint(l,h),h,(),reference=midpoint(l,h) if t=='Q' else None))
        self.rows=[Action('safe','safe',0),Action('zero','regular',0)]
        self.cols=self.rows.copy()
        self.r0={};self.c0={}
        for name,B in self.blocks.items():
            self.r0[name]=len(self.rows);self.c0[name]=len(self.cols)
            self.rows.extend(Action(name,'regular',k) for k in range(B.nrows))
            self.cols.extend(Action(name,'regular',k) for k in range(2))
            self.rows.extend(Action(name,'test',k,name=='open' and k==0) for k in range(B.testsA))
            self.cols.extend(Action(name,'test',k,name=='open' and k==B.testsB-1)
                             for k in range(B.testsB))
    def X(self,loc,x):
        return F('.48')+(2*self.index[loc]+x)*self.step
    def decode(self,loc,x):
        return (x-self.X(loc,O))/self.step
    def z(self,n):
        return 1/self.blocks['inc-load'].q(self.X('load',price(n)))
    def add(self,B):
        assert B.name not in self.blocks
        self.blocks[B.name]=B
        self.locations.setdefault(B.loc,[]).append(B)
    @staticmethod
    def outside(a):
        if a.role=='safe':return O
        return -penalty+(extra if a.special else O)
    def contribution(self,i,j,z):
        a,b=self.rows[i],self.cols[j]
        if a.block==b.block:
            if a.block=='zero':return O,2*(1-d)
            if a.block!='safe':
                k,l=a.index,b.index
                G=self.blocks[a.block]
                if a.role==b.role=='regular':return G.cell(k,l)
                if b.role=='regular':return G.atest(k,l,z),self.outside(b)
                if a.role=='regular':return self.outside(a),G.btest(l,k)
        return self.outside(a),self.outside(b)
    def payoff(self,i,j,z):
        return tuple(v/(1-d) for v in self.contribution(i,j,z))
    def select(self,loc,x,z):
        choices=[B for B in self.locations.get(loc,()) if B.admissible(x,z)]
        if loc in ('Q','L','open','halt','load'):
            assert choices,(loc,x)
            return choices[-1] # upper half at tie
        s=self.decode(loc,x)
        if isinstance(loc,int):
            op=self.program[loc]
            if op[0]=='test':
                choice=0 if s.denominator%op[1] else 1
                want='op'+str(loc)+('-zero' if choice==0 else '-positive')
                return next(B for B in choices if B.name==want)
            return choices[0]
        assert loc.startswith('check') and s>0 and s.numerator==1
        if s==1:return choices[0]
        return next(B for B in choices if s.denominator%int(B.name.split('times')[-1])==0)
    def step_game(self,node,z):
        """Supported moves and successor indices, before enumerating them."""
        name,x=node
        if name in ('safe','zero'):
            k=int(name=='zero')
            return ({k:I},{k:I},{k:node})
        B=self.blocks[name]
        assert B.admissible(x,z)
        p=B.p(f(x));r=B.q(x)
        assert min(p)>0 and sum(p)==1 and 0<r<1
        rr,cc=self.r0[name],self.c0[name]
        childs={}
        for i,(data,w) in enumerate(zip(B.branches,B.children(x))):
            if i==0:successor=node
            elif data.loc=='zero':successor=('zero',O)
            else:successor=(self.select(data.loc,w,z).name,w)
            childs[rr+i]=successor
        return {rr+i:v for i,v in enumerate(p)},{cc:1-r,cc+1:r},childs
    def assemble(self,n,limit=20000):
        z=self.z(n)
        order=[('safe',O),('open',opening)];seen=set(order);rules={}
        i=0
        while i<len(order):
            if len(order)>limit:raise ValueError("Finite example exceeds selected size limit")
            node=order[i];i+=1
            rules[node]=r=self.step_game(node,z)
            for k in r[2].values():
                if k not in seen:seen.add(k);order.append(k)
        return order,rules


def test_table(game):
    # Check saturation identities, design bounds and individual cells.
    z0,z1=game.z(0),game.z(1)
    assert all(I<v<3 for v in (z0,z1))
    for block in game.blocks.values():
        L,H0=block.lo,block.hi
        first,second=game.r0[block.name],game.c0[block.name]
        for val in (L,block.c,H0,(L+H0)/2,(L*2+H0)/3):
            r=block.q(val); p=block.p(f(val))
            assert F('.45')<=r<=F('.55') and min(p)>0 and sum(p)==1
            targets=block.children(val)
            assert targets[0]==val
            B=[]
            for j,(b,x) in enumerate(zip(block.branches,targets)):
                if j and b.loc in game.index:assert O<=game.decode(b.loc,x)<=I
                if b.loc=='L':assert l0<=x<=l1
                if b.loc=='Q':assert q0<=x<=q1
                if b.loc=='zero':assert x==0
                a0,v=game.contribution(first+j,second,z0)
                a1,v1=game.contribution(first+j,second+1,z0)
                assert 0<a1-a0<=F(23,320) and v==v1
                assert affine(a0,a1,r)+d*x==val
                B.append(v+d*f(x))
            assert min(B[1:])>B[0]
            assert sum(p[i]*B[i] for i in range(len(p)))==f(val)
            assert sum(b.mass*(f(x)-f(b.a)) for b,x in zip(block.branches,targets))==f(val)-f(block.c)
            for a in range(3):
                testrow=first+block.nrows+a
                u=game.contribution(testrow,second,z0)[0]
                v=game.contribution(testrow,second+1,z0)[0]
                assert affine(u,v,r)<=val
            for b in range(block.testsB):
                bet=sum(p[i]*game.contribution(first+i,second+2+b,z0)[1] for i in range(len(p)))
                assert bet==f(val)
    for v in (O,I,F(3),z0,z1):
        for i,j in product(range(len(game.rows)),range(len(game.cols))):
            x,y=game.contribution(i,j,v)
            assert -penalty<=x<=1-d and -penalty<=y<=60
    changes=[]
    for i,j in product(range(len(game.rows)),range(len(game.cols))):
        x,y=game.contribution(i,j,z0);u,v=game.contribution(i,j,z1)
        if (x,y)!=(u,v):
            assert y==v==-penalty and x!=u
            changes.append((i,j))
    assert len(changes)==2
    return changes

def sampled_input(g,n,steps):
    z=g.z(n);s=I
    for k in range(n+1):
        x=g.X('load',s)
        chosen=[B.name for B in g.locations['load'] if B.admissible(x,z)]
        if k<n:assert chosen==['inc-load']
        else:assert chosen==['exit-load']
        s/=14
    s=F(1,7*14**n)
    op=g.select(0,g.X(0,s),z)
    assert op.name==('op0-zero' if n==0 else 'op0-positive')
    for p in (2,3,5):
        expected=(n if p==2 else 0)==0
        assert good(s,prime_set(p))==expected
        assert good(s*p,prime_set(0))==(not expected)
    if n==0:return
    s=2*s/7
    for _ in range(steps):
        x=g.X(1,s)
        block=g.select(1,x,z)
        assert block.name=='op1' and block.children(x)[1]==g.X(1,s/7)
        assert g.X(1,s/7)<x
        s/=7

def packet(g,n):
    z=g.z(n)
    nodes,rules=g.assemble(n)
    def hdist(p):return {str(i):str(v) for i,v in p.items()}
    def dump(node):
        a,x=node;u,v,t=rules[node]
        return dict(label=a,value=[str(t) for t in (pair(x) if a!='safe' else (O,O))],
                    row=hdist(u),column=hdist(v),regular_next_by_row={str(i):nodes.index(s) for i,s in t.items()})
    grid=[[list(map(str,g.payoff(i,j,z))) for j in range(len(g.cols))] for i in range(len(g.rows))]
    costs=[]
    for i in range(len(g.rows)):
        for j in range(len(g.cols)):
            q=g.payoff(i,j,g.z(n+1))
            if grid[i][j]!=list(map(str,q)):
                assert str(q[1])==grid[i][j][1]
                costs.append([i,j,str(q[0])])
    return dict(discount=str(d),input=n,parameter=str(z),next_parameter=str(g.z(n+1)),
        roles=[[a.name for a in acts] for acts in (g.rows,g.cols)],stage=grid,
        replacements_for_next_input=costs,start=1,unexpected=0,states=[dump(node) for node in nodes])

def main():
    parser=ArgumentParser()
    parser.add_argument('--export',type=Path)
    args=parser.parse_args()
    for complete in (False,True):
        G=Game(complete=complete)
        changes=test_table(G)
        for n in (0,1,2,3,5,7,10,33,67):sampled_input(G,n,54)
        print("Family",2 if complete else 1,"example menus",len(G.rows),len(G.cols),
              "parameter",G.z(0),"vs",G.z(1),"changes",changes)
    test_table(Game(program=(('inc',2,1),('inc',3,2),('inc',5,3),('test',5,'halt',2))))
    if args.export:
        data=packet(G,0)
        with args.export.open('x') as out:
            json.dump(data,out,separators=(',',':'))
            out.write('\n')
        print("Complete table and",len(data['states']),"public instructions exported.")

if __name__=='__main__':main()
