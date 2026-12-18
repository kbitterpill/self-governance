"""Independent exact checks of the finite comparison on a rational grid."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb


def below(q,k):
    g=[1]
    for x in q:
        g = [a*(1-x)+b*x for a,b in zip(g+[0],[0]+g)]
    return sum(g[:k])


def equalize(p,k):
    q=sorted(p,reverse=True)
    s=below(q[1:],k)
    while q[0]>q[-1]:
        j=1
        while q[0]==q[j]:
            j+=1
        avg=(j*q[0]+q[j])/(j+1)
        for t in [F(1,3),F(2,3),F(1)]:
            z=[a+t*(avg-a) for a in q[:j+1]]+q[j+1:]
            h=below(z[1:],k)
            assert h<=s,(q,z,k,h,s)
            s=h
        q=z
    assert below([sum(p)/len(p)]*(len(p)-1),k)==s


def check():
    count=0
    for n in range(1,8):
        for p in combinations_with_replacement([F(i,5) for i in range(6)],n):
            for k in range(max(1,int(sum(p)+F(4,5))),n+1):
                equalize(p,k)
                count+=1
    print('exact grids and leveling path',count)
    for n in range(2,15):
        for k in range(1,n+1):
            for j in range(1,11):
                z=F(j*k,10)
                s=z/n
                g=sum(F(min(i,k))*comb(n,i)*s**i*(1-s)**(n-i) for i in range(n+1))
                h=below([s]*(n-1),k)
                assert (g/z)**2>=h
    print('linear derivative bound passed')


if __name__=='__main__':
    check()
