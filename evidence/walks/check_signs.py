from pathlib import Path
from math import prod
from collections import Counter

terms = [tuple(map(int,line.split())) for line in Path("walk.txt").read_text().splitlines()]
N=max(row[0] for row in terms)
assert N==12 and len(terms)==(N+1)*(N+2)//2
# Terms in signed-coordinate orbit basis 2^k (d)_k
H={(n,k):list(rest) for n,k,*rest in terms}
for d in range(N+1):
    def evaluate(n,j):
        return sum(H[n,k][j]*prod(2*(d-i) for i in range(k)) for k in range(n+1))
    c=[evaluate(n,0) for n in range(N+1)]
    assert c[0]==1
    pi=[0,2*d]
    for n in range(2,N+1):
        pi.append(c[n]-sum(pi[i]*c[n-i] for i in range(1,n)))
        chain=sum((-1)**j * evaluate(n,j+1) for j in range(1,n))
        assert pi[-1]==chain,(d,n,pi[-1],chain)
for n in range(2,N+1):
    signed,theta,residual=[],[],[]
    for k in range(n+1):
        hits=H[n,k][2:]
        assert hits[0]==H[n,k][1]
        s=sum((-1)**(n+j) * a for j,a in enumerate(hits))
        assert s>=0,(n,k,s)
        signed.append(s)
        if n%2:
            q=(1 if n==3 else 3) * (H[n-1,k][1] if k<n else 0)
            assert hits[1]>=q,(n,k,hits,q)
            theta.append(hits[1]-q)
            residual.append(sum(hits[2:]))
    assert signed[1]==1 and any(signed)
    print(f'n={n:2d} sign-adjusted pi in orbit basis: {signed[:1+n//2]}')
    if n%2:
        print('  n odd, 2-hit excess vs theta:',theta[:1+n//2], '>=3 hits:',residual[:1+n//2])
print('Inverse, first-hit and polygon identities agree as polynomials for n=2,...,12.')
