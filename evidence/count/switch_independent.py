"""Finite checks for the first-visit switch in Appendix D. Python 3.10+.

Symmetry reduction on all nearest-neighbor input words of length 2*N-2 in Z^4,
including repeated visits. The first new axis in each word is assigned the next
coordinate and its first sign is positive. The ordered *pair* of outputs is
then normalized afresh by a single signed permutation, starting at their common
root. No enumerator or auxiliary function is imported from the manuscripts.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate
from math import prod

# Balanced base-100 encodes coordinates up to distance 20 without collisions.
axes = (1, 100, 10000, 1000000)
def canonical_inputs(n, k=0):
    if not n:
        yield ()
        return
    for a in axes[:k]:
        for s in (-1,1):
            for tail in canonical_inputs(n-1,k):
                yield (s*a,)+tail
    if k < 4:
        for tail in canonical_inputs(n-1,k+1):
            yield (axes[k],)+tail

def steps(path):
    return tuple(b-a for a,b in zip(path,path[1:]))

def normalize(pair):
    lookup = {}
    for word in pair:
        for a in word:
            if a not in lookup:
                b = axes[len(lookup)//2]
                lookup[a], lookup[-a] = b, -b
    return tuple(tuple(lookup[a] for a in word) for word in pair)

def paths(word):
    return tuple(accumulate(word, initial=0))

def energy(counts):
    return sum(v*(v-1)//2 for v in counts.values())

def check(N):
    image = defaultdict(list)
    total = nvalid = reps = 0
    m = 2*N-2
    for increments in canonical_inputs(m):
        reps += 1
        numaxes = len(set(map(abs,increments)))
        total += prod(2*(4-i) for i in range(numaxes))
        walk = paths(increments)
        for i in range(1,N):
            for j in range(1,N):
                t = N-1+i-j
                u,v = walk[t-i], walk[t+j]
                if walk[t] in (u,v) or abs(u-v) not in axes:
                    continue
                nvalid += 1
                # Construct outputs from steps, not from shared positions.
                p = tuple(-a for a in increments[t-i:t][::-1]) + (v-u,) + increments[t+j:]
                q = increments[t:t+j] + (u-v,) + tuple(-a for a in increments[:t-i][::-1])
                assert len(p) == len(q) == N
                recovered = (tuple(-a for a in q[j+1:][::-1]) + tuple(-a for a in p[:i][::-1])
                             + q[:j] + p[i+1:])
                assert recovered == increments
                image[normalize((p,q))].append((i,j,energy(Counter(walk))))
    assert total == 8**m
    repeated = repeated_ends = strict = redundant = 0
    firsts = max_firsts = 0
    worst = 0
    for (p,q), records in image.items():
        P,Q = paths(p), paths(q)
        A,B = Counter(P), Counter(Q)
        both = A.keys() & B.keys()
        k = len(both)
        assert k >= 3
        worst = max(worst,k)
        if len(records)>1:
            repeated += 1
        assert len(set((i,j) for i,j,_ in records)) == len(records)
        pairs = defaultdict(list)
        for i,j,h in records:
            x,y = P[i],Q[j]
            assert len({x,y,0}) == 3
            assert P[i+1] == y and Q[j+1] == x
            common = {x,y,0}
            loss = sum((A[z]-1)*(B[z]-1) for z in common)
            loss += sum(A[z]*B[z] for z in both - common)
            assert loss == h - energy(A) - energy(B) and loss >= k-3
            if h == 0:
                strict += 1
                assert k == 3 and len(records)==1
            pairs[(x,y)].append((i,j))
        assert len(pairs)<=(k-1)*(k-2)
        image_firsts = 0
        for (x,y), marks in pairs.items():
            initial = [(i,j) for i,j in marks if i == P.index(x) and j == Q.index(y)]
            assert len(initial)<=1
            image_firsts += len(initial)
            if len(marks)>1:
                repeated_ends += 1
            lx = A[x]+B[x]-1
            ly = A[y]+B[y]-1
            assert len(marks) <= A[x]*B[y] <= lx*ly
            assert sum(Fraction(1,lx*ly) for i,j in marks) <= 1
            if len(marks)>1 and all(A[z]*B[z]==A[z]+B[z]-1 for z in both) and k==3:
                redundant += 1
        firsts += image_firsts
        max_firsts = max(max_firsts,image_firsts)
        assert image_firsts <= min(k-1,(k-1)*(k-2))
    print(f"N={N} orbits={reps} words={total} marked_orbits={nvalid} strict_marked={strict} "
          f"images={len(image)} multi_images={repeated} repeat_same_edge={repeated_ends} "
          f"first_marks={firsts} max_firsts_per_image={max_firsts} "
          f"max_shared_sites={worst} repeat_edge_without_extra_cost={redundant}")

if __name__ == "__main__":
    for length in (3,4,5):
        check(length)
