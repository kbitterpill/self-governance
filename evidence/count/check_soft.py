"""Small exact checks for soft weights. These are not checks of a limiting law."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from re import findall


def positions(word):
    pos = [(0, 0)]
    for dx, dy in word:
        x, y = pos[-1]
        pos.append((x+dx, y+dy))
    return pos


def cost(word):
    hist = Counter(positions(word))
    return sum(a*(a-1)//2 for a in hist.values())


def split(word):
    v = positions(word)
    coverage = []
    anchors = []
    blocked = set()
    for i, (x, y) in enumerate(v):
        if (x, y) in blocked:
            continue
        for a in range(-2, 3):
            for b in range(-2, 3):
                if abs(a)+abs(b) <= 2:
                    blocked.add((x+a, y+b))
        j = i
        while word[j:j+2] == ((1,0),(-1,0)):
            j += 2
        anchors.append(((x,y), (j-i)//2))
        coverage.extend(range(i,j))
    skeleton = tuple(w for i,w in enumerate(word) if i not in coverage)
    return skeleton, anchors


def reconstruct(skeleton, anchors):
    pos = positions(skeleton)
    additions = {pos.index(a): m for a,m in anchors}
    word = []
    for i in range(len(pos)):
        word.extend(((1,0),(-1,0))*additions.get(i,0))
        if i < len(skeleton):
            word.append(skeleton[i])
    return tuple(word)


def check_classes():
    # Two axes already allow blocked neighbors and multiple returns.
    directions = ((1,0),(-1,0),(0,1),(0,-1))
    cases = 0
    for word in product(directions, repeat=7):
        skeleton, anchors = split(word)
        assert reconstruct(skeleton, anchors) == word
        hist = Counter(positions(skeleton))
        for i, ((x,y),m) in enumerate(anchors):
            altered = anchors.copy()
            altered[i] = ((x,y), m ^ 1)
            word2 = reconstruct(skeleton, altered)
            assert split(word2) == (skeleton, altered)
            h = hist[x,y]+hist[x+1,y]+4*(m//2)
            assert cost(word2)-cost(word) == h*(1-2*(m%2))
            cases += 1
    print("Shuttle toggles with exact occupation changes =", cases)


def check_encounter_order():
    # One spatial coordinate suffices for the repeated-site and tie cases.
    def path(w):
        pos = [0]
        for x in w:
            pos.append(pos[-1]+x)
        return pos
    count = bad_ties = 0
    for v, a, ap in product(product((-1,1), repeat=4),
                            product((-1,1), repeat=5),
                            product((-1,1), repeat=4)):
        v, a, ap = path(v), path(a), path(ap)
        n = len(v)-1
        if abs(a[-1]-v[-1]) != 1:
            continue
        b = v[::-1]+ap[1:]
        c = a[::-1]
        l = len(c)-1
        assert b[n] == c[l]
        k0 = sum(x == y for x in a for y in ap)
        cross = sum(x == y for x in a[1:] for y in v[1:])
        pairs = [(j,i) for j,y in enumerate(c) for i,x in enumerate(b) if x == y]
        before = sum(j<l or (j==l and i>n) for j,i in pairs)
        wrong = sum(j<l or (j==l and i<n) for j,i in pairs)
        assert before <= k0+cross
        bad_ties += wrong>k0+cross
        count += 1
    print("Repeated-site encounter orders =", count)
    print("Cases breaking this bound with ascending ties =", bad_ties)


if __name__=="__main__":
    check_classes()
    check_encounter_order()
