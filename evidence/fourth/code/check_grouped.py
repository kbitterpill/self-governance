"""Exact finite check of the grouped-calendar accounting used in rare.tex.

This verifies the comparison of jump terms, including the ordinary mismatch
induced by the shared band. It does not verify the asymptotic rate estimates.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so all comparisons are checked")

N = 4
SLOTS = range(4)
LABELS = range(N)
EARLY, LATE = (0, 1), (2,)
BAND = (EARLY, LATE)
Y, V = 1, 3
# Each label pays low_i with probability 7/8 and high_i with probability 1/8.
LOW = (2, 1, 3, 0)
HIGH = (7, 8, 9, 6)
# Nomination parameters are A[i]/16. All subprobabilities are in 128ths.
A = (2, 3, 3, 2)
THETA = [Q(a, 16) for a in A]
B, E = Q(1, 4), Q(1, 2)
D = B + E
RHO = B / D
DEGREE = 128 * 8
DENOM = DEGREE**N

def tail(i, level):
    return Q(7*(LOW[i]>level)+(HIGH[i]>level), 8)

def price(slot, j):
    return (8 - j if slot == 0 else 7 - j if slot < 3 else 4 - j) if j else 100

def build(i, H):
    for slot in SLOTS:
        w = 32 - (2*A[i] if slot < 3 else 0)
        for member, mass in [(0, w), (1, 6*A[i]//len(H) if slot in H else 0)]:
            if mass:
                for x, prob in [(LOW[i],7), (HIGH[i],1)]:
                    yield (slot, member, x, prob*mass)

def play(k, H, draw, omit=-1):
    """Ordinary prices are sampled in slot and then label order."""
    j, check, deferred = k, False, []
    history, paid, raw, withheld = [], [0]*N, 0, [0]*N
    for s in SLOTS:
        if s == 2:
            check = H == LATE and j == k
        for i, (t, member, x, _) in enumerate(draw):
            history.append(j)
            if t != s or i == omit:
                continue
            gain = max(x-price(s, j), 0)
            raw += gain
            if member and check:
                withheld[i] = gain
                deferred.append(i)
            elif gain:
                j -= 1
    small = False
    for i in deferred:
        x = draw[i][2]
        if (x>V and j>0) or (Y<x<=V and not small and j>=2):
            small |= x<=V
            j -= 1
            paid[i] = x
    return history, raw, withheld, paid

assert sum(THETA[i]*tail(i,Y) for i in LABELS) <= Q(1,2)

def run(k):
    # T times 8 is the unconditional expected positive jump at a tested price.
    T = [[[7*max(LOW[i]-price(s,j),0)+max(HIGH[i]-price(s,j),0)
           for j in range(k+1)] for s in SLOTS] for i in LABELS]
    rows, jump, loss, deletion, end = {}, {}, {}, {}, {}
    floor = 0
    for H in BAND:
        rows[H] = [[0]*4 for _ in LABELS]
        raw = cost = credit = 0
        improvement = [0]*N
        options = [list(build(i,H)) for i in LABELS]
        assert all(sum(x[-1] for x in choices)==DEGREE for choices in options)
        for draw in product(*options):
            weight = prod(x[-1] for x in draw)
            J, Jraw, foregone, paid = play(k,H,draw)
            raw += weight*Jraw
            for i in LABELS:
                M = play(k,H,draw,i)[0]
                assert all(x>=z for x,z in zip(M,J))
                s = draw[i][0]
                assert M[s*N+i] == J[s*N+i]
                improvement[i] += weight*(paid[i]-foregone[i])
                for s in SLOTS:
                    loc = s*N+i
                    present, removed = T[i][s][J[loc]], T[i][s][M[loc]]
                    rows[H][i][s] += removed*weight
                    cost += present*weight
                    credit += (removed-present)*weight
        jump[H] = Q(raw,DENOM)
        loss[H] = Q(cost,DENOM*32)
        deletion[H] = Q(credit,DENOM*32)
        end[H] = [Q(x,DENOM) for x in improvement]

    def mix(values):
        return (1-RHO)*values[EARLY]+RHO*values[LATE]
    mismatch = 0
    for i in LABELS:
        m = Q(HIGH[i],8)
        chance = D*sum(THETA[j]*tail(j,V) for j in LABELS if j!=i)
        gap = [Q(rows[EARLY][i][s]-rows[LATE][i][s],DENOM*8) for s in SLOTS]
        assert all(abs(gap[s])<=m*chance for s in (*EARLY,*LATE))
        adjustment = THETA[i]*(RHO*sum(gap[s] for s in EARLY)-(1-RHO)*gap[2])/4
        mismatch += adjustment
        floor -= THETA[i]*(RHO*E+(1-RHO)*B)*m*chance
        # Bound from the event of no competing payment or ordinary qualification.
        safe = Q(1)
        late_mean = Q(0)
        for j in LABELS:
            if j==i: continue
            crowd = D*THETA[j]*tail(j,Y)
            for s in SLOTS:
                sub = (1-THETA[j])/4 if s<3 else Q(1,4)
                rate = sub*tail(j,price(s,k))
                crowd += rate
                if s>=2: late_mean += rate
            safe *= 1-crowd
        loss_prob = chance + late_mean**k / prod(range(1,k+1))
        bound = B*THETA[i]*(Y*tail(i,Y)*safe-m*loss_prob)
        assert RHO*end[LATE][i] >= bound
        floor += bound

    assert mix(jump)-mix(loss) == mix(deletion)+mismatch
    net = mix(jump)-mix(loss)+RHO*sum(end[LATE])
    assert net >= floor
    print("k",k,"net",net,"deletion",mix(deletion),"ordinary mismatch",mismatch,
          "deferred increment",RHO*sum(end[LATE]),"bound",floor)

if __name__ == "__main__":
    for capacity in (2,3,4):
        run(capacity)
