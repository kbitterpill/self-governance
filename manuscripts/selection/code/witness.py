"""Build an illustrative finite rank law from the stopped experiment.

This is a numerical example, not a part of the proof. Decimal uses high
precision with rounded logarithms. The exact proof in the archive is in Lean.
Run e.g. python3 -B code/witness.py 120 3 500 --labels.
"""

import argparse
from decimal import Decimal as R, localcontext
from math import comb


def clipped_binomial(n, k, p):
    if not p:
        return R(0)
    if p == 1:
        return R(k)
    return R(k)-sum((k-j)*comb(n,j)*p**j*(1-p)**(n-j) for j in range(k))


def stopped_law(n, k, count, tilt=None):
    """Return decreasing rewards and both sides of the two value comparisons."""
    if not (1 <= k < n and count > 0):
        raise ValueError("Require n>k>=1 and a positive number of labels.")
    a = R("2.7")/R(k).sqrt() if tilt is None else R(tilt)
    if a <= 0:
        raise ValueError("Use a positive tilt.")
    m = R(k)/n
    # R(j,0) and V(j,0)
    reference = [(-a*j).exp() for j in range(k+1)]
    value = [R(0)]*(k+1)
    levels = [R(0)] + [None]*count
    for l in range(1,n+1):
        old = value
        reference = [(-a*m*l).exp()] + [
            (1-m)*reference[j]+m*reference[j-1] for j in range(1,k+1)]
        value = [R(0)] + [a*(j+m*l)+reference[j].ln() for j in range(1,k+1)]
        for j in range(1,k+1):
            intercept = value[j]-old[j]
            slope = (old[j]-old[j-1])/count
            for i in range(1,count+1):
                v = intercept+i*slope
                if levels[i] is None or levels[i] > v:
                    levels[i] = v

    rewards = [count*(y-x) for x,y in zip(levels,levels[1:])]
    tol = R('1e-35')
    if any(v < -tol for v in rewards) or any(x+tol < y for x,y in zip(rewards,rewards[1:])):
        raise ArithmeticError("Insufficient precision to check the rewards.")
    # Direct Bellman recursion on labels with equal weights.
    B = [R(0)]*(k+1)
    for _ in range(n):
        B = [R(0)] + [sum(max(B[j],x+B[j-1]) for x in rewards)/count for j in range(1,k+1)]
    # Prophet by telescoping the expected number of labels above each rank.
    prophet, prev = R(0), R(0)
    for i,x in enumerate(rewards,1):
        now = clipped_binomial(n,k,R(i)/count)
        prophet += (now-prev)*x
        prev = now
    if B[k] > value[k]+tol:
        raise ArithmeticError("Upper comparison failed.")
    return rewards, B[k], prophet, value[k], reference[k]


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("n", type=int, nargs="?", default=120)
    cmd.add_argument("k", type=int, nargs="?", default=3)
    cmd.add_argument("count", type=int, nargs="?", default=500)
    cmd.add_argument("--labels", action="store_true")
    args = cmd.parse_args()
    with localcontext() as ctx:
        ctx.prec = 64
        rewards,online,prophet,upper,ref = stopped_law(args.n,args.k,args.count)
        print(f'{args.n} offers, {args.k} slots, {args.count} equally likely labels')
        print(f'Stopped transform {ref:.12f}')
        print(f'Online {online:.12f} <= potential {upper:.12f}')
        print(f'Prophet {prophet:.12f}')
        if prophet:
            print(f'Ratio {online/prophet:.12f}')
        if args.labels:
            for i,x in enumerate(rewards,1):
                print(f'{i}\t{x:.30g}')


if __name__ == "__main__":
    main()
