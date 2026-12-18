"""Exact finite checks for the angular loss and contact sums.

No simulation or numerical continuum limit is used. These checks do not prove
the entropy, localization, averaging or asymptotic assertions.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict


def square_add(z, w):
    return (z[0]+w[0], z[1]+w[1])


def scale(z, a):
    return (a*z[0], a*z[1])


def norm2(z):
    return z[0]**2+z[1]**2


def norm_difference_leq(x, y, d):
    """Whether sqrt(x) <= sqrt(y) + d by exact arithmetic, d >= 0."""
    assert x >= 0 and y >= 0 and d >= 0
    z = x-y-d*d
    return z <= 0 or z*z <= 4*d*d*y


def check_angular():
    # Exponents of a one-dimensional compound Poisson process, optionally with drift.
    unit = [(F(1-t*t, 1+t*t), F(2*t, 1+t*t)) for t in range(-4, 5)]
    count = 0
    for a, b, d in product(unit, unit, range(-4, 5)):
        zs = []
        for m in (1, 2):
            z = (F(), F(d*m))
            for rate, (x, y) in zip([1, 3], [a, b]):
                if m == 2:
                    x, y = x*x-y*y, 2*x*y
                z = square_add(z, scale((1-x, -y), rate))
            zs.append(z)
        z, u = zs
        assert norm_difference_leq(norm2(u), 4*norm2(z), 2*z[0])
        if z[1]:
            assert norm2(u) < 16*norm2(z)
        count += 1
    print("Complex angular inequalities =", count)


def check_second_moment():
    # Distributions supported on a line in Z^4 give asymmetric test arrays.
    count = 0
    for a in product(range(4), repeat=5):
        p = defaultdict(int, {j-2: v for j, v in enumerate(a)})
        E = sum(v*v for v in a)
        R = sum(p[j]*p[-j] for j in range(-2, 3))
        crossed = sum(p[x]*p[y]**2*p[-x-y]
                      for x, y in product(range(-2,3), repeat=2))
        assert crossed <= E*E and R <= E
        # Physical form of the identity R = E - 2 ||Im p-hat||_2^2.
        assert 2*(E-R) == sum((p[x]-p[-x])**2 for x in range(-2,3))
        count += 1
    print("Asymmetric spatial arrays =", count)


def check_averaging():
    # For each length, verify the minimum number of simultaneous good cuts
    # after two losses of at most n/10 and the adjacent 4-adic shell range.
    count = 0
    for j in range(3, 8):
        N = 4**j
        nums = defaultdict(int)
        for n in range(N, 4*N):
            lo, hi = (n+2)//3, 2*n//3
            assert hi-lo+1-2*(n//10) >= F(n, 12)
            assert lo >= N//4 and hi < 4*N
            assert n-hi >= N//4 and n-lo < 4*N
            if 2*N <= n < 4*N:
                nums[n] = min(n-2*N+1, 4*N-1-n)
            count += 1
        assert sum(nums.values()) == N*N and max(nums.values()) == N
        assert sum(abs(nums[n]-nums[n-1]) for n in range(2*N, 4*N)) == 2*N
    print("Time lengths and triangular weights =", count)


if __name__ == "__main__":
    check_angular()
    check_second_moment()
    check_averaging()
