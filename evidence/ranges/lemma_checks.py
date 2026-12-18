"""Check every numbered claim in the proof of the oscillation lemma against
a high-precision iteration, for j = 1..N."""
import sys
from decimal import Decimal as Dc
import iterate as it

N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
f = it.f0(); fs = [f]; us = []
for j in range(N + 2):
    fn, up = it.step(f); fs.append(fn); us.append(up); f = fn
st = [None] + [it.stats(fs[j]) for j in range(1, N + 2)]
ch = [None]; lev = [None]; tv = [None]
for j in range(1, N + 1):
    pts, vals = it.critical_values(fs[j + 1], us[j])
    n, c = it.best_level(vals)
    ch.append(n); lev.append(c)
    tv.append(sum(abs(a - b) for a, b in zip(vals, vals[1:])))
ok = True
def check(name, cond):
    global ok
    if not cond:
        ok = False
    print(("PASS  " if cond else "FAIL  ") + name)

check("values of f_j in [-1, 3]", all(st[j]['lo'] >= -1 - it.TOL and st[j]['hi'] <= 3 for j in range(1, N + 2)))
check("flat pieces only at 0 and -1", all(set(st[j]['flats']) <= {'0E-20', '-1.00000000000000000000'} for j in range(1, N + 2)))
check("no downward jumps", all(st[j]['down'] == 0 for j in range(1, N + 2)))
check("hull length of support of f_j >= j", all(st[j]['r'] - st[j]['l'] >= j for j in range(1, N + 2)))
check("left edge moves left by at least sqrt 2 each step", all(st[j + 1]['l'] <= st[j]['l'] - Dc(2).sqrt() + it.TOL for j in range(1, N + 1)))
check("right edge never moves left", all(st[j + 1]['r'] >= st[j]['r'] - it.TOL for j in range(1, N + 1)))
check("height at the left edge >= 1", all(fs[j][1].v >= 1 for j in range(1, N + 2)))
check("total variation of U_j equals the integral of |f_(j+1)|", all(abs(tv[j] - st[j + 1]['I']) < Dc('1e-25') for j in range(1, N + 1)))
check("jump count: J_(j+1) <= J_j + Z_j + Z_(j+1)", all(st[j + 1]['jumps'] <= st[j]['jumps'] + st[j]['zeros'] + st[j + 1]['zeros'] for j in range(1, N + 1)))
check("interior zero intervals have length <= 4", all(st[j]['maxzero'] <= 4 for j in range(1, N + 2)))
M = 0; good = True; goodZ = True; goodTV = True; goodDesc = True
for n in range(1, N + 1):
    M = max(M, ch[n])
    # lemma: M_N >= sqrt(N)/32
    if not (Dc(M) * 32 >= Dc(n).sqrt()):
        good = False
    Mm = max(1, M)
    for j in range(1, n + 1):
        if tv[j] > 4 * Mm: goodTV = False
    for j in range(1, n + 2):
        if st[j]['zeros'] > 2 * (Mm + 1): goodZ = False
    if st[n]['desc'] > 8 * Mm * n: goodDesc = False
check("lemma: M_N >= sqrt(N)/32 for N = 1..%d" % N, good)
check("total variation of U_j <= 4M", goodTV)
check("zero intervals Z_j <= 2(M+1)", goodZ)
check("descending pieces of f_N <= 8MN", goodDesc)
print()
print(" j  pieces jumps zero-int  hull    int|f_j|   most changes of side of U_j   level")
for j in list(range(1, 13)) + list(range(15, N + 1, 5)):
    print(f"{j:3d} {st[j]['pieces']:6d} {st[j]['jumps']:5d} {st[j]['zeros']:6d} {float(st[j]['r']-st[j]['l']):8.3f} {float(st[j]['I']):9.4f}   {ch[j]:6d}                      {float(lev[j]):.5f}")
print()
print("ALL CLAIMS HOLD" if ok else "SOME CLAIM FAILS")

assert ok
