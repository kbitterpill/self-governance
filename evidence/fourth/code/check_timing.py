"""Exact finite checks of the two order comparisons and of the last-place rate.

Every label draws an independent time index and an independent binary offer.
A deterministic tie order gives distinct positions. The comparison is the
discrete analogue of the inspection terms after subtracting common potential
costs. This does not verify the continuous limit theorem.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod

OFFERS = ((1, 11), (2, 8), (0, 6), (4, 7))
N = len(OFFERS)
LABELS = range(N)
TIMES = range(4)
SLOTS = list(product(TIMES, LABELS))
CANDIDATES = {0, 1, 3}
WINDOW = {2, 3}
# Times are chronological here. Moved mass is sent from W to its left.
BASE = (1, 1, 1, 1)
SHIFT = (2, 2, 0, 0)


def require(ok):
    if not ok:
        raise ArithmeticError("timing test failed")


def pos(t, i):
    return N * t + i


def price(t, j):
    # Time-dependent public thresholds, ordered in inventory.
    return (5 - t) * 2 - j


def eligible(x, t):
    return x >= 3 - t // 2


def accepts(x, t, j):
    return j > 0 and x > price(t, j) and eligible(x, t)


def contribution(x, t, j):
    if accepts(x, t, j):
        return x - price(t, j)
    return 0


# Twice the expected jump, to keep the sum integral.
T = {
    (t, i, j): sum(contribution(x, t, j) for x in OFFERS[i])
    for t, i in SLOTS
    for j in range(4)
}
last = {(t, i): sum(accepts(x, t, 1) for x in OFFERS[i]) for t, i in SLOTS}
means = [sum(row) for row in OFFERS]


def run(k, ts, xs, skip=-1, defer=False):
    """Pre-inspection inventories and first deferred label."""
    inventory = k
    rows = []
    label = -1
    jumped = 0
    for t, i in SLOTS:
        rows.append(inventory)
        if i == skip or ts[i] != t:
            continue
        if defer and label == -1 and t in WINDOW and i in CANDIDATES:
            label = i
        else:
            jumped += 2 * contribution(xs[i], t, inventory)
            if accepts(xs[i], t, inventory):
                inventory -= 1
    rows.append(inventory)
    if label >= 0 and inventory > 0:
        jumped += 2 * xs[label]
    return rows, label, jumped


def check(k, defer):
    densities = [BASE if defer or i not in CANDIDATES else SHIFT for i in LABELS]
    lhs = rhs = order_credit = end_prob = rate = 0
    count = 0
    for ts in product(TIMES, repeat=N):
        weight = prod(densities[i][ts[i]] for i in LABELS)
        if weight == 0:
            continue
        for xs in product(*OFFERS):
            count += weight
            rows, label, jumped = run(k, ts, xs, defer=defer)
            # 8 times each contribution = four time bins and binary offers.
            direct = 4 * jumped - sum(T[t, i, rows[pos(t, i)]] for t, i in SLOTS)
            lhs += weight * direct
            if not defer:
                rhs += weight * sum(
                    (densities[i][t] - 1) * T[t, i, rows[pos(t, i)]] for t, i in SLOTS
                )
                end_prob += weight * 8 * (int(rows[0] > 0) - int(rows[-1] > 0))
            for i in LABELS:
                missing, _, _ = run(k, ts, xs, skip=i, defer=defer)
                require(all(a >= b for a, b in zip(missing, rows, strict=True)))
                require(rows[pos(ts[i], i)] == missing[pos(ts[i], i)])
                for t in TIMES:
                    j = pos(t, i)
                    # Nonnegative after a prefix is deleted.
                    order_credit += (
                        weight
                        * densities[i][t]
                        * (T[t, i, missing[j]] - T[t, i, rows[j]])
                    )
                    if not defer and missing[j] == 1:
                        rate += weight * densities[i][t] * last[t, i]
                if not defer or i not in CANDIDATES:
                    continue
                ordinary, _, _ = run(k, ts, xs, skip=i)
                for t in WINDOW:
                    j = pos(t, i)
                    first = all(
                        ts[l] not in WINDOW or pos(ts[l], l) > j
                        for l in CANDIDATES
                        if l != i
                    )
                    if ts[i] == t:
                        require(first == (label == i))
                    if first:
                        require(ordinary[j] == missing[j])
                        rhs += weight * (
                            means[i] * (ordinary[-1] > 0) - T[t, i, ordinary[j]]
                        )
                        if ts[i] == t:
                            require(ordinary[-1] == rows[-1])
    require(count == 8**N)
    require(order_credit >= 0 and lhs - rhs == order_credit)
    if not defer:
        require(end_prob == rate)
    print(
        "capacity",
        k,
        "first deferral" if defer else "advance",
        "net jump",
        Q(lhs, 8 * count),
        "comparison",
        Q(rhs, 8 * count),
        "deletion credit",
        Q(order_credit, 8 * count),
    )


if __name__ == "__main__":
    for k in (2, 3):
        check(k, True)
        check(k, False)
