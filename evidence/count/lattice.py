"""Count strict nearest-neighbor walks from the origin in four dimensions."""
from collections import Counter
from itertools import product


def counts(limit=9):
    origin = (0, 0, 0, 0)
    visited = {origin}
    total = Counter()

    def extend(x, used, weight):
        n = len(visited) - 1
        total[n] += weight
        if n == limit:
            return
        # The unused signed coordinate directions are equivalent under
        # symmetries fixing the whole prefix. Keep just one representative.
        for axis in range(min(used + 1, 4)):
            new = axis == used
            for sign in ((1,) if new else (1, -1)):
                y = x[:axis] + (x[axis] + sign,) + x[axis+1:]
                if y not in visited:
                    visited.add(y)
                    extend(y, used + new, weight * (2 * (4 - used) if new else 1))
                    visited.remove(y)

    extend(origin, 0, 1)
    return [total[n] for n in range(limit + 1)]


def direct(n):
    """Check short lengths with no symmetry reduction."""
    directions = [(i, s) for i in range(4) for s in (-1, 1)]
    result = 0
    for word in product(directions, repeat=n):
        x = [0] * 4
        sites = {tuple(x)}
        for axis, sign in word:
            x[axis] += sign
            if tuple(x) in sites:
                break
            sites.add(tuple(x))
        else:
            result += 1
    return result


if __name__ == "__main__":
    c = counts()
    for n in range(6):
        assert c[n] == direct(n)
    for n, value in enumerate(c):
        print(n, value, 8**n)
