"""An integer exhaustion of OpenGoat 49f366e362c4, using Python 3.10+.

Six vertices are marked. Name the remaining vertex o. A spoke joins o
to a marked vertex. A rim edge joins two marked vertices (the rim is K6).
A type stores (x, y, h, k). Every division below has a nonzero divisor
and zero remainder. The only symmetry used is permuting marked vertices
to sort their six spoke types. No two rim edges are assumed equal.

The test deliberately uses the triangle equations ONLY for spokes. Each
incidence has its own choice of z and w, as in the quantified statement.
Zero survivors therefore also proves the version with all 21 tests.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from typing import NamedTuple


class Edge(NamedTuple):
    x: int
    y: int
    h: int
    k: int


def divisors(n):
    return [d for d in range(-n, n + 1) if d and n % d == 0]


def types(r):
    return tuple(
        Edge(x, y, x + y, 4 // x - 32 // y)
        for x, y in product(divisors(4), divisors(32))
        if (x + y + 3 * (2 * x - 2 - r)) % 9 == 0
    )


SPOKES, RIM = types(1), types(2)
AT = defaultdict(set)
for z, w in product(divisors(8), divisors(16)):
    AT[z + w].add((z, 8 // z - 16 // w))


def totals(edges):
    return tuple(sum(e[t] for e in edges) for t in (0, 2, 3))


def distributions():
    # The h rows at o and at the six marked vertices sum to 36 and
    # 6 * 27. Subtract the spokes and divide by two to obtain 63.
    by_xk = defaultdict(list)
    for a in combinations_with_replacement(SPOKES, 6):
        x, h, k = totals(a)
        if h == 36:
            by_xk[42 - x, -198 - k].append(a)
    min_x = min(x for x, _ in by_xk)
    max_k = max(k for _, k in by_xk)

    def visit(start, slots, x, h, k, row):
        if slots == 0:
            if h == 63:
                for a in by_xk.get((x, k), ()):
                    yield a, row
            return
        # These bounds hold for every individual type.
        if x + 4 * slots < min_x or k - 36 * slots > max_k:
            return
        if not h - 36 * slots <= 63 <= h + 33 * slots:
            return
        for j in range(start, len(RIM)):
            b = RIM[j]
            yield from visit(j, slots - 1, x + b.x, h + b.h, k + b.k, row + (b,))

    yield from visit(0, 15, 0, 0, 0, ())


@lru_cache(maxsize=16384)
def attainable(values):
    # Dynamic programming over independent pairs (z, 8/z - 16/w).
    if not values:
        return frozenset({(0, 0)})
    return frozenset((s + z, t + v)
                     for s, t in attainable(values[:-1])
                     for z, v in AT[values[-1]])


def options(a, i, budget):
    # The edge under test is {o,i}. Its other five vertices are j.
    # The triangle {o,i,j} has r = 2. rows(x,{o,i}) sums the six
    # spokes, the i-th spoke once more and the five incident rim edges.
    spoke = a[i]
    sx, _, sk = totals(a)
    others = a[:i] + a[i + 1:]
    allowed = []
    for mate in others:
        allowed.append([(edge, spoke.h + mate.h + edge.h - 12)
                        for edge in budget if AT[spoke.h + mate.h + edge.h - 12]])
    counts = budget.copy()
    row, values = [], []

    def choose(j, x, h, k):
        if j == 5:
            if h + spoke.h != 27:
                return
            zsum = 2 * spoke.x + spoke.h + sx + x - 22
            lsum = 2 * spoke.k + sk + k + 93
            if (zsum, lsum) in attainable(tuple(sorted(values))):
                yield tuple(row)
            return
        for edge, value in allowed[j]:
            if counts[edge] == 0:
                continue
            if j == 4 and h + edge.h + spoke.h != 27:
                continue
            counts[edge] -= 1
            row.append(edge)
            values.append(value)
            yield from choose(j + 1, x + edge.x, h + edge.h, k + edge.k)
            values.pop()
            row.pop()
            counts[edge] += 1

    yield from choose(0, 0, 0, 0)


def join(rows, budget):
    # A rim edge must agree in the two endpoint rows. Charge it to its
    # lower endpoint so each of the 15 copies is counted exactly once.
    def place(i, prefix, left):
        if i == 6:
            if not any(left.values()):
                yield prefix
            return
        forced = tuple(prefix[j][i - 1] for j in range(i))
        for row in rows[i]:
            if row[:i] != forced:
                continue
            new = Counter(row[i:])
            if new <= left:
                yield from place(i + 1, prefix + (row,), left - new)

    yield from place(0, (), budget)


def solve():
    considered = extendible = 0
    for a, b in distributions():
        considered += 1
        budget = Counter(b)
        by_type = {}
        # Removing any one of a consecutive block of equal entries
        # yields the same ordered list of five neighbours.
        for i, t in enumerate(a):
            if t not in by_type:
                by_type[t] = list(options(a, i, budget))
                if not by_type[t]:
                    break
        else:
            extendible += 1
            for solution in join([by_type[t] for t in a], budget):
                raise RuntimeError(("Candidate requires inspection", a, b, solution))
    print("Spoke and rim type counts", len(SPOKES), len(RIM))
    print("Distributions satisfying all global sums", considered)
    print("Distributions admitting every spoke row separately", extendible)
    print("Compatible assignments", 0)
    if (len(SPOKES), len(RIM), considered, extendible) != (12, 12, 530, 54):
        raise RuntimeError("Unexpected enumeration counts")


if __name__ == "__main__":
    solve()
