"""An integer exhaustion for OpenGoat 6a53e27c3a52 (Python 3.10+).

Choose one of the three marked vertices as the centre. Among its six
neighbours put the four unmarked ones first. Sort each of the two groups
by its spoke label. We do not otherwise break symmetry.

Only the triangle equations for the six edges incident to the centre
are needed. FOR EACH SPOKE the five pairs z, w are chosen independently.
We keep all row assignments and require the two endpoints of any other
edge to agree on its label. Counts refer to these necessary conditions.
"""

from collections import defaultdict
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


def labels(r):
    return tuple(
        Edge(x, y, x + y, 4 // x - 32 // y)
        for x, y in product(divisors(4), divisors(32))
        if (x + y + 3 * (2 * x - 2 - r)) % 9 == 0
    )


LABELS = tuple(labels(r) for r in range(3))
VERTICES = range(6)
MARK = (0, 0, 0, 0, 1, 1)
TRI = defaultdict(set)
for z, w in product(divisors(8), divisors(16)):
    TRI[z + w].add((z, 8 // z - 16 // w))


def stars():
    for first in combinations_with_replacement(LABELS[1], 4):
        for last in combinations_with_replacement(LABELS[2], 2):
            a = first + last
            if sum(s.h for s in a) == 36:
                yield a


@lru_cache(maxsize=None)
def choices(first, second, r):
    # r counts marked endpoints of the noncentral edge. Its triangle
    # has r + 1 marked vertices. Subtract the edge's x and k now.
    return tuple(
        (e, e.h, z - e.x, ell - e.k)
        for e in LABELS[r]
        for z, ell in TRI[first.h + second.h + e.h - 18 + 3 * (r + 1)]
    )


def rows(a, i):
    # The two endpoint sums of the spoke (centre, i) include the
    # spoke twice. The sum over all spokes already includes it once.
    r = 1 + MARK[i]
    s = a[i]
    th = 45 - 9 * MARK[i] - s.h
    tx = 2 * s.x + s.h + sum(t.x for t in a) - 20 + r
    tk = 2 * s.k + sum(t.k for t in a) + 48 + 18 * r
    cells = [choices(s, a[j], MARK[i] + MARK[j]) for j in VERTICES if j != i]
    if not all(cells):
        return set()
    # Meet in the middle on the exact three residuals.
    order = sorted(range(5), key=lambda j: len(cells[j]), reverse=True)
    b, c, d, e, f = (cells[j] for j in order)
    pairs = defaultdict(set)
    for (p, h, x, k), (q, g, y, ell) in product(b, c):
        pairs[th - h - g, tx - x - y, tk - k - ell].add((p, q))
    result = set()
    buf = [None] * 5
    for (t, h, x, k), (u, g, y, ell), (v, m, z, n) in product(d, e, f):
        key = (h + g + m, x + y + z, k + ell + n)
        for p, q in pairs.get(key, ()):
            for idx, label in zip(order, (p, q, t, u, v)):
                buf[idx] = label
            result.add(tuple(buf))
    return result


def joins(a, options):
    # A row table is indexed by the labels it shares with earlier
    # vertices. Charge every rim edge just once, to its earlier endpoint.
    order = sorted(VERTICES, key=lambda i: len(options[i]))
    tables = []
    for pos, i in enumerate(order):
        table = defaultdict(list)
        for v in options[i]:
            extended = v[:i] + (None,) + v[i:]
            key = tuple(extended[j] for j in order[:pos])
            fresh = [extended[j] for j in order[pos + 1:]]
            table[key].append((extended, sum(e.x for e in fresh), sum(e.k for e in fresh)))
        tables.append(table)

    def visit(pos, x, k):
        rem = (6 - pos) * (5 - pos) // 2
        if abs(x) > 4 * rem or abs(k) > 36 * rem:
            return
        if pos == 6:
            yield tuple(current)
            return
        i = order[pos]
        key = tuple(current[j][i] for j in order[:pos])
        for row, dx, dk in tables[pos].get(key, ()):
            current[i] = row
            yield from visit(pos + 1, x - dx, k - dk)

    current = [None] * 6
    yield from visit(0, 42 - sum(t.x for t in a), -117 - sum(t.k for t in a))


def solve():
    counts = [0, 0, 0]
    for a in stars():
        counts[0] += 1
        # Deleting any one of consecutive equal entries gives the
        # same ordered list of five neighbours within that group.
        cache = {}
        options = []
        for i in VERTICES:
            key = (MARK[i], a[i])
            if key not in cache:
                cache[key] = rows(a, i)
            if not cache[key]:
                break
            options.append(cache[key])
        else:
            counts[1] += 1
            for solution in joins(a, options):
                counts[2] += 1
                edges = [(e, 1 + MARK[i]) for i, e in enumerate(a)]
                edges.extend((solution[i][j], MARK[i] + MARK[j])
                             for i in VERTICES for j in VERTICES if i < j)
                if len(edges) != 21 or any(e.x != 2**r or e.y != 8 // e.x for e, r in edges):
                    raise RuntimeError(("Noncanonical survivor", a, solution))
    print("Spoke profiles with the required sum", counts[0])
    print("Profiles with every row separately feasible", counts[1])
    print("Symmetric assignments with both global sums", counts[2])
    if counts != [2065, 235, 1]:
        raise RuntimeError(("Unexpected counts", counts))
    print("Every surviving edge has x = 2^r and y = 8/x")


if __name__ == "__main__":
    solve()
