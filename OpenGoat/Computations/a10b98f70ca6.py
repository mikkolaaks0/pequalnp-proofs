"""An exhaustive necessary-condition test for OpenGoat a10b98f70ca6.

Run with Python 3.10 or later. No third-party modules are required.
Write H=x+y, K=2^m/x - 2^(7-m)/y on a set of size m.
The empty set has (x,y)=(1,-1), so H=0 and K=129.

The two key simplifications are symmetry at one chosen vertex and
meet-in-the-middle elimination of five third vertices. Different edges
may choose their triangles independently here, a relaxation of the task.
Thus an empty list of survivors suffices for the stated contradiction.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, product
from math import factorial, prod
from typing import NamedTuple


class Label(NamedTuple):
    x: int
    y: int
    h: int
    k: int


def divs(n):
    return [d for d in range(-n, n + 1) if d and n % d == 0]


def labels(m, allowed):
    u, v = 2 ** m, 2 ** (7 - m)
    return tuple(Label(x, y, x + y, u // x - v // y)
                 for x, y in product(divs(u), divs(v)) if allowed(x, y))


# Each singleton height is a multiple of nine, each pair height is
# divisible by three. The required triangle sum is then divisible by three.
S = labels(1, lambda x, y: x in (1, -2) and (4*x + y - 3) % 9 == 0)
E = labels(2, lambda x, y: (7*x + y - 6) % 9 == 0)
T = labels(3, lambda x, y: (x + y) % 3 == 0)
if (len(S), len(E), len(T)) != (5, 12, 40):
    raise ValueError("unexpected label counts")
TRI = defaultdict(list)
for t in T:
    TRI[t.h].append(t)


def total(row):
    return sum(t.x for t in row), sum(t.h for t in row), sum(t.k for t in row)


def goal(a):
    # Summing the seven row equations gives 2*P(H)=10*S(H).
    x, h, k = total(a)
    return 3*x + h - 6, 5*h, 3*k - 774


def pair_sums():
    # Key by x,H and store the possible K in a bit set with offset 800.
    # After at most 21 steps this index is >= 800 - 21*30 > 0.
    state = {(0, 0): 1 << 800}
    keep = {}
    for length in range(1, 22):
        new = defaultdict(int)
        for (x, h), bits in state.items():
            for e in E:
                new[x + e.x, h + e.h] |= bits << e.k if e.k >= 0 else bits >> -e.k
        state = new
        if length in (15, 21):
            keep[length] = state
    return keep


SUMS = pair_sums()


def possible(n, x, h, k):
    return k >= -800 and ((SUMS[n].get((x, h), 0) >> (800 + k)) & 1)


STARS = defaultdict(list)
for row in combinations_with_replacement(E, 6):
    x, h, k = total(row)
    STARS[h].append((row, x, k))


def centres(a):
    # At a centre o the labels on the six spokes must sum to
    # 3*H(o)+S(H). The fifteen remaining edges must realize the residual.
    px, ph, pk = goal(a)
    sh = sum(t.h for t in a)
    for o in sorted(set(a), key=lambda t: (t.x < 0, t.y)):
        rest = list(a)
        rest.remove(o)
        h = 3*o.h + sh
        rows = [s for s, x, k in STARS[h] if possible(15, px-x, ph-h, pk-k)]
        sizes = tuple(len(list(g)) for _, g in groupby(rest))
        cost = len(rows)*factorial(6) // prod(map(factorial, sizes))
        yield cost, (o, *rest), sizes, rows


def distribute(row, sizes):
    # Only neighbours with an identical singleton label are interchangeable.
    if len(sizes) == 1:
        yield row
        return
    for part in sorted(set(combinations(row, sizes[0]))):
        rest = list(row)
        for e in part:
            rest.remove(e)
        for tail in distribute(tuple(rest), sizes[1:]):
            yield part + tail


@lru_cache(maxsize=None)
def menu(base):
    # For a spoke i and a second spoke j, e is the edge joining i to j.
    # The triangle height is base + H(e). Keep the label of e for joining.
    return tuple((e.h, t.x-e.x, t.k-e.k, e)
                 for e in E for t in TRI[base + e.h])


def row_problem(a, s, i):
    o, v, p = a[0], a[i+1], s[i]
    sx, sh, sk = total(a)
    rx, _, rk = total(s)
    target = (3*v.h + sh - p.h,
              2*p.x + rx - 2*(o.x + v.x) - sx + 3 + p.h - o.h - v.h,
              2*p.k + rk - 2*(o.k + v.k) - sk + 387)
    choices = {j: p.h + s[j].h - o.h - v.h - a[j+1].h for j in range(6) if j != i}
    return target, choices


@lru_cache(maxsize=16384)
def projected(bases):
    # Collisions can keep an impossible row but cannot discard a valid one.
    sets = [{7*h + 149*x - 337*k for h, x, k, _ in menu(b)} for b in bases]
    if not all(sets):
        return 0, 0
    bits, origin = 1, 0
    for values in sorted(sets, key=len, reverse=True):
        low = min(values)
        origin += low
        next_bits = 0
        for value in values:
            next_bits |= bits << (value-low)
        bits = next_bits
    return bits, origin


def quick(problem):
    (h, x, k), choices = problem
    bits, origin = projected(tuple(sorted(choices.values())))
    target = 7*h + 149*x - 337*k - origin
    return target >= 0 and ((bits >> target) & 1)


def solve_row(problem):
    (th, tx, tk), choices = problem
    options = {j: menu(v) for j, v in choices.items()}
    p, q, r, s, t = sorted(choices, key=lambda j: len(options[j]), reverse=True)
    pairs = defaultdict(list)
    for (h, x, k, a), (f, y, l, b) in product(options[p], options[q]):
        pairs[th-h-f, tx-x-y, tk-k-l].append((a, b))
    rows = set()
    for (h, x, k, c), (f, y, l, d), (g, z, m, e) in product(options[r], options[s], options[t]):
        for a, b in pairs.get((h+f+g, x+y+z, k+l+m), ()):
            row = [None]*6
            row[p], row[q], row[r], row[s], row[t] = a, b, c, d, e
            rows.add(tuple(row))
    return rows


def joins(a, s, rows):
    # A rim edge must have the same label at both ends. At each step
    # index by edges to earlier vertices, and charge only edges to later ones.
    order = sorted(range(6), key=lambda i: len(rows[i]))
    tables, current = [], [None]*6
    for pos, i in enumerate(order):
        table = defaultdict(list)
        for row in rows[i]:
            key = tuple(row[j] for j in order[:pos])
            x, _, k = total([row[j] for j in order[pos+1:]])
            table[key].append((row, x, k))
        tables.append(table)

    def visit(pos, x, k):
        rem = (6-pos)*(5-pos)//2
        if abs(x) > 4*rem or not -30*rem <= k <= 36*rem:
            return
        if pos == 6:
            yield tuple(current)
            return
        i = order[pos]
        key = tuple(current[j][i] for j in order[:pos])
        for row, dx, dk in tables[pos].get(key, ()):
            current[i] = row
            yield from visit(pos+1, x-dx, k-dk)

    px, _, pk = goal(a)
    x, _, k = total(s)
    yield from visit(0, px-x, pk-k)


@lru_cache(maxsize=8192)
def five(heights):
    values = {(0, 0)}
    for h in heights:
        values = {(x+t.x, k+t.k) for x, k in values for t in TRI[h]}
    return values


def other_edges(a, s, rim):
    # Recheck the two triangle sums at every one of the fifteen rim edges.
    vertices = range(7)
    sx, _, sk = total(a)

    def edge(i, j):
        if i == 0:
            return s[j-1]
        if j == 0:
            return s[i-1]
        return rim[i-1][j-1]

    rx = [sum(edge(i, j).x for j in vertices if i != j) for i in vertices]
    rk = [sum(edge(i, j).k for j in vertices if i != j) for i in vertices]
    for i, j in combinations(range(1, 7), 2):
        e = edge(i, j)
        base = e.h - a[i].h - a[j].h
        heights = tuple(sorted(base + edge(i, l).h + edge(j, l).h - a[l].h
                               for l in vertices if l != i and l != j))
        tx = e.x + rx[i] + rx[j] - 2*(a[i].x + a[j].x) - sx + 3 + base
        tk = e.k + rk[i] + rk[j] - 2*(a[i].k + a[j].k) - sk + 387
        if (tx, tk) not in five(heights):
            return False
    return True


def solve():
    counts = [0]*7
    for chosen in combinations_with_replacement(S, 7):
        counts[0] += 1
        if not possible(21, *goal(chosen)):
            continue
        counts[1] += 1
        _, a, sizes, candidates = min(centres(chosen), key=lambda v: v[0])
        for row in candidates:
            for s in distribute(row, sizes):
                counts[2] += 1
                problems = [row_problem(a, s, i) for i in range(6)]
                if not all(map(quick, problems)):
                    continue
                counts[3] += 1
                rows = [None]*6
                order = sorted(range(6), key=lambda i: prod(
                    len(menu(v)) for v in problems[i][1].values()))
                for i in order:
                    rows[i] = solve_row(problems[i])
                    if not rows[i]:
                        break
                else:
                    counts[4] += 1
                    for rim in joins(a, s, rows):
                        counts[5] += 1
                        if other_edges(a, s, rim):
                            counts[6] += 1
                            raise RuntimeError(("Unresolved assignment", a, s, rim))
    print("Singleton multisets and those passing the three pair totals", *counts[:2])
    print("Spoke lists before testing, after projection and after exact rows", *counts[2:5])
    print("Symmetric assignments before and after the other edge tests", *counts[5:])
    if counts != [330, 31, 21472, 641, 541, 3699, 0]:
        raise RuntimeError(("Unexpected counts", counts))


if __name__ == "__main__":
    solve()
