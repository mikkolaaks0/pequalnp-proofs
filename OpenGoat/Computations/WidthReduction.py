"""Exact width reduction for six boxes in the order-five plane.

Run python -B WidthReduction.py in the same folder as RowEight.py.
Proof and geometry of the final normalization appear in WidthReduction.md.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
import functools, itertools, math
from RowEight import M, clear, close, rectangles
from AffinePrice import certificate

if not __debug__:
    raise RuntimeError('Enable assertions')


def check_table():
    expected = [sum((1 << j for j in range(30) if ((j // 5 * (r // 5) + j % 5) % 5 == r % 5 if j < 25 else r // 5 == j - 25))) for r in range(25)]
    assert list(M) == expected
    w = [[14 if not m >> j & 1 else -51 for m in M] for j in range(30)]
    for j in range(30):
        for k in range(30):
            assert sum((a * b for a, b in zip(w[j], w[k]))) == 25 + 21125 * (j == k) - 4225 * (j // 5 == k // 5)
check_table()
prof = defaultdict(set)
for u, v in rectangles():
    key = (u.bit_count(), v.bit_count())
    prof[key].add(tuple(sorted(((v >> i & 31).bit_count() for i in range(0, 30, 5)))))
assert len(prof) == 33
# Each entry stores width, height, scaled price, and direction capacities.
den = math.lcm(*range(1, 21))
P = []
for (x, c), p in prof.items():
    b = F(2250, x)
    assert b >= F(75 * (c + 1), 2)
    if b - F(75 * (c + 1), 2) >= 320:
        continue
    cuts = [max((sum(t[6 - k:]) for t in p)) for k in range(1, 7)]
    assert (b * den).denominator == 1
    P.append((c, x, int(b * den), cuts))
P.sort()
assert len(P) == 31



def partitions(total, k=6, cap=20):
    """Decreasing partitions of a total, with an optional part bound."""
    if k == 1:
        if 0 <= total <= cap:
            yield tuple([total])
    else:
        for a in range(min(total, cap), (total + k - 1) // k - 1, -1):
            for t in partitions(total - a, k - 1, a):
                yield ((a,) + t)


def upper(extra):
    """Maximize the sum of squares by filling excesses to five."""
    return 5 * (25 * (extra // 5) + (extra % 5) ** 2) - extra ** 2


def N(S, parts):
    """Upper bound on the squared norm for fixed directional excesses."""
    return 4225 * (5 * (24 + 2 * (S - 24)) - 96 - 8 * (S - 24) + sum((upper(e) for e in parts))) + 25 * S * S
opts = {s: sorted(((N(s, t), t, tuple(itertools.accumulate(t))) for t in partitions(s - 24)), reverse=True) for s in range(34, 38)}


def survivors(extend=True):
    """Reject width profiles that pass with all six weights equal."""
    for C in itertools.combinations_with_replacement(range(len(P)), 6):
        s = sum((P[i][0] for i in C))
        if s < 34 or s > 37:
            continue
        cost = sum((P[i][2] for i in C))
        lim = 1820 * den - cost
        if lim <= 0 or lim * opts[s][0][0] <= 196000 * den * s * s:
            continue
        cuts = [sum((P[i][3][j] for i in C)) - 4 * (j + 1) for j in range(6)]
        for n, t, a in opts[s]:
            if lim * n <= 196000 * den * s * s:
                break
            if extend and any((z > c for z, c in zip(a, cuts))):
                continue
            yield (s, C, cost, n, t, cuts)
            break


def excesses(n):
    vals = []
    for i in partitions(n, 4, 5):
        vals.append(i)
    return vals


def per_column(s, cost, cut):
    """Refine the norm using actual excesses on four clear lines per direction."""
    lim = 1820 * den - cost
    for n, t, a in opts[s]:
        if lim * n <= 196000 * den * s * s:
            break
        if any((z > c for z, c in zip(a, cut))):
            continue
        for cols in itertools.product(*(excesses(e) for e in t)):
            N0 = 25 * s * s + 21125 * sum((sum(((v + 1) ** 2 for v in x)) for x in cols)) - 4225 * sum(((e + 4) ** 2 for e in t))
            if lim * N0 > 196000 * den * s * s:
                yield (N0, cols)


@functools.lru_cache(None)
def inner(C, cols):
    """All possible pairs of mixed product V and square norm W for one box."""
    c, x = P[C][:2]
    S = sum((sum(a) + 4 for a in cols))
    opts = []
    for a in cols:
        n = [b + 1 for b in a]
        f = n.count(6)
        opts.append([set((5 * sum(t) + 30 * f - l * sum(n) for t in itertools.combinations(n[f:], l - f))) if l >= f else set() for l in range(5)])
    results = set()
    for p in prof[x, c]:
        W = 25 * c * c + 21125 * c - 4225 * sum((m * m for m in p))
        for per in set(itertools.permutations(p)):
            Z = {0}
            for h, b in enumerate(per):
                Z = {v + r for r in Z for v in opts[h][b]}
                if not Z:
                    break
            results.update(((25 * S * c + 4225 * v, W) for v in Z))
    return results


def bad(S, cost, U, cols, i):
    """Keep cases where the span of Q and one box might be insufficient."""
    c = P[i][0]
    return [(v, w) for v, w in inner(i, cols) if U * w == v * v or (1820 * den - cost) * (U * w - v * v) > 196000 * den * (S * S * w - 2 * v * S * c + U * c * c)]


def prepass(minimum):
    """Use the identity that the six mixed products add up to U."""
    for S, C, cost, n, t, cuts in survivors():
        if S < minimum:
            continue
        for U, cols in per_column(S, cost, cuts):
            bads = [bad(S, cost, U, cols, i) for i in C]
            if all(bads) and sum((min((v for v, w in b)) for b in bads)) <= U <= sum((max((v for v, w in b)) for b in bads)):
                yield (S, C, cost, U, cols, bads)


def gram_bad(rows, S, cost, U, cols):
    """Return False only when a negative direction has been certified."""
    weights = [S] + [sum(r[:6]) for r in rows]
    e = [sum(x) for x in cols if sum(x)]
    G = [[U]]
    for i, r in enumerate(rows):
        c = weights[i + 1]
        V = 25 * S * c + 4225 * (c + sum(((5 * h - m) * a for m, h, a in zip(r, r[6:], e))))
        w = [V]
        for j, t in enumerate(rows[:i + 1]):
            dot = c if i == j else sum((u * v for u, v in zip(r[6:], t[6:])))
            w.append(25 * c * weights[j + 1] + 4225 * (5 * dot - sum((u * v for u, v in zip(r[:6], t[:6])))))
        G.append(w)
    M = [[(1820 * den - cost) * v - 196000 * den * weights[i] * weights[j] for j, v in enumerate(row)] for i, row in enumerate(G)]
    # Exact fraction-free Schur complements. A zero pivot with a
    # nonzero off-diagonal entry witnesses indefiniteness.
    d = 1
    for k in range(len(M)):
        z = M[k][k]
        if z < 0:
            return False
        if z == 0:
            if any((row[k] for row in M[k + 1:])):
                return False
            continue
        for i in range(k + 1, len(M)):
            for j in range(k + 1, i + 1):
                a = M[i][j] * z - M[i][k] * M[j][k]
                assert a % d == 0
                M[i][j] = a // d
        d = z
    return True


def choices(C, cols, bads, cost, U):
    """Enumerate direction counts and membership of the repeated lines."""
    e = [x[0] for x in cols if sum(x)]
    assert sum(e) == sum(map(sum, cols))
    k = len(e)
    S = 24 + sum(e)
    poss = []
    for i, unfit in zip(C, bads):
        c, x = P[i][:2]
        rows = set()
        for p in prof[x, c]:
            W = 25 * c * c + 21125 * c - 4225 * sum((m * m for m in p))
            for per in set(itertools.permutations(p)):
                for hit in itertools.product(*[range(int(m == 4 or a == 5), 1 + int(m > 0)) for a, m in zip(e, per)]):
                    V = 25 * S * c + 4225 * (c + sum(((5 * h - m) * a for m, h, a in zip(per, hit, e))))
                    if (V, W) in unfit:
                        rows.add(per + hit)
        if not rows:
            return
        poss.append(tuple(sorted(rows)))
    order = sorted(range(6), key=lambda j: (len(poss[j]), C[j]))
    options = [poss[i] for i in order]
    types = [C[i] for i in order]
    target = tuple((4 + sum(a) for a in cols)) + tuple((a + 1 for a in e))
    n = len(target)
    mins = [[sum((min((r[j] for r in opt)) for opt in options[i:])) for j in range(n)] for i in range(7)]
    maxs = [[sum((max((r[j] for r in opt)) for opt in options[i:])) for j in range(n)] for i in range(7)]

    def dfs(i, left, used):
        if i == 6:
            yield (used, tuple((P[i][:2] for i in types)))
            return
        previous = used[-1] if i and types[i] == types[i - 1] else None
        for r0 in options[i]:
            if previous and r0 < previous:
                continue
            if any((x - a < lo or x - a > hi for x, a, lo, hi in zip(left, r0, mins[i + 1], maxs[i + 1]))):
                continue
            if not gram_bad(used + (r0,), S, cost, U, cols):
                continue
            yield from dfs(i + 1, tuple((x - a for x, a in zip(left, r0))), used + (r0,))
    yield from dfs(0, target, ())
end_shapes = {(3, 12), (5, 9), (5, 10), (6, 8), (7, 7), (9, 6)}
c0 = clear(1)
blocks = defaultdict(list)
for u, v in rectangles():
    if u & 1 and (v.bit_count(), u.bit_count()) in end_shapes:
        blocks[v.bit_count(), u.bit_count()].append(v)


@functools.lru_cache(None)
def board(high):
    """Index row-zero rectangles by height, direction sizes and repeated lines."""
    m = sum((1 << j for j in high))
    pool = defaultdict(list)
    for (c, x), ts in blocks.items():
        for v in ts:
            sig = tuple(((v >> 5 * d & 31).bit_count() for d in range(6)))
            hit = tuple((v >> j & 1 for j in high))
            pool[x, sig, hit].append(v & ~m)
    return pool


def materialize(types, rows):
    """Fit normalized actual rectangles to a surviving abstract profile."""
    k = len(rows[0]) - 6
    assert k in (2, 3) and all((t in end_shapes for t in types))
    for rest in itertools.permutations((2, 3, 4, 5)):
        perm = (0, 1) + rest
        inverse = [perm.index(j) for j in range(6)]
        s = [(x, tuple((r[j] for j in inverse)), r[6:]) for (c, x), r in zip(types, rows)]
        for o in range(1, 5) if k == 3 else [None]:
            high = (1, 6) + ((5 * rest[0] + o,) if k == 3 else ())
            layout = board(high)
            options = [layout.get(t) for t in s]
            if not all(options):
                continue
            order = sorted(range(6), key=lambda j: len(options[j]))

            def rec(i, left, blocks):
                if i == 6:
                    assert not left
                    return blocks
                idx = order[i]
                for v in options[idx]:
                    if v & ~left:
                        continue
                    block = v | sum((b << j for j, b in zip(high, rows[idx][6:])))
                    a = rec(i + 1, left ^ v, blocks + [block])
                    if a:
                        return a
            a = rec(0, c0 ^ sum((1 << j for j in high)), [])
            if a:
                return a


def controls():
    # Positive controls for the geometry search with two and three
    # repeated directions. Search may return a different representative.
    pair = [541065286, 67182666, 150997074, 8782018, 528706, 270549570]
    triple = [8405330, 75571202, 151519298, 281282762, 539103234, 518]
    for vs, high, order in [(pair, (1, 6), range(6)),
                             (triple, (1, 6, 23), (0, 1, 4, 2, 3, 5))]:
        assert all(clear(close(v)) == v and close(v) & 1 for v in vs)
        counts = [sum(v >> j & 1 for v in vs) for j in range(30)]
        assert [j for j, n in enumerate(counts) if n > 1] == list(high)
        assert all(bool(n) == bool(c0 >> j & 1) for j, n in enumerate(counts))
        types = [(v.bit_count(), close(v).bit_count()) for v in vs]
        rows = [tuple(((v >> (5*d)) & 31).bit_count() for d in order)
                + tuple(v >> j & 1 for j in high) for v in vs]
        assert materialize(types, rows) is not None

    # A sharp local obstruction at total width 33. Project the distinguished
    # coordinate vector onto the span of exactly the six charge vectors.
    assert sum(v.bit_count() for v in triple) == 33
    q = [[14*v.bit_count() - 65*(v & m).bit_count() for m in M] for v in triple]
    t, d, y = certificate(q, 0)
    assert d > 0 and all(y[j] == sum(w*r[j] for w,r in zip(t,q)) for j in range(25))
    assert all(sum(a*b for a,b in zip(y,r)) == d*r[0] for r in q)
    assert sum(a*a for a in y) == d*y[0]
    cost = sum(F(2250, close(v).bit_count()) for v in triple)
    optimum = cost + 1000*F(y[0], d)
    assert optimum == F(2841701281295, 1566254836) < 1820
    print("Width 33 example and exact local optimum:", optimum)



def verify():
    controls()
    by_size = Counter()
    branches = Counter()
    residual = Counter()
    for S, C, cost, U, cols, bads in prepass(34):
        by_size[S] += 1
        for rows, types in choices(C, cols, bads, cost, U):
            branches[S] += 1
            residual[tuple(sorted(types))] += 1
            assert materialize(types, rows) is None
    assert by_size == {34: 24, 35: 1}
    assert branches == {34: 3646} and len(residual) == 4
    print('After one additional vector:', sorted(by_size.items()))
    print('After the six-vector test:', sorted(branches.items()))
    print('Remaining shape multisets:', len(residual))
    print('Realizable exceptions: 0')


if __name__ == '__main__':
    verify()
