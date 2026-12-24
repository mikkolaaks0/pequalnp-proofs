"""Finite reduction for the six-rectangle hypothesis in 4e5541c4b553.

Run with Python 3.10+ using only the standard library. The output of sixes()
is a sorted sequence of sorted tuples of six column masks. Bit j denotes
column j. Use rows(s) for the corresponding 25-bit row mask. Pass False to
sixes to retain both orders of the normalized pair of distinguished lines.

This part does not check the existential y,k conclusion. It verifies the
finite cases after the elementary reductions explained beside each test.
All constants, masks and inequalities are integers.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

M = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)
K, A, T = 133855722000, 59491432000, 107322543328
ALL_ROWS = (1 << 25) - 1
ALL_COLS = (1 << 30) - 1
FREE = ALL_COLS ^ M[0]
HEAVY = (1 << 1) | (1 << 6)
BASE = FREE & ((1 << 10) - 1)
OUT = FREE ^ BASE
PENT = (5, 10)
LINES = tuple(sum(1 << i for i in range(25) if M[i] >> j & 1)
              for j in range(30))


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def image(mask, p):
    return sum(1 << p[i] for i in indices(mask))


def rows(s):
    r = ALL_ROWS
    for j in indices(s):
        r &= ~LINES[j]
    return r


def cols(r):
    s = ALL_COLS
    for i in indices(r):
        s &= ~M[i]
    return s


def directions(s):
    return tuple(((s >> (5 * d)) & 31).bit_count() for d in range(6))


def choose2(n):
    return n * (n - 1) // 2


def line_map(p):
    check(sorted(p) == list(range(25)) and p[0] == 0)
    q = tuple(LINES.index(image(line, p)) for line in LINES)
    check(sorted(q) == list(range(30)))
    check(all(image(M[i], q) == M[p[i]] for i in range(25)))
    return q


def geometry():
    # Coordinates are x = i % 5 and y = i // 5. The column 5a+b has
    # equation x-ay=b for a<5 and y=b for a=5, all in the field of order 5.
    for i in range(25):
        x, y = i % 5, i // 5
        check(M[i] == sum(1 << (5*a + (x-a*y) % 5) for a in range(5))
              + (1 << (25+y)))
        for k in range(i):
            check((M[i] & M[k]).bit_count() == 1)
    for j, line in enumerate(LINES):
        check(line.bit_count() == 5)
        for k, other in enumerate(LINES):
            # X_j has entry 14 off line j and -51 on it.
            dot = sum((14 - 65*((m >> j) & 1)) * (14 - 65*((m >> k) & 1))
                      for m in M)
            check(dot == 25 + 21125*(j == k) - 4225*(j//5 == k//5))

    # Normalize line 1 and a nonparallel repeated line j to 1 and 6.
    # Both maps preserve row 0. Relabelling the quantified maps in the
    # conclusion amounts to composing them with this incidence bijection.
    for j in indices(FREE & ~31):
        a, b = divmod(j, 5)
        p = []
        for i in range(25):
            x, y = i % 5, i // 5
            z = x - a*y if a < 5 else y
            p.append(x + 5*((x - z*pow(b, -1, 5)) % 5))
        q = line_map(p)
        check((q[1], q[j]) == (1, 6))
    swap = line_map(tuple((i % 5 - i//5) % 5 + 5*((- (i//5)) % 5)
                          for i in range(25)))
    check((swap[1], swap[6]) == (6, 1))
    check(all(swap[swap[j]] == j for j in range(30)))
    return swap


def height_ok(c, h):
    # The union of c lines covers at least 5c - choose2(c) points.
    # Dually, h points touch at least 6h - choose2(h) lines.
    return (1 <= c <= 24 and 1 <= h <= 20 and c*h < 54
            and h <= 25 - 5*c + choose2(c) and c <= 30 - 6*h + choose2(h))


DIMS = tuple((c, h) for c in range(1, 25) for h in range(1, 21)
             if height_ok(c, h))


def multiplicities():
    # Since h <= 20, each term of f is exactly K divided by h.
    # The area gap gives f >= K*w/50. Evaluating with all v equal to 1
    # gives g(0) = 14*w > 0, hence f<T and w<=40.
    check(all(K % h == 0 for h in range(1, 21)) and K % 50 == 0)
    check(max(c*h for c, h in DIMS) == 50 and (50*T-1)//K == 40)
    check({d for d in DIMS if d[0]*d[1] == 50} == {PENT, (10, 5)})
    # For each of the 24 free lines, let e_j be multiplicity minus 1.
    # These are 0..3, at least one is 3, and their sum is w-24.
    # The squared norm is 25w^2 + 21125 sum_j (1+e_j)^2
    # minus 4225 sum_d (4+sum_{j in d} e_j)^2 by the dot products.
    for w in range(30, 41):
        for threes in range(1, (w-24)//3 + 1):
            for twos in range((w-24-3*threes)//2 + 1):
                ones = w - 24 - 3*threes - 2*twos
                e = (3,)*threes + (2,)*twos + (1,)*ones
                # Drop the negative products from parallel excesses.
                upper = 25*w*w + 101400 + 8450*(w-24) + 16900*sum(t*t for t in e)
                if (T-K*w//50)*upper > A*(14*w)**2:
                    yield w, e, upper


def direction_limit(c, h):
    # d parallel lines in a block remove choose2(d) possible pair
    # intersections from the elementary line-union bound.
    return max(d for d in range(min(c, 4)+1)
               if h <= 25-5*d and h <= 25-5*c+choose2(c)-choose2(d))


def shapes(w, S):
    # S is the exact all-ones squared norm for this multiplicity pattern.
    # At least three entries have area 50. The lower bound on the others
    # is also used to discard any dimension which already costs too much.
    dims = [(c, h) for c, h in DIMS if
            (T - K//h - K*(w-c)//50)*S > A*(14*w)**2]
    result = set()
    for prefix in combinations_with_replacement((PENT, (10, 5)), 3):
        for tail in combinations_with_replacement(dims, 3):
            u = tuple(sorted(prefix + tail))
            if sum(c for c, h in u) != w:
                continue
            f = sum(K//h for c, h in u)
            if (T-f)*S > A*(14*w)**2:
                result.add((u, f))
    return sorted(result)


def cases():
    patterns = list(multiplicities())
    check({(w, e) for w, e, _ in patterns} == {
        (30, (3, 3)), (30, (3, 2, 1)), (31, (3, 3, 1)),
        (31, (3, 2, 2)), (32, (3, 3, 2))})
    for w, e, upper in patterns:
        # Assign names to the directions in order of first occurrence.
        for ds in product(range(len(e)), repeat=len(e)):
            if any(d > 1+max(ds[:i], default=-1) for i, d in enumerate(ds)):
                continue
            penalty = sum(e[i]*e[j] for i, j in combinations(range(len(e)), 2)
                          if ds[i] == ds[j])
            S = upper - 8450*penalty
            if (T - K*w//50)*S <= A*(14*w)**2:
                continue
            need = max(4 + sum(x for x, d in zip(e, ds) if d == j) for j in ds)
            for u, f in shapes(w, S):
                if sum(direction_limit(c, h) for c, h in u) >= need:
                    yield w, e, ds, S, u, f


@lru_cache(None)
def picks(pool, n):
    if n < 0 or n > pool.bit_count():
        return ()
    return tuple(sum(1 << j for j in sub) for sub in combinations(indices(pool), n))


@lru_cache(None)
def blocks(c, h, a, b):
    # Of c chosen lines, b are in the first two directions, a of them
    # are precisely the distinguished lines. The rows are then forced.
    out = []
    for x, y, z in product(picks(HEAVY, a), picks(BASE ^ HEAVY, b-a),
                           picks(OUT, c-b)):
        s = x | y | z
        r = rows(s)
        if r.bit_count() == h and cols(r) == s:
            out.append(s)
    return tuple(sorted(out))


@lru_cache(None)
def vector(s):
    return tuple(14*s.bit_count() - 65*(m & s).bit_count() for m in M)


def direct(u, v):
    # Independent evaluation of the quadratic expression from the statement.
    g = [sum(a*b for a, b in zip(v, col)) for col in zip(*map(vector, u))]
    return g[0], sum(x*x for x in g)


def two_by_two(w, S, f, c, D, E):
    # The hypothesis implies positive semidefiniteness on the span of
    # the total G and each block X. If X occurs more than once, assigning
    # rational coefficients equally among repetitions and clearing their
    # denominators realizes every integer combination up to scaling.
    # D = <G,X>, E >= ||X||^2. The zero vector automatically gives 0.
    t = T-f
    top = t*S - A*(14*w)**2
    check(top > 0)
    return top*(t*E - A*(14*c)**2) >= (t*D - 196*A*w*c)**2


def reject_small_shape(w, e, S, u, f):
    # For any block with c lines and counts d_i by direction, write
    # a_j=1 if it uses excess line j and 0 otherwise. Its dot product
    # with G is 25cw + 4225(c + 5 sum_j a_j e_j - sum_j d_dir(j) e_j).
    if w == 30:
        check(e == (3, 2, 1) and u.count(PENT) == 5)
        # A pentagon has distinct directions. Its dot product belongs to
        # this finite arithmetic progression, but none passes the minor.
        check(all(not two_by_two(w, S, f, 5, 125*w + 21125 + 4225*m, 85125)
                  for m in range(-sum(e), 5*sum(e)+1)))
        return

    # Eight occurrences of two heavy lines in six blocks force at least
    # two blocks containing both. At most one has width greater than 5.
    check(e[:2] == (3, 3) and len(e) == 3)
    check(sum(c > 5 for c, h in u) <= 1)
    for c, h in set(u):
        if c > 5:
            continue
        check(h >= 9)
        # Each direction used after its first line consumes at least
        # one parallel pair. Each such pair costs at most 3 in the sum.
        excess = 25-h-5*c+choose2(c)
        D_min = 25*c*w + 4225*(c + 30 - sum(e) - 3*excess)
        E_max = 25*c*c + 16900*c
        # Test 2G - X, where X is a block containing both heavy lines.
        check(2*w > c and (T-f)*(4*S-4*D_min+E_max) <= A*(14*(2*w-c))**2)


def exceptional_31(w, e, S, u, f):
    check(w == 31 and e == (3, 3, 1) and S == 505675)
    check(u.count(PENT) == 5 and (6, 8) in u)
    # Both heavy directions have 7 occurrences. The five pentagons
    # contain one each, the 6-by-8 block C must contain two each.
    check(direction_limit(*PENT) == 1 and direction_limit(6, 8) == 2)

    # At least one pentagon contains both heavy lines. If two pentagons
    # P,Q did, they would share at least four directions and exactly
    # 2+r lines, where r is 1 iff they also share the third excess line.
    # Test 2G - P - Q. This also covers any larger number of such blocks.
    for r in (0, 1):
        D_min = 2*(125*w + 4225*(5 + 30 + 5*r - sum(e)))
        E_max = 2*85125 + 2*(625 + 21125*(2+r) - 4225*4)
        check((T-f)*(4*S - 4*D_min + E_max) <= A*(14*(2*w-10))**2)

    # Thus C and exactly one pentagon P contain both. The four others
    # contain one heavy line each and use the four as yet unused lines
    # of BASE, one each, in the opposite direction to their heavy line.
    specials = blocks(6, 8, 2, 4)
    doubles = blocks(5, 10, 2, 2)
    singles = blocks(5, 10, 1, 2)
    check((len(specials), len(doubles), len(singles)) == (8, 10, 60))
    tests = [tuple(2 if i == 1 else 4 + (i in pair) for i in range(6))
             for pair in combinations(range(2, 6), 2)]

    def complete(path, groups, used, repeated):
        if not groups:
            if used == OUT and repeated:
                yield path
            return
        for s in groups[0]:
            extra = s & used
            if extra and (repeated or extra.bit_count() > 1):
                continue
            yield from complete(path + (s,), groups[1:], used | (s & OUT),
                                repeated | extra)

    count = worst = 0
    for C in specials:
        leftover = list(indices(BASE & ~C))
        check(len(leftover) == 4)
        groups = [doubles] + [tuple(s for s in singles if s >> j & 1)
                              for j in leftover]
        check(all(len(group) == 10 for group in groups))
        for path in complete((C,), groups, C & OUT, 0):
            count += 1
            check(len(set(path)) == 6)
            values = [direct(path, v) for v in tests]
            check(all(g0 == 1736 for g0, norm in values))
            best = min(norm for g0, norm in values)
            check(0 < best and (T-f)*best <= A*1736**2)
            worst = max(worst, best)
    check((count, worst) == (28, 7566900))


def square_min(total, slots):
    # For fixed sum the sum of squares is least for balanced counts.
    q, r = divmod(total, slots)
    return (slots-r)*q*q + r*(q+1)**2


def profiles(c, h, f):
    # For the two distinguished lines let a count the lines themselves
    # and b count all lines of their two directions. Thus sum a=8,
    # sum b=14. The other four directions receive c-b lines.
    for a in range(min(c, 2)+1):
        for b in range(a, min(c, 6+a)+1):
            n = square_min(b, 2) + square_min(c-b, 4)
            # At least (n-c)/2 parallel pairs. Also the first two
            # directions alone leave at most this many grid points.
            if n-c > 2*(25-h-5*c+choose2(c)):
                continue
            if (5-b//2)*(5-(b+1)//2) < h:
                continue
            E = 25*c*c + 21125*c - 4225*n
            D = 4975*c + 12675*(5*a-b)
            if two_by_two(30, 478800, f, c, D, E):
                yield a, b


def profile_lists(u, f):
    choices = [tuple(profiles(c, h, f)) for c, h in u]

    def step(i, a, b, start, path):
        if i == 6:
            if a == b == 0:
                yield path
            return
        for k in range(start, len(choices[i])):
            x, y = choices[i][k]
            if 0 <= a-x <= 2*(5-i) and 0 <= b-y <= 8*(5-i):
                first = k if i < 5 and u[i+1] == u[i] else 0
                yield from step(i+1, a-x, b-y, first, path + (u[i]+(x, y),))

    yield from step(0, 8, 14, 0, ())


def covers(profile):
    # Put the most constrained block first. Equal profiles are taken
    # in nondecreasing order with repetitions permitted. Every one of
    # the 22 other lines must occur exactly once.
    order = sorted(profile, key=lambda x: (len(blocks(*x)), x))
    ordinary = FREE ^ HEAVY

    def step(i, need1, need6, free, path):
        if i == 6:
            if not (need1 or need6 or free):
                yield tuple(sorted(path))
            return
        low = path[-1] if i and order[i] == order[i-1] else 0
        for s in blocks(*order[i]):
            if s < low or (s & ordinary & ~free):
                continue
            n1 = need1 - ((s >> 1) & 1)
            n6 = need6 - ((s >> 6) & 1)
            if 0 <= n1 <= 5-i and 0 <= n6 <= 5-i:
                yield from step(i+1, n1, n6, free & ~s, path + (s,))

    yield from step(0, 4, 4, ordinary, ())


def nonpositive_vector(B):
    # None certifies positive definiteness by Schur complements.
    # Otherwise return a concrete nonzero integer vector with value <= 0.
    # With a positive pivot a, the integer Schur matrix is a*C - b*b^T.
    if not B:
        return None
    a = B[0][0]
    if a <= 0:
        return (1,) + (0,)*(len(B)-1)
    b = B[0][1:]
    z = nonpositive_vector([[a*x - row[0]*t for x, t in zip(row[1:], b)]
                            for row in B[1:]])
    if z is None:
        return None
    v = (-sum(x*y for x, y in zip(b, z)),) + tuple(a*y for y in z)
    d = gcd(*v)
    return tuple(x//d for x in v)


def admissible(u, f):
    # Evaluate the 6-by-6 form directly from M rather than relying
    # on the coordinate reduction for the final test.
    X = [vector(s) for s in u]
    B = [[(T-f)*sum(p*q for p, q in zip(x, y)) - A*x[0]*y[0]
          for y in X] for x in X]
    v = nonpositive_vector(B)
    if v is None:
        return True
    # Equal blocks must be assigned equal coefficients. Average any
    # repeated slots, then clear the denominators. A zero norm alone
    # cannot exclude a case, so explicitly require positive norm.
    counts = Counter(u)
    scale = lcm(*counts.values())
    sums = Counter()
    for s, t in zip(u, v):
        sums[s] += t
    weights = tuple(scale*sums[s]//counts[s] for s in u)
    g0, norm = direct(u, weights)
    check(norm > 0 and (T-f)*norm <= A*g0*g0, u, weights)
    return False


def verify_six(path, shape, f):
    check(len(path) == 6)
    dims = []
    for s in path:
        r = rows(s)
        check(s and r & 1 and cols(r) == s)
        dims.append((s.bit_count(), r.bit_count()))
    check(sorted(dims) == list(shape) and sum(K//h for c, h in dims) == f)
    for j in range(30):
        check(sum((s >> j) & 1 for s in path) ==
              (4 if HEAVY >> j & 1 else (FREE >> j) & 1))


def swapped(path, swap):
    return tuple(sorted(image(s, swap) for s in path))


@lru_cache(maxsize=1)
def reduce_all():
    swap = geometry()
    raw, accepted = set(), set()
    shape_count = profile_count = 0
    for w, e, ds, S, u, f in cases():
        check(len(set(ds)) == len(ds))
        if w == 31 and u.count(PENT) == 5:
            exceptional_31(w, e, S, u, f)
        elif e != (3, 3):
            reject_small_shape(w, e, S, u, f)
        else:
            check(w == 30 and S == 478800)
            shape_count += 1
            for profile in profile_lists(u, f):
                profile_count += 1
                for path in covers(profile):
                    check(path not in raw)
                    raw.add(path)
                    verify_six(path, u, f)
                    if admissible(path, f):
                        accepted.add(path)

    canonical = set()
    for path in accepted:
        other = swapped(path, swap)
        check(other in accepted and other != path)
        canonical.add(min(path, other))
    stats = (shape_count, profile_count, len(raw), len(accepted), len(canonical))
    return tuple(sorted(accepted)), tuple(sorted(canonical)), stats


def sixes(canonical=True):
    """Yield the 704 normalized tuples, or all 1408 with canonical=False."""
    accepted, smaller, stats = reduce_all()
    check(stats == (26, 35, 4078, 1408, 704), stats)
    yield from smaller if canonical else accepted


if __name__ == "__main__":
    summary = Counter()
    for path in sixes():
        dimensions = [(s.bit_count(), rows(s).bit_count()) for s in path]
        summary[tuple(sorted(d for d in dimensions if d != PENT))] += 1
    print("Shapes, profiles, covers, admissible, canonical", reduce_all()[2])
    print("Counts by dimensions (width, height) omitting (5, 10)")
    for shape, count in sorted(summary.items()):
        print(shape, count)
