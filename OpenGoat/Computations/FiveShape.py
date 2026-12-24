"""Exact finite reduction for the five-rectangle premise in 9990f0183f22.

Requires Python 3.10+ and the accompanying SixShape.py. Run with
python -B FiveShape.py or iterate over fives(). The latter yields
sorted tuples of five 30-bit column masks. For each mask s, rows(s) is
its 25-bit row mask. Width is the number of columns and height the number
of rows. The separate weight check must use 7*k for this statement.

Every operation below uses integers. Only the abstract incidence structure
and the premises on u are checked here. No certificate for y,k is assumed.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

from SixShape import (
    M, K, A, T, DIMS, PENT, BASE, FREE, HEAVY, OUT,
    admissible, check, choose2, cols, geometry, picks, rows, square_min,
    two_by_two,
)


def patterns():
    # The 24 lines off point 0 have multiplicities 1+e_j. We have
    # 0 <= e_j <= 3, e_1 = 3 and sum e_j = w-24 in {4,5}. Up to
    # permutation of the other positive excesses the list is forced.
    for e in ((3, 1), (3, 2), (3, 1, 1)):
        w = 24 + sum(e)
        # Direction names are introduced in order of first appearance.
        for ds in product(range(len(e)), repeat=len(e)):
            if any(d > 1+max(ds[:i], default=-1) for i, d in enumerate(ds)):
                continue
            # X_j has entry 14 off line j, -51 on j. Its inner products
            # are checked in geometry(). For G = sum_j (1+e_j) X_j,
            # S = 25w^2 + 21125 sum_j (1+e_j)^2
            #     - 4225 sum_d (4+sum_{j in d}e_j)^2.
            same = sum(e[i]*e[j] for i, j in combinations(range(len(e)), 2)
                       if ds[i] == ds[j])
            S = (25*w*w + 101400 + 8450*(w-24)
                 + 16900*sum(x*x for x in e) - 8450*same)
            yield w, e, ds, S


def shape_cases():
    # One row excludes six lines, one line excludes five rows. The union
    # of c lines covers at least 5c - choose2(c) points, and h points
    # touch at least 6h - choose2(h) lines. These are the bounds in DIMS.
    # In particular the area is <= 50. All h divide K, so f >= K*w/50.
    check(all(K % h == 0 for h in range(1, 21)) and K % 50 == 0)
    check(max(c*h for c, h in DIMS) == 50)
    check({d for d in DIMS if d[0]*d[1] == 50} == {PENT, (10, 5)})
    for w, e, ds, S in patterns():
        # The all-ones vector gives g(0) = 14w. Exclude individual
        # dimensions that cost too much even at the other blocks' lower
        # bound. Exactly one block has area 50 and none has height 6.
        dims = [(c, h) for c, h in DIMS
                if h != 6 and c*h < 50
                and (T - K//h - K*(w-c)//50)*S > A*(14*w)**2]
        for special in (PENT, (10, 5)):
            for others in combinations_with_replacement(dims, 4):
                shape = tuple(sorted((special,) + others))
                if sum(c for c, h in shape) != w:
                    continue
                f = sum(K//h for c, h in shape)
                if (T-f)*S > A*(14*w)**2:
                    # Only two repeated lines in different directions
                    # survive. Their multiplicities differ, so use the
                    # fixed order 1,6 without identifying their interchange.
                    check(e == (3, w-27) and ds == (0, 1))
                    yield w, e, S, shape, f


def options(c, h, w, e, S, f):
    # p and q encode membership of lines 1 and 6. a and b count
    # all selected lines of their respective directions.
    for p, q in product((0, 1), repeat=2):
        for a in range(p, min(c, 3+p)+1):
            for b in range(q, min(c-a, 3+q)+1):
                # The two directions alone leave (5-a)(5-b) points.
                if (5-a)*(5-b) < h:
                    continue
                # If d_i counts selected lines by direction, then
                # sum d_i^2 >= n by balancing the remaining slots.
                # The number of parallel pairs is (sum d_i^2-c)/2.
                n = a*a + b*b + square_min(c-a-b, 4)
                if n-c > 2*(25-h-5*c+choose2(c)):
                    continue
                # E bounds ||X||^2 from above for this block, and
                # D = <G,X>. The quadratic premise implies a nonnegative
                # minor on G,X. Averaging coefficients on repeated
                # masks and clearing denominators preserves that test.
                E = 25*c*c + 21125*c - 4225*n
                D = 25*c*w + 4225*(c + (5*p-a)*e[0] + (5*q-b)*e[1])
                if two_by_two(w, S, f, c, D, E):
                    yield p, q, a, b


def profiles(w, e, S, shape, f):
    choices = [tuple(options(c, h, w, e, S, f)) for c, h in shape]
    goal = (1+e[0], 1+e[1], 4+e[0], 4+e[1])

    def step(i, need, first, path):
        if i == 5:
            if not any(need):
                yield path
            return
        for k in range(first, len(choices[i])):
            z = choices[i][k]
            left = tuple(x-y for x, y in zip(need, z))
            if any(x < 0 or x > limit*(4-i)
                   for x, limit in zip(left, (1, 1, 4, 4))):
                continue
            start = k if i < 4 and shape[i] == shape[i+1] else 0
            yield from step(i+1, left, start, path + (shape[i]+z,))

    yield from step(0, goal, 0, ())


@lru_cache(None)
def masks(c, h, p, q, a, b):
    # The first two directions have three ordinary lines apiece, and
    # the remaining four directions have sixteen in total. The chosen
    # columns both force the rows and must equal their common free lines.
    pool0 = BASE & 31 & ~HEAVY
    pool1 = BASE & ~31 & ~HEAVY
    result = []
    for x, y, z in product(picks(pool0, a-p), picks(pool1, b-q),
                           picks(OUT, c-a-b)):
        s = (p << 1) | (q << 6) | x | y | z
        r = rows(s)
        if r.bit_count() == h and cols(r) == s:
            result.append(s)
    return tuple(sorted(result))


def covers(profile):
    # The 22 ordinary lines must each occur exactly once. Split into
    # a triple and a pair, and match their complementary ordinary masks.
    # Equal profiles can be enumerated in nondecreasing mask order since
    # the premises and the conclusion are invariant under reordering u.
    order = sorted(profile, key=lambda x: (len(masks(*x)), x))
    pool = [masks(*x) for x in order]
    if not all(pool):
        return
    same = [False] + [x == y for x, y in zip(order, order[1:])]
    ordinary = FREE ^ HEAVY
    pairs = {}
    for u in pool[3]:
        a = u & ordinary
        for v in pool[4]:
            if (same[4] and u > v) or a & v:
                continue
            missing = ordinary & ~(u | v)
            pairs.setdefault(missing, []).append((u, v))
    for x in pool[0]:
        a = x & ordinary
        for y in pool[1]:
            if (same[1] and x > y) or a & y:
                continue
            b = a | (y & ordinary)
            for z in pool[2]:
                if (same[2] and y > z) or b & z:
                    continue
                for u, v in pairs.get(b | (z & ordinary), ()):
                    if not same[3] or z <= u:
                        yield tuple(sorted((x, y, z, u, v)))


@lru_cache(None)
def dimension(s):
    r = rows(s)
    check(s and r & 1 and cols(r) == s and r.bit_count() != 6)
    return s.bit_count(), r.bit_count()


@lru_cache(maxsize=1)
def reduce_five():
    # geometry() verifies every incidence and the maps fixing 0 and
    # sending the ordered repeated lines to 1,6. Transport of a weight
    # certificate uses the inverse relabelling of its cells. Composing
    # the two quantified permutations with the relabelling preserves
    # the family of tested images of A and B.
    geometry()
    accepted = []
    stats = Counter()
    for w, e, S, shape, f in shape_cases():
        stats["shapes"] += 1
        for profile in profiles(w, e, S, shape, f):
            stats["profiles"] += 1
            for path in covers(profile):
                stats["covers"] += 1
                # SixShape.admissible works for any tuple length. It
                # uses the original 25-entry vectors and integer Schur
                # complements to certify positive definiteness or give
                # an integer witness of failure with strictly positive
                # norm, which it verifies directly from the incidence.
                if admissible(path, f):
                    check(sorted(map(dimension, path)) == list(shape))
                    check(sum((s >> 1) & 1 for s in path) == 1+e[0])
                    check(sum((s >> 6) & 1 for s in path) == 1+e[1])
                    used = 0
                    for s in path:
                        check(not (used & s & ~HEAVY))
                        used |= s
                    check(used == FREE)
                    accepted.append(path)
                    stats[w] += 1
    check(len(accepted) == len(set(accepted)))
    totals = (stats["shapes"], stats["profiles"], stats["covers"],
              stats[28], stats[29])
    return tuple(sorted(accepted)), totals


def fives():
    """Yield every admissible normalized five-tuple in lexicographic order."""
    paths, totals = reduce_five()
    check(totals == (11, 984, 107062, 8046, 17435), totals)
    yield from paths


if __name__ == "__main__":
    summary = Counter()
    for path in fives():
        shape = tuple(sorted(map(dimension, path)))
        summary[sum(c for c, h in shape), shape] += 1
    print("Shapes, profiles, covers, w=28, w=29", reduce_five()[1])
    print("Total normalized cases", sum(summary.values()))
    print("Counts by width sum and dimensions (width, height)")
    for (w, shape), count in sorted(summary.items()):
        print(w, shape, count)
