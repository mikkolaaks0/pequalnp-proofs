"""Exact minimum loss for seven labelled rectangles (OpenGoat 83142a310656).

Run with python -I -B SevenOvals.py. No external dependencies or input data.
The formal statement names six point by nine line rectangles in the
nonincidence table M. Rectangles can repeat in the labelled family.
For each point and column, count visits after the first. At each point
waive the largest of the thirty counts. The minimum sum of the remaining
counts is 11. The search below checks a combinatorial lower bound and
classifies every example attaining it up to affine equivalence. There
are 6,000 unordered families, each with seven different rectangles.
This is a standalone computation.
"""

from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
POINTS = range(25)
LINES = range(30)
ALL = (1 << 30) - 1


def mask(indices):
    return sum(1 << i for i in indices)


def catalog():
    """Find every valid 6 by 9 rectangle, with no maximality assumption."""
    found = []
    for group in combinations(POINTS, 6):
        cols = ALL ^ reduce(or_, (M[i] for i in group))
        if cols.bit_count() >= 9:
            assert cols.bit_count() == 9
            found.append((mask(group), cols))
    assert len(found) == 1000
    return found


def transitive(ovals):
    """Check that the incidence-preserving maps cover every flag (A, p in A)."""
    lines = {mask(i for i in POINTS if M[i] >> j & 1) for j in LINES}
    assert len(lines) == 30
    flags = {(rows, i) for rows, _ in ovals for i in POINTS if rows >> i & 1}
    base = [i for i in POINTS if ovals[0][0] >> i & 1]
    assert 0 in base
    group = []
    line_points = [[i for i in POINTS if m >> i & 1] for m in lines]
    for a, b, c, d in product(range(5), repeat=4):
        if (a*d - b*c) % 5 == 0:
            continue
        for e, f in product(range(5), repeat=2):
            permutation = [
                ((a*(i%5) + b*(i//5) + e) % 5)
                + 5*((c*(i%5) + d*(i//5) + f) % 5) for i in POINTS
            ]
            assert len(set(permutation)) == 25
            assert {mask(permutation[i] for i in s) for s in line_points} == lines
            group.append(permutation)
            flags.discard((mask(permutation[i] for i in base), permutation[0]))
    assert len(group) == 12000 and not flags
    return group


def loss(lines):
    extra = [max(0, sum(m >> j & 1 for m in lines) - 1) for j in LINES]
    return sum(extra) - max(extra)


def penalty(cols, other):
    common = (cols & other).bit_count()
    return (common >= 3) - (common <= 1)


def point_inequality(ovals):
    """At a point of degree d, loss >= d - 1 + sum of pair penalties."""
    assert all(x.bit_count() == 6 for x in M)
    # At most 24 columns are available. At most d-1 extra visits are
    # discounted. The point contributes at least 9d - 24 - (d-1).
    for d in range(4, 8):
        assert 8*d - 23 >= d - 1 + d*(d-1)//2
    # Degree 0 or 1 has loss zero. For 2 and 3 use flag transitivity
    # to move the first rectangle to the anchor and the point to 0.
    pointed = [y for x, y in ovals if x & 1]
    assert len(pointed) == 240
    for d in (2, 3):
        for others in combinations_with_replacement(pointed, d - 1):
            cols = (ovals[0][1],) + others
            price = sum(penalty(y, z) for y, z in combinations(cols, 2))
            assert loss(cols) >= d - 1 + price


def edge(x, y, u, v):
    return (x & u).bit_count() * penalty(y, v)


def graph_bound(ovals):
    """Prove that every labelled 7-vertex set has edge sum at least -6.

    For any sum at most -6, repeatedly remove a vertex of largest
    weighted degree. When the current sum is <= t and there are k vertices,
    one degree is at least 2 times the sum divided by k. Thus the new sum
    is at most floor(t*(k-2)/k). Reverse the deletion order. Its prefixes
    must satisfy the bounds below, and each newly appended vertex must
    have maximum degree. Transitivity places its first vertex at 0.
    """
    bounds = [0]*8
    bounds[7] = -6
    for k in range(7, 1, -1):
        bounds[k-1] = bounds[k]*(k-2)//k
    assert bounds[1:] == [0, -1, -2, -3, -4, -5, -6]
    n = len(ovals)
    W = [[edge(x, y, u, v) for u, v in ovals] for x, y in ovals]
    assert min(map(min, W)) >= -2 and max(map(max, W)) <= 6
    # Each candidate has a 7-bit digit. A digit stores a sum of at
    # most 6 numbers in [0,8], so adding up to 64 cannot carry.
    ones = sum(1 << (7*j) for j in range(n))
    top = ones << 6
    packed = [sum((w+2) << (7*j) for j, w in enumerate(row)) for row in W]

    def at_most(values, limit):
        assert -1 <= limit <= 48
        # The high bit of a shifted digit is 0 iff its value <= limit.
        return ((values + (63-limit)*ones) & top) ^ top

    prefixes = {(0,)}
    for k in range(2, 8):
        new = set()
        for seq in prefixes:
            old = sum(W[i][j] for i, j in combinations(seq, 2))
            values = sum(packed[i] for i in seq)
            # d(j) = sum W[i][j]. The packed values have a +2 bias
            # per entry. Require old + d(j) <= bounds[k].
            survivors = at_most(values, bounds[k] - old + 2*(k-1))
            for pos, i in enumerate(seq):
                old_degree = sum(W[i][u] for a, u in enumerate(seq) if a != pos)
                # Compare d(j) >= old_degree + W[i][j]. Subtracting
                # row i never borrows because it was in the sum.
                bad = at_most(values - packed[i], old_degree - 1 + 2*(k-2))
                survivors &= ~bad
            while survivors:
                j = (survivors.bit_length() - 1)//7
                survivors ^= 1 << (7*j+6)
                # Any permutation has the same future extensions.
                new.add(tuple(sorted((*seq, j))))
        prefixes = new
        print(f"Size {k}, surviving multisets {len(new)}")
    # This includes the equality cases, so a direct final edge check
    # excludes every smaller value.
    for seq in prefixes:
        assert sum(W[i][j] for i, j in combinations(seq, 2)) == -6
    return prefixes


def classify(ovals, group, prefixes, witness):
    """Equality cases form one affine orbit of unordered families.

    Any family of loss 11 has edge sum at most -6 by the point
    inequalities. After the deletion ordering and normalization, it
    is among the survivors of graph_bound. Check every such survivor
    of loss 11 against an explicit incidence-preserving image of our
    example. Conversely every one of those images has the same loss.
    """
    lookup = {x: i for i, (x, _) in enumerate(ovals)}
    supports = [[p for p in POINTS if x >> p & 1] for x, _ in witness]
    orbit = {
        tuple(sorted(lookup[mask(g[p] for p in support)] for support in supports))
        for g in group
    }
    assert len(orbit) == 6000 and all(len(set(t)) == 7 for t in orbit)
    normalized = {
        seq for seq in prefixes if
        sum(loss([ovals[i][1] for i in seq if ovals[i][0] >> p & 1])
            for p in POINTS) == 11
    }
    assert len(normalized) == 36 and normalized <= orbit
    lines = sorted(sum(y >> j & 1 for _, y in witness) for j in LINES)
    points = sorted(sum(x >> p & 1 for x, _ in witness) for p in POINTS)
    assert lines == [0] + [2]*24 + [3]*5 and points == [1]*8 + [2]*17
    print("All minimizers belong to one affine orbit.")
    print(f"{len(orbit)} unordered families, {len(orbit) * factorial(7)} labelled families.")
    print("Each minimizer misses one column. Of the 25 points, 17 occur twice and 8 once.")


def main():
    ovals = catalog()
    group = transitive(ovals)
    point_inequality(ovals)
    prefixes = graph_bound(ovals)
    # Summing the point inequalities gives 7*6 - 25 = 17 before
    # pair penalties. A pair contributes once per common point,
    # exactly its edge weight. Thus the loss is at least 17 - 6.
    lower = 7*6 - 25 - 6
    witness = [ovals[i] for i in [0, 518, 271, 119, 944, 903, 577]]
    exact = sum(loss([y for x, y in witness if x >> p & 1]) for p in POINTS)
    assert exact == lower == 11
    print(f"Sharp minimum {lower}, example row and column masks {witness}")
    classify(ovals, group, prefixes, witness)


if __name__ == "__main__":
    main()
