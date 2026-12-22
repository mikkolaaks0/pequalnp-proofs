"""Exact certificate checks for the price reduction in OpenGoat a3e9959eb240.

Each rectangle is encoded by its row mask. Python 3.10+ and no dependencies.
The local example is NOT a full cover or a refutation of the parent task.
"""
from collections import Counter
from fractions import Fraction as F
from math import lcm

MASKS = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
FULL = (1 << 30) - 1
MARKS = [(2, 18), (11, 7), (12, 12), (14, 24), (17, 27), (20, 9)]
A = sum(1 << x for x in (0, 1, 5, 6, 13, 23))
B = 2098210
EXAMPLE = [A, B, 1076, 1058817, 103424, 16793605, 1212928, 3702784,
           6907932, 6691608, 25374936, 807820, 25193034, 12911054]


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def columns(x):
    y = FULL
    for i in bits(x):
        y &= ~MASKS[i]
    return y


def rows(y):
    return sum(1 << i for i in range(25) if not MASKS[i] & y)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def scaled_add(a, t, b):
    return [x + t * y for x, y in zip(a, b, strict=True)]


def certificate(q, i):
    """Integer combination and denominator attaining the exact dual maximum."""
    basis = []
    for k, v in enumerate(q):
        w = [F(k == j) for j in range(len(q))]
        for a, b in basis:
            factor = -F(dot(v, a), dot(a, a))
            v, w = scaled_add(v, factor, a), scaled_add(w, factor, b)
        if any(v):
            basis.append((v, w))
    w = [F(0)] * len(q)
    for a, b in basis:
        w = scaled_add(w, F(a[i], dot(a, a)), b)
    d = lcm(*(x.denominator for x in w))
    t = [int(x * d) for x in w]
    v = [dot(t, col) for col in zip(*q)]
    assert all(dot(v, row) == d * row[i] for row in q)
    assert dot(v, v) == d * v[i]
    return t, d, v


def shapes():
    # A closed column set is precisely an intersection of clear rows.
    sets = {FULL}
    for mask in MASKS:
        sets |= {y & ~mask for y in sets}
    counts = Counter((rows(y).bit_count(), y.bit_count()) for y in sets if y and y != FULL)
    assert max(x * (c + 1) for x, c in counts) == 60
    assert {s for s in counts if s[0] * (s[1] + 1) == 60} == {(6, 9), (10, 5)}
    print("Nonempty closed rectangles", sum(counts.values()), "shapes", len(counts))


def local_example():
    r = EXAMPLE
    c = [columns(x) for x in r]
    assert set(bits(c[0])) == {2, 4, 7, 8, 12, 19, 23, 24, 28}
    assert B.bit_count() == 4 and (A & B).bit_count() == 2 and c[1].bit_count() >= 12
    assert all(not ((B >> h & 1) and (c[1] >> j & 1)) for h, j in MARKS)
    assert all((r[k] >> h & 1) and (c[k] >> j & 1) for k, (h, j) in enumerate(MARKS, 2))
    assert all(x and y and x == rows(y) for x, y in zip(r, c))
    assert min(sum(x >> h & 1 for x in r) for h in range(25)) >= 3
    assert min(sum(y >> j & 1 for y in c) for j in range(30)) >= 3
    i = 3
    ix = [k for k, x in enumerate(r) if x >> i & 1]
    assert (B >> i & 1) == 0 and len(ix) == 6 and all(c[k] & 1 for k in ix)
    holes = [(h, j) for h in range(25) for j in bits(FULL ^ MASKS[h])
             if not any((x >> h & 1) and (y >> j & 1) for x, y in zip(r, c))]
    assert len(holes) == 149 and (0, 17) in holes and all(h != i and j for h, j in holes)
    area = sum(x.bit_count() * y.bit_count() for x, y in zip(r, c))
    assert area == 670
    Y = [[-51 if m >> j & 1 else 14 for m in MASKS] for j in range(30)]
    for j in range(30):
        for k in range(30):
            assert dot(Y[j], Y[k]) == 21125*(j == k) - 4225*(j//5 == k//5) + 25
    q = [[sum(Y[j][h] for j in bits(y)) for h in range(25)] for y in c]
    t, d, v = certificate(q, i)
    # Complete p using the other standard basis vectors for all other rows.
    b = sum(F(2250, r[k].bit_count()) for k in ix)
    price = b + F(1000 * dot(v, v), d*d)
    assert F(v[i], d) == F(2670828455648827, 7600417164451225)
    assert price < 1820
    print("Local example, area", area, "uncovered", len(holes), "base", b)
    print("Price", price, "or approximately", float(price))
    print("Numerators", t, "denominator", d)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    local_example()
    shapes()
