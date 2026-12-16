"""Reproduce the maximal marked pairs for OpenGoat 6403372c90ca.

Use Python 3.10+ and run python ag25_marked.py. Add --raw for the complete
list of ordered pairs. A set is encoded as the sum of 2**i for its indices.
The first mark is column 8 in the original matrix of 2f3d1d740b7c.
"""
import sys
from collections import Counter
from itertools import product, combinations

MASKS = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)
MARK = 8
ALL = (1 << 25) - 1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def code(indices):
    return sum(1 << i for i in indices)


LINES = [code(i for i, row in enumerate(MASKS) if row >> j & 1) for j in range(30)]
OFF = ALL ^ LINES[MARK]


def columns(s):
    return code(j for j, line in enumerate(LINES) if s & line == 0)


def closed_rows(top):
    # Intersect with one optional clear-column support per step.
    rows = {top}
    for line in LINES:
        rows.update({s & ~line for s in rows})
    rows.discard(0)
    return rows


def move(p, mask):
    return code(p[i] for i in bits(mask))


def affine():
    for a, b, c, d in product(range(5), repeat=4):
        if (a*d - b*c) % 5 == 0:
            continue
        for e, f in product(range(5), repeat=2):
            yield tuple(5*((a*x+b*y+e) % 5) + (c*x+d*y+f) % 5
                        for x, y in product(range(5), repeat=2))


def group():
    points = [p for p in affine() if move(p, LINES[MARK]) == LINES[MARK]]
    assert len(set(points)) == len(points) == 400
    for p in points:
        assert {move(p, line) for line in LINES} == set(LINES)
    return points


def marked():
    """Choose the two other columns, then subfamilies avoiding the missing rows."""
    col, starts, pairs = {}, set(), set()
    for i, j in combinations([k for k in range(30) if k != MARK], 2):
        a = OFF & ~LINES[i] & ~LINES[j]
        if not a or columns(a) != code([MARK, i, j]):
            continue
        starts.add(a)
        col[a] = columns(a)
        permitted = columns(OFF ^ a)
        for b in sorted(closed_rows_through(permitted)):
            assert b and a | b == OFF
            col[b] = columns(b)
            pairs.add((a, b))
    return col, starts, pairs


def closed_rows_through(permitted):
    rows = {OFF}
    for j in bits(permitted):
        rows.update({s & ~LINES[j] for s in rows})
    return rows


def independent_check(starts, pairs):
    # A closed nonempty row set through the mark is exactly an intersection
    # of allowed supports including OFF. Enumerate without the width shortcut.
    supports = closed_rows(OFF)
    first = {s for s in supports if columns(s).bit_count() == 3}
    assert first == starts
    brute = {(s, t) for s in first for t in supports if (s | t) == OFF}
    assert brute == pairs


def pair_orbits(pairs, group):
    remaining = set(pairs)
    while remaining:
        a, b = min(remaining)
        orbit = {(move(p, a), move(p, b)) for p in group}
        fix = [p for p in group if move(p, a) == a and move(p, b) == b]
        assert len(orbit) * len(fix) == len(group)
        assert orbit <= remaining
        remaining -= orbit
        yield a, b, len(orbit), fix


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    col, starts, pairs = marked()
    independent_check(starts, pairs)
    if "--raw" in sys.argv:
        print("first_rows second_rows first_cols second_cols")
        for a, b in sorted(pairs):
            print(a, b, col[a], col[b])
        sys.exit(0)
    G = group()
    counts = Counter(col[b].bit_count() for a, b in pairs)
    print("first slots", len(starts), "ordered pairs by partner width", sorted(counts.items()))
    totals = Counter()
    print("first_rows second_rows first_cols second_cols partner_width orbit stabilizer")
    for a, b, size, fix in pair_orbits(pairs, G):
        width = col[b].bit_count()
        print(a, b, col[a], col[b], width, size, len(fix))
        totals[width] += size
    assert totals == counts == {1: 406, 2: 712, 3: 506, 4: 100}
    assert len(starts) == 406 and len(pairs) == 1724
    print("pairs on seven marked columns", 7 * len(pairs))
