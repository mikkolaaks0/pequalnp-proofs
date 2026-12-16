"""Largest nonincidence box for each compatible triple of distinct cells.

The affine group acts transitively on the 600 allowed cells. Each triple is
counted at three choices of anchor and its two remaining cells are unordered.
No restriction is imposed on the number of different rows or columns.
"""
from ag25_marked import MASKS as M, LINES, ALL, bits, closed_rows
from ag25_inventory import clear_columns
from collections import Counter
from itertools import combinations

anchor = (0, 1)


def anchored():
    i, j = anchor
    boxes = []
    for r in closed_rows(ALL ^ LINES[j]):
        if not (r >> i) & 1:
            continue
        c = clear_columns(r)
        boxes.append((r.bit_count() * c.bit_count(), r, c))
    boxes.sort()
    assert len(boxes) == 25198
    rows = [0] * 25
    cols = [0] * 30
    for b, (_, r, c) in enumerate(boxes):
        bit = 1 << b
        for u in bits(r):
            rows[u] |= bit
        for v in bits(c):
            cols[v] |= bit
    cells = {(x, y): rx & cy for x, rx in enumerate(rows)
             for y, cy in enumerate(cols) if rx & cy and (x, y) != anchor}
    for ((x, y), a), ((u, v), b) in combinations(cells.items(), 2):
        matches = a & b
        if M[x] >> v & 1 or M[u] >> y & 1:
            assert not matches
            continue
        assert matches
        yield {i, x, u}, {j, y, v}, boxes[matches.bit_length()-1][0]


def mid(a, b):
    x, y = divmod(a, 5)
    u, v = divmod(b, 5)
    return 5 * ((3 * (x + u)) % 5) + (3 * (y + v)) % 5


def geometry(p, l):
    if len(l) != 3:
        return None
    meets = [LINES[j] & LINES[k] for j, k in combinations(l, 2)]
    if not any(meets):
        one_line = len(p) == 3 and any(all((M[a] >> j) & 1 for a in p) for j in range(30))
        return 45 if one_line else 48
    if len(p) == 3 and all(meets) and len(set(meets)) == 3:
        if set(meets) == {1 << mid(a, b) for a, b in combinations(p, 2)}:
            return 48
    return None


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    hist, split = Counter(), Counter()
    for points, lines, best in anchored():
        assert geometry(points, lines) == (best if best <= 48 else None)
        hist[best] += 200
        split[len(points), len(lines), best] += 200
    print("distinct_points distinct_lines area triples")
    for (p, l, best), n in sorted(split.items()):
        print(p, l, best, n)
    print("area totals", sorted(hist.items()))
    print("all", sum(hist.values()))


if __name__ == "__main__":
    check()
