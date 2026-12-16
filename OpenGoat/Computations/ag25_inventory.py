"""Maximal nonincidence rectangles for OpenGoat e66fa3767d7a.

Python 3.10+ and ag25_marked.py are sufficient. Each row or column set is
encoded by setting the bit at its original index. No numerical solver is used.
"""
from collections import Counter
from ag25_marked import ALL, LINES, MASKS, bits, closed_rows, columns

FULL = (1 << 30) - 1


def clear_rows(c):
    result = ALL
    for j in bits(c):
        result &= ~LINES[j]
    return result


def clear_columns(r):
    result = FULL
    for i in bits(r):
        result &= ~MASKS[i]
    return result


def inventory():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(set(LINES)) == 30
    assert all(v.bit_count() == 5 for v in LINES)
    assert all(v.bit_count() == 6 for v in MASKS)
    assert all((MASKS[a] & MASKS[b]).bit_count() == 1
               for a in range(25) for b in range(a))
    shapes = Counter()
    coverage = [[0] * 30 for _ in range(25)]
    for s in closed_rows(ALL):
        c = clear_columns(s)
        if not c:
            assert s == ALL
            continue
        assert s and clear_rows(c) == s and columns(s) == c
        shapes[s.bit_count(), c.bit_count()] += 1
        js = tuple(bits(c))
        for i in bits(s):
            for j in js:
                coverage[i][j] += 1
    totals = Counter(coverage[i][j] for i in range(25) for j in range(30)
                     if not (MASKS[i] >> j & 1))
    assert all(coverage[i][j] == 0 for i in range(25) for j in bits(MASKS[i]))
    weighted = sum(r*c*n for (r, c), n in shapes.items())
    assert weighted == sum(map(sum, coverage))
    return shapes, totals, weighted


if __name__ == "__main__":
    shapes, totals, area = inventory()
    print("height width count")
    for (r, c), n in sorted(shapes.items()):
        print(r, c, n)
    print("shapes", len(shapes), "rectangles", sum(shapes.values()), "area", area)
    print("coverage multiplicity and frequency", sorted(totals.items()))
