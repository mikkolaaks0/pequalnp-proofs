"""Bounded-side enumeration of all nonempty closed AG(2,5) boxes.

Python 3.10+ and the sibling ag25_inventory.py and ag25_marked.py files
suffice. The comparison with independent full support closure is optional
for using the enumeration but performed in the main verification.
"""
from collections import Counter
from itertools import combinations
from ag25_marked import ALL, MASKS, code, closed_rows
from ag25_inventory import clear_columns, clear_rows


ROW = 1 << 18


def eight_bound():
    # An eight-subset of the row side is enough to exclude larger widths.
    examined = 0
    best = 0
    for a, b, c, d, e, f, g, h in combinations(MASKS, 8):
        width = 30 - (a | b | c | d | e | f | g | h).bit_count()
        best = max(best, width)
        examined += 1
    assert (examined, best) == (1081575, 6)
    return examined, best


def reduced():
    for height in range(1, 8):
        for rows in combinations(range(25), height):
            s = code(rows)
            c = clear_columns(s)
            if c and clear_rows(c) == s:
                yield s, c
    for width in range(1, 7):
        for cols in combinations(range(30), width):
            c = code(cols)
            s = clear_rows(c)
            if s.bit_count() >= 8 and clear_columns(s) == c:
                yield s, c


def filters():
    unseen = closed_rows(ALL) - {ALL}
    counts = Counter()
    openings, middle = set(), set()
    for s, c in reduced():
        unseen.remove(s)
        assert s and c and s == clear_rows(c) and c == clear_columns(s)
        r, w = s.bit_count(), c.bit_count()
        counts[r <= 7] += 1
        kept = s & ~ROW
        n = kept.bit_count() * w
        if n == 50 and r >= 6:
            openings.add((s, c))
        if 45 <= n <= 50:
            counts["middle"] += 1
            middle.add((kept, c))
    assert not unseen
    return counts, openings, middle


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("eight-row test", eight_bound())
    counts, openings, middle = filters()
    print("short and tall", counts[True], counts[False])
    print("opening shapes", Counter((s.bit_count(), c.bit_count(), bool(s & ROW))
                                    for s, c in openings))
    print("openings containing row zero", sum(s & 1 for s, c in openings))
    print("middle full and distinct", counts["middle"], len(middle))
    print("retained shapes", sorted(Counter((s.bit_count(), c.bit_count())
                                           for s, c in middle).items()))
