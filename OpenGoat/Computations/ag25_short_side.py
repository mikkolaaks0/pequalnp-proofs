"""Alternate generation of all distinct cell sets for e6ff42bf2245.

Rows and columns are bit masks. Closure always uses the full table, even on
the branch where row 18 will disappear in the final projection.
"""
from collections import Counter
from itertools import combinations
from ag25_marked import code
from ag25_inventory import clear_rows, clear_columns

DROP = 1 << 18


def bounded():
    points = [i for i in range(25) if i != 18]
    for h in range(1, 8):
        for chosen in combinations(points, h):
            r = code(chosen)
            for s in (r, r | DROP):
                c = clear_columns(s)
                if 45 <= h * c.bit_count() <= 50 and clear_rows(c) == s:
                    yield r, c, int(bool(s & DROP))
    for w in range(1, 7):
        for chosen in combinations(range(30), w):
            c = code(chosen)
            s = clear_rows(c)
            r = s & ~DROP
            if r.bit_count() >= 8 and 45 <= r.bit_count() * w <= 50 and clear_columns(s) == c:
                yield r, c, int(bool(s & DROP))


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    from ag25_row18 import cells
    remaining = cells()
    sizes = Counter()
    for r, c, extra in bounded():
        # Direct closure found each pair independently. Removing twice fails.
        remaining.remove((r, c))
        sizes[r.bit_count(), c.bit_count(), extra] += 1
    assert not remaining
    print("retained_height width row18_before_projection count")
    for (h, w, extra), count in sorted(sizes.items()):
        print(h, w, extra, count)
    print("total", sum(sizes.values()))


if __name__ == "__main__":
    check()
