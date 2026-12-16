"""Column-only test of the 50-cell opening at row zero in 307ea7ed0cf0."""
from itertools import combinations
from ag25_marked import MASKS, code, bits
from ag25_inventory import clear_rows, clear_columns


def openings():
    usable = [j for j in range(30) if not MASKS[0] >> j & 1]
    assert len(usable) == 24
    seen = set()
    for js in combinations(usable, 5):
        c = code(js)
        s = clear_rows(c)
        assert s & 1
        if (s & ~(1 << 18)).bit_count() != 10 or clear_columns(s) != c:
            continue
        assert s not in seen
        seen.add(s)
        yield s, c
    assert len(seen) == 150


def table():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = sorted(openings())
    print("full_rows clear_columns full_height retained_height")
    for s, c in rows:
        k = (s & ~(1 << 18)).bit_count()
        assert s.bit_count() == k == 10 and c.bit_count() == 5
        assert all(not MASKS[i] & c for i in bits(s))
        print(s, c, s.bit_count(), k)


if __name__ == "__main__":
    table()
