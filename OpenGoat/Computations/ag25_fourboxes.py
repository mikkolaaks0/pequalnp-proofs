"""Exact residual line and point budgets for OpenGoat e6fb440b567b.

Requires Python 3.10+ and ag25_marked.py. Masks use bit j for index j.
"""
from collections import Counter
from ag25_marked import ALL, MASKS, LINES, bits, closed_rows, code, columns


def report():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    shapes = Counter()
    for r in closed_rows(ALL):
        c = columns(r)
        if r.bit_count()*c.bit_count() == 54:
            shapes[r.bit_count(), c.bit_count()] += 1
    assert shapes == {(6, 9): 1000}
    print("area-54 shapes", dict(shapes))
    left = [(1 << 30) - 1 - m for m in MASKS]
    assert all(v.bit_count() == 24 for v in left)
    for r in (code([2,14]), code([2,8,15,21]), ALL ^ LINES[2], ALL ^ LINES[7]):
        c = columns(r)
        assert r == code(i for i, m in enumerate(MASKS) if not (m & c))
        print("fixed row and column masks", r, c)
        for i in bits(r):
            left[i] &= ~c
    assert left[2] == 0
    print("column residual_mask residual_count ceil_by_6")
    demand = 0
    for j in range(30):
        r = code(i for i, m in enumerate(left) if m >> j & 1)
        if j in (2, 7):
            assert not r
            continue
        n = r.bit_count()
        k = (n+5)//6
        demand += k
        print(j, r, n, k)
    print("column demand", demand, "capacity", 10*9)
    print("row residual_mask residual_count ceil_by_9")
    visits = 0
    for i, c in enumerate(left):
        n = c.bit_count()
        k = (n+8)//9
        visits += k
        print(i, c, n, k)
    print("row demand", visits, "capacity", 10*6)
    assert demand == 88 and visits == 67


if __name__ == "__main__":
    report()
