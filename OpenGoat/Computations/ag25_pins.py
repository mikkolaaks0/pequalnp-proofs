"""Reconstruct the initial coverage of 969016bb953b on the original indices."""
from ag25_marked import MASKS, bits, code, columns
from itertools import combinations

OPENING = code([0, 1, 5, 6, 13, 23])
PARTNERS = [7, 12, 17, 22]
MARKS = [(0, 11), (1, 17), (5, 5), (10, 21), (13, 0), (24, 27)]
FULL = (1 << 30) - 1


def box(rows):
    c = FULL
    for i in bits(rows):
        c &= ~MASKS[i]
    assert c == columns(rows)
    assert rows == code(i for i, mask in enumerate(MASKS) if not mask & c)
    return rows, c


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    a = box(OPENING)
    pinned = {i: box(code([2, i])) for i in PARTNERS}
    assert a[1] == code([2, 4, 7, 8, 12, 19, 23, 24, 28])
    print("Hexadecimal point and line masks", [(hex(r), hex(c)) for r, c in [a, *pinned.values()]])
    for u, v in combinations(PARTNERS, 2):
        residual = [FULL ^ m for m in MASKS]
        for rows, cols in (a, pinned[u], pinned[v]):
            for i in bits(rows):
                residual[i] &= ~cols
        misses = [j for j in bits(residual[2])]
        covered = [(i, j) for i, j in MARKS if not residual[i] >> j & 1]
        sizes = [c.bit_count() for c in residual]
        assert all(not MASKS[i] >> j & 1 for i, j in MARKS)
        assert not misses and not covered
        assert sizes == [15 if i in bits(OPENING) else 5 if i in (u, v) else
                         0 if i == 2 else 24 for i in range(25)]
        print(u, v, sizes, sum(sizes), misses, covered)


if __name__ == "__main__":
    check()
