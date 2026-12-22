"""Exact fractional slot witnesses for OpenGoat dc738e71cfd7.

Run with Python 3.10+ and assertions enabled. Keep RowEight.py and
SlotMixtures.txt here. The data are decimal integers, one record per line.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path

from RowEight import M, bits, clear, close, code

MARK = [(11, 7), (12, 12), (14, 24), (17, 27), (20, 9)]
CELL = (5, 22)
SCALE = 100_000_000
TARGET = 100_110_000


def rectangle(r):
    assert 0 < r < 1 << 25
    c = clear(r)
    assert c and close(c) == r
    return (set(bits(r)), set(bits(c)))


def product(rows, cols):
    return {(i, j) for i in rows for j in cols}


def check(y, u, entries):
    fixed = [rectangle(code(rows)) for rows in
             [(0, 1, 5, 6, 13, 23), (5, 13, 17, 19), (2, 5, 9, y)]]
    assert fixed[0][1] == {2, 4, 7, 8, 12, 19, 23, 24, 28}
    residual = {(i, j) for i in range(25) for j in range(30)
                if not (M[i] >> j) & 1}
    for r, c in fixed:
        residual -= product(r, c)
    assert CELL in residual
    assert len(residual) == (472 if y == 11 else 471)
    quotas = [1] * 5 + ([6] if u < 4 else [1, 5])
    mass, cells, points, lines = (Counter() for _ in range(4))
    for slot, mask, numerator in entries:
        assert 0 <= slot < len(quotas) and numerator > 0
        r, c = rectangle(mask)
        block = product(r, c)
        if slot < 5:
            assert MARK[slot] in block
        if slot == 0:
            assert 0 not in r
        if slot == 1:
            assert len(r) == 4
        if slot < u:
            assert CELL not in block
        if slot == (u if u < 4 else 5):
            assert CELL in block
        mass[slot] += numerator
        for p in block:
            cells[p] += numerator
        for i in r:
            points[i] += numerator
        for j in c:
            lines[j] += numerator
    assert [mass[k] for k in range(len(quotas))] == [n*SCALE for n in quotas]
    assert sum(mass.values()) == 11*SCALE
    assert all(cells[p] >= TARGET for p in residual)
    for i in range(25):
        need = max(0, 3 - sum(i in r for r, c in fixed))
        assert points[i] >= need * TARGET
    for j in range(30):
        need = max(0, 3 - sum(j in c for r, c in fixed))
        assert lines[j] >= need * TARGET
    print(y, u, len(entries), min(cells[p] for p in residual))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert [(x, y) for x in range(25) for y in range(25) if 25*x+y in (236, 249)] == [(9, 11), (9, 24)]
    data = Path(__file__).with_suffix('.txt').read_bytes().replace(b'\r\n', b'\n')
    assert sha256(data).hexdigest() == "8ec31a13ea1bbc502db1b3e8722d16f7295556d2046c5c532778ed37597764ba"
    records = iter(data.decode("ascii").splitlines())
    total = 0
    for y in (11, 24):
        for u in range(5):
            tag, second, case, length = next(records).split()
            assert (tag, int(second), int(case)) == ('@', y, u)
            entries = [tuple(map(int, next(records).split())) for _ in range(int(length))]
            check(y, u, entries)
            total += len(entries)
    assert next(records, None) is None
    print("All 10 fractional cases verified, records:", total)


if __name__ == "__main__":
    verify()
