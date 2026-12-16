"""Burnside check for the rectangle on columns 1, 6, 10, 15.

Run alongside ag25_marked.py using Python 3.10+ and assertions enabled.
Fixed six-row sets are formed directly as unions of cycles.
"""
from ag25_marked import ALL, LINES, MASKS, affine, bits, code, columns, move
from itertools import combinations, product


BLOCK = (1, 6, 10, 15)
OPEN = ALL
for q in BLOCK:
    OPEN &= ~LINES[q]


def cycle_lengths(p, domain):
    left, lengths = set(domain), []
    while left:
        i = min(left)
        j = i
        n = 0
        while j in left:
            left.remove(j)
            j = p[j]
            n += 1
        assert j == i
        lengths.append(n)
    return tuple(sorted(lengths))


def stabilizer():
    assert OPEN.bit_count() == 11 and columns(OPEN) == code(BLOCK)
    group = []
    for p in affine():
        if move(p, OPEN) != OPEN:
            continue
        q = tuple(LINES.index(move(p, line)) for line in LINES)
        assert sorted(q) == list(range(30))
        assert set(q[j] for j in BLOCK) == set(BLOCK)
        assert all(((MASKS[i] >> j) & 1) == ((MASKS[p[i]] >> q[j]) & 1)
                   for i in range(25) for j in range(30))
        group.append((p, q))
    return sorted(group)


def candidates():
    answer = {}
    for six in combinations(range(25), 6):
        rows = code(six)
        cols = columns(rows)
        assert cols.bit_count() <= 9
        if cols.bit_count() == 9:
            answer[rows] = cols
    assert len(answer) == 1000
    return answer


def fixed_sixes(p):
    # Dynamic programming over cycles, retaining only degrees up to six.
    by_size = [[0]] + [[] for _ in range(6)]
    left = set(range(25))
    while left:
        j = min(left)
        mask = 0
        while j in left:
            left.remove(j)
            mask |= 1 << j
            j = p[j]
        size = mask.bit_count()
        for k in range(6, size - 1, -1):
            by_size[k].extend(s | mask for s in by_size[k - size])
    return by_size[6]


def generator():
    return tuple(5*((3-x) % 5) + (1-x+3*y) % 5 for x, y in product(range(5), repeat=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    group = dict(stabilizer())
    p = tuple(range(25))
    g = generator()
    assert len(group) == 4
    counts, powers = [], set()
    for exponent in range(4):
        assert p not in powers
        powers.add(p)
        q = group[p]
        masks = fixed_sixes(p)
        assert len(set(masks)) == len(masks)
        fixed = 0
        for rows in masks:
            assert move(p, rows) == rows
            cols = columns(rows)
            assert cols.bit_count() <= 9
            assert move(q, cols) == cols
            fixed += cols.bit_count() == 9
        counts.append(fixed)
        print(exponent, tuple(q[j] for j in BLOCK), len(masks), fixed)
        print("rows", cycle_lengths(p, range(25)))
        print("columns", cycle_lengths(q, range(30)))
        p = tuple(g[i] for i in p)
    assert powers == set(group) and p == tuple(range(25))
    assert counts == [1000, 0, 40, 0]
    print("orbit count", sum(counts) // len(group))
