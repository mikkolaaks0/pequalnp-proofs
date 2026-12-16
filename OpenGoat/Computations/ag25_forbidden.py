"""Helly cutoff and minimal six-cell failures with one forbidden column.

All coordinates and masks are from ag25_marked.py. The independent seventh
cell test asks only for private witnesses, with no restriction that the whole
seven already fail. Thus it rules out even subsets of any larger minimal
failure. Multiplying by the orbit of the anchor and dividing by six gives
the counts of unordered cell sets.
"""
from ag25_obstructions import prepare, rooted, verify_minimal
from ag25_marked import MARK, group, LINES, move
from collections import Counter


def anchors(cells):
    G = [(p, tuple(LINES.index(move(p, line)) for line in LINES)) for p in group()]
    todo = set(cells)
    while todo:
        i, j = min(todo)
        orbit = {(p[i], q[j]) for p, q in G}
        assert orbit <= todo
        todo -= orbit
        yield (i, j), len(orbit)


def seven(cells, full, anchor, size):
    root = cells[anchor]
    # Every additional cell lies on at least size-2 common boxes with the root.
    items = sorted(((idx, mask) for idx, mask in cells.items()
                    if idx != anchor and (root & mask).bit_count() >= size - 2),
                   key=lambda r: ((root & r[1]).bit_count(), r[0]))
    def walk(start, live, miss, selected, needed):
        for k in range(start, len(items) - needed + 1):
            idx, mask = items[k]
            rest = live & mask
            if needed == 1:
                if rest != live and all(w & mask for w in miss):
                    yield selected + (idx,), rest.bit_count()
                continue
            if live == rest or rest.bit_count() < needed - 1:
                continue
            newmiss = [w & mask for w in miss]
            if not all(newmiss):
                continue
            newmiss.append(live ^ rest)
            yield from walk(k + 1, rest, newmiss, selected + (idx,), needed - 1)
    yield from walk(0, root, [full ^ root], (anchor,), size - 1)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cells, full = prepare(MARK)
    assert len(cells) == 580 and full.bit_count() == 700
    weighted = Counter()
    print("anchor orbit row1 row2 row3 row4 irredundant_sevens")
    for cell, size in anchors(cells):
        by_rows = Counter()
        for seq in rooted(cells, full, cell, 6):
            verify_minimal(cells, full, seq)
            r = len({i for i, j in seq})
            by_rows[r] += 1
            weighted[r] += size
        n = sum(1 for _ in seven(cells, full, cell, 7))
        assert not n and max(by_rows) <= 4
        print(cell, size, *(by_rows[k] for k in range(1, 5)), n)
    assert all(f % 6 == 0 for f in weighted.values())
    print("total by distinct rows", [(r, weighted[r] // 6) for r in range(1, 7)])


if __name__ == "__main__":
    check()
