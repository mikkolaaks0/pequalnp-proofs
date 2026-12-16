"""Minimal six-cell obstructions to a 6 by 9 nonincidence box (fcf5d843b31c).

Run with Python 3.10+ next to the other ag25 modules. Each feasible box has
one bit. At a prefix, live is the set of boxes containing every chosen cell.
For each i, miss[i] holds boxes containing the other cells but missing i.
All six private witnesses must be distinct. In particular a prefix with t
cells still to add has at least t live boxes in any valid completion.
"""
from ag25_burnside import candidates
from ag25_marked import MASKS, bits
from collections import Counter


def prepare(forbidden=None):
    rows = [0] * 25
    cols = [0] * 30
    n = 0
    for a, b in candidates().items():
        if forbidden is not None and b >> forbidden & 1:
            continue
        for i in bits(a):
            rows[i] |= 1 << n
        for j in bits(b):
            cols[j] |= 1 << n
        n += 1
    cells = {(i, j): rows[i] & cols[j] for i in range(25) for j in range(30)
             if not MASKS[i] >> j & 1 and j != forbidden}
    return cells, (1 << n) - 1


def rooted(cells, full, anchor, size):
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
                if not rest and all(w & mask for w in miss):
                    yield selected + (idx,)
                continue
            if live == rest or rest.bit_count() < needed - 1:
                continue
            newmiss = [w & mask for w in miss]
            if not all(newmiss):
                continue
            newmiss.append(live ^ rest)
            yield from walk(k + 1, rest, newmiss, selected + (idx,), needed - 1)
    yield from walk(0, root, [full ^ root], (anchor,), size - 1)


def maximal_at(anchor):
    from ag25_marked import ALL, LINES, closed_rows
    from ag25_inventory import clear_columns
    i, j = anchor
    boxes = []
    for r in closed_rows(ALL ^ LINES[j]):
        if not (r >> i) & 1:
            continue
        c = clear_columns(r)
        boxes.append((r.bit_count() * c.bit_count(), r, c))
    boxes.sort()
    rows = [0] * 25
    cols = [0] * 30
    for b, (_, r, c) in enumerate(boxes):
        for x in bits(r):
            rows[x] |= 1 << b
        for y in bits(c):
            cols[y] |= 1 << b
    return boxes, rows, cols


def verify_minimal(cells, full, selected):
    assert len(set(selected)) == len(selected)
    for skip in [None, *selected]:
        common = full
        for c in selected:
            if skip != c:
                common &= cells[c]
        assert bool(common) == (skip is not None)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    anchor = (0, 1)
    cells, full = prepare()
    assert len(cells) == 600 and full.bit_count() == 1000
    assert {m.bit_count() for m in cells.values()} == {90}
    boxes, rows, cols = maximal_at(anchor)
    assert len(boxes) == 25198
    hist, seen, by_shape = Counter(), set(), Counter()
    for seq in rooted(cells, full, anchor, 6):
        verify_minimal(cells, full, seq)
        key = tuple(sorted(seq))
        assert key not in seen
        seen.add(key)
        sizes = tuple(sorted(Counter(i for i, j in seq).values()))
        assert sum(k > 1 for k in sizes) == 1
        mask = (1 << len(boxes)) - 1
        for i, j in seq:
            mask &= rows[i] & cols[j]
        assert mask
        best, r, c = boxes[mask.bit_length() - 1]
        assert best == 50 and all((r >> i) & (c >> j) & 1 for i, j in seq)
        hist[len(sizes)] += 1
        by_shape[sizes, len({j for i, j in seq}), r.bit_count(), c.bit_count()] += 1
    print("rooted", sorted(hist.items()))
    print("all", [(n, 100 * hist[n]) for n in range(1, 7)])
    print("row multiplicities, distinct columns, largest box shape, rooted count")
    for shape, count in sorted(by_shape.items()):
        print(shape, count)


if __name__ == "__main__":
    check()
