"""Canonical six-by-nine boxes relative to the eleven-by-four opening.

Run next to ag25_marked.py and ag25_burnside.py. All indices are zero-based.
The transport of a candidate is the listed power of the displayed generator,
acting on both the original point and line indices. Its target is canonical.
"""
from collections import Counter
from ag25_marked import MASKS, code, move
from ag25_burnside import BLOCK, OPEN, candidates, generator, stabilizer


def table():
    group = dict(stabilizer())
    g = generator()
    powers = []
    p = tuple(range(25))
    for k in range(4):
        q = group[p]
        powers.append((p, q))
        p = tuple(g[i] for i in p)
    assert p == tuple(range(25)) and dict(powers) == group
    assert len(set(group.values())) == 4
    # Check every displayed action against the actual 750 entries.
    print("opening_rows", OPEN, "opening_cols", code(BLOCK))
    for k, (p, q) in enumerate(powers):
        assert move(p, OPEN) == OPEN and move(q, code(BLOCK)) == code(BLOCK)
        assert sorted(p) == list(range(25)) and sorted(q) == list(range(30))
        assert all(move(q, MASKS[i]) == MASKS[p[i]] for i in range(25))
        print("power", k, "points", *p)
        print("power", k, "lines", *q)
    boxes = candidates()
    destinations = {}
    counts = Counter()
    for r, c in sorted(boxes.items()):
        targets = [(move(p, r), move(q, c), k) for k, (p, q) in enumerate(powers)]
        assert all(boxes[rr] == cc for rr, cc, k in targets)
        rr, cc, k = min(targets)
        assert rr <= r
        destinations[r] = (rr, cc, k)
        counts[rr] += 1
    assert len(counts) == 260 and Counter(counts.values()) == {2: 20, 4: 240}
    print("canonical_rows canonical_cols multiplicity")
    for r, n in sorted(counts.items()):
        assert destinations[r] == (r, boxes[r], 0)
        assert n == len({move(p, r) for p in group})
        print(r, boxes[r], n)
    print("source_rows source_cols power target_rows target_cols")
    for r, (rr, cc, k) in destinations.items():
        p, q = powers[k]
        assert move(p, r) == rr and move(q, boxes[r]) == cc
        print(r, boxes[r], k, rr, cc)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    table()
