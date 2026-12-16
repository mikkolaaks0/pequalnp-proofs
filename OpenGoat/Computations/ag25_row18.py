"""Orbit inventory for the 74,480 projected tests of OpenGoat d56e5b821755.

Run alongside ag25_marked.py and ag25_inventory.py. The two masks in a
representative are for retained rows and columns, in that order. Bit i uses
the existing index i. Set the subgroup parameter of orbits() to a verified
subgroup fixing the desired prices and row 18 to obtain its own tests.
"""
from collections import Counter
from ag25_marked import ALL, LINES, MASKS, affine, closed_rows, move
from ag25_inventory import clear_columns, clear_rows

DROP = 1 << 18


def cells():
    result = set()
    for s in closed_rows(ALL):
        r = s & ~DROP
        c = clear_columns(s)
        if 45 <= r.bit_count() * c.bit_count() <= 50:
            assert clear_rows(c) == s
            assert (r, c) not in result
            result.add((r, c))
    assert len(result) == 74480
    return result


def group():
    answer = []
    for p in affine():
        if p[18] != 18:
            continue
        q = tuple(LINES.index(move(p, line)) for line in LINES)
        assert all(move(q, MASKS[i]) == MASKS[p[i]] for i in range(25))
        answer.append((p, q))
    assert len(answer) == len(set(answer)) == 480
    return answer


def orbits(subgroup):
    remaining = cells()
    for r, c in sorted(remaining):
        if (r, c) not in remaining:
            continue
        targets = Counter((move(p, r), move(q, c)) for p, q in subgroup)
        assert min(targets) == (r, c)
        assert targets.keys() <= remaining
        remaining.difference_update(targets)
        stabilizer = targets[r, c]
        assert len(targets) * stabilizer == len(subgroup)
        assert set(targets.values()) == {stabilizer}
        yield r, c, len(targets), stabilizer
    assert not remaining


def table():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count, total = Counter(), Counter()
    print("retained_rows columns height width orbit stabilizer")
    for r, c, size, fix in orbits(group()):
        h, w = r.bit_count(), c.bit_count()
        print(r, c, h, w, size, fix)
        count[h, w] += 1
        total[h, w] += size
    assert sum(total.values()) == 74480
    print("height width orbits recovered")
    for h, w in sorted(total):
        print(h, w, count[h, w], total[h, w])


if __name__ == "__main__":
    table()
