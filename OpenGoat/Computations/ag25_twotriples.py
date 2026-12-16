"""All area-54 orbits for the two triples of OpenGoat 2f95e55ed10d.

Use Python 3.10+ and ag25_marked.py. Masks are sums of 2**index.
The points are (x,y) numbered 5*x+y over F5. A table symmetry permutes
points and lines preserving incidence. It preserves parallelism because
that is disjointness. By postcomposing with an affine map, one can fix
the origin and two basis points (non-collinear before and after). Parallel
axes then force (x,y) -> (f(x),g(y)), with f(0)=g(0)=0, f(1)=g(1)=1.
The diagonal gives f=g. Its translates give f(x+c)=f(x)+f(c); hence f is
the identity on the prime field. Thus the affine search is exhaustive.
"""
from collections import Counter
from ag25_marked import ALL, LINES, affine, bits, closed_rows, code, columns, move


def area54():
    # Closed rows are intersections of complements of lines. This recurrence
    # tries both including and excluding each line, merging equal row sets.
    result = {}
    for r in closed_rows(ALL):
        c = columns(r)
        if r.bit_count()*c.bit_count() == 54:
            assert r.bit_count() == 6 and c.bit_count() == 9
            assert intersection(c) == r
            result[r] = c
    assert len(result) == 1000
    return result


def intersection(c):
    w = ALL
    for j in bits(c):
        w &= ~LINES[j]
    return w


def classify(block, tops):
    b = code(block)
    w = intersection(b)
    assert columns(w) == b
    stabilizer = []
    for p in affine():
        if move(p, w) == w:
            q = tuple(LINES.index(move(p, line)) for line in LINES)
            assert sorted(q) == list(range(30)) and move(q, b) == b
            stabilizer.append((p, q))
    group_order = len(stabilizer)
    assert group_order == len(set(stabilizer))
    print("B", *block, "Wrows", w, "stabilizer", group_order)
    print("min_row_mask col_mask size intersection_area")
    remaining = set(tops)
    stats = Counter()
    while remaining:
        r = min(remaining)
        c = tops[r]
        area = (r & w).bit_count() * (c & b).bit_count()
        images = set()
        fixed = 0
        for p, q in stabilizer:
            x, y = move(p, r), move(q, c)
            assert tops[x] == y
            assert (x & w).bit_count() * (y & b).bit_count() == area
            images.add(x)
            fixed += x == r
        assert images <= remaining and min(images) == r
        assert fixed*len(images) == group_order
        remaining -= images
        stats[area, len(images)] += 1
        print(r, c, len(images), area)
    assert sum(n*k for (a, k), n in stats.items()) == len(tops)
    print("orbits", sum(stats.values()), "rectangles", len(tops))
    print("area:orbit_size:count", *(f"{a}:{k}:{n}" for (a,k), n in sorted(stats.items())))


def report():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tops = area54()
    for block in [(0, 5, 10), (1, 5, 10)]:
        classify(block, tops)


if __name__ == "__main__":
    report()
