"""Eight and more rectangles in the order-five nonincidence table.

Run python -I -B ManyOvals.py beside SevenOvals.py. Both files use
only the standard library. See ManyOvals.md for the argument.
"""

from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

shared = run_path(str(Path(__file__).with_name("SevenOvals.py")))
mask = shared["mask"]
edge = shared["edge"]
loss = shared["loss"]
POINTS = shared["POINTS"]


def row_image(g, x):
    return mask(g[p] for p in POINTS if (x >> p) & 1)


def total(ovals, seq):
    return sum(loss([ovals[i][1] for i in seq if (ovals[i][0] >> p) & 1])
               for p in POINTS)


def search(ovals, group):
    # The first oval is fixed by transitivity. For the second, retain
    # the least index in each orbit of the stabilizer of the first.
    labels = {x: i for i, (x, _) in enumerate(ovals)}
    anchor = ovals[0][0]
    stabilizer = [g for g in group if row_image(g, anchor) == anchor]
    assert len(stabilizer) == 12
    roots = sum(1 << (8*j + 7) for j, (x, _) in enumerate(ovals)
                if all(j <= labels[row_image(g, x)] for g in stabilizer))
    bounds = [0] * 13
    bounds[12] = -2
    for k in range(12, 1, -1):
        bounds[k-1] = bounds[k]*(k-2)//k
    assert bounds[2:] == [-1, -1] + [-2]*9
    n = len(ovals)
    W = [[edge(x, y, u, v) for u, v in ovals] for x, y in ovals]
    assert min(map(min, W)) >= -2 and max(map(max, W)) <= 6
    # Each candidate has an eight-bit digit. A digit stores a sum of at
    # most 11 numbers in [0,8], so adding up to 128 cannot carry.
    ones = sum(1 << (8*j) for j in range(n))
    top = ones << 7
    packed = [sum((w+2) << (8*j) for j, w in enumerate(row)) for row in W]

    def at_most(values, limit):
        if limit < 0:
            return 0
        if limit >= 88:
            return top
        # The high bit of a shifted digit is 0 iff its value <= limit.
        return ((values + (127-limit)*ones) & top) ^ top

    # Normalize the third entry by maps fixing the first two rectangles.
    # After that, no further symmetry choices are imposed.
    third_choices = {}
    for j in range(n):
        if (roots >> (8*j + 7)) & 1 and W[0][j] <= -1:
            fixed = [g for g in stabilizer if row_image(g, ovals[j][0]) == ovals[j][0]]
            third_choices[j] = sum(
                1 << (8*k + 7) for k, (x, _) in enumerate(ovals)
                if all(k <= labels[row_image(g, x)] for g in fixed)
            )

    def extend(prefixes, k):
        new = set()
        for seq in prefixes:
            old = sum(W[i][j] for i, j in combinations(seq, 2))
            values = sum(packed[i] for i in seq)
            # d(j) = sum W[i][j]. The packed values have a +2 bias
            # per entry. Require old + d(j) <= bounds[k].
            survivors = at_most(values, bounds[k] - old + 2*(k-1))
            if not survivors:
                continue
            for pos, i in enumerate(seq):
                old_degree = sum(W[i][u] for a, u in enumerate(seq) if a != pos)
                # Compare d(j) >= old_degree + W[i][j]. Subtracting
                # row i never borrows because it was in the sum.
                bad = at_most(values - packed[i], old_degree - 1 + 2*(k-2))
                survivors &= ~bad
                if not survivors:
                    break
            if k == 2:
                survivors &= roots
            if k == 3:
                survivors &= third_choices[seq[1]]
            while survivors:
                j = (survivors.bit_length() - 1)//8
                survivors ^= 1 << (8*j+7)
                # Any permutation has the same future extensions.
                new.add(tuple(sorted((*seq, j))))
        return new

    prefixes = {(0,)}
    for k in range(2, 6):
        prefixes = extend(prefixes, k)
    # Split the fifth level into batches to bound memory. Identical
    # later states reached from different batches are safe to revisit.
    fifth = sorted(prefixes)
    possible = set()
    observed = {k: None for k in range(9, 13)}
    for start in range(0, len(fifth), 25000):
        prefixes = fifth[start:start+25000]
        for k in range(6, 13):
            prefixes = extend(prefixes, k)
            if k == 8:
                possible.update(s for s in prefixes if
                                sum(W[i][j] for i, j in combinations(s, 2)) <= -4)
            if k >= 9 and prefixes:
                value = min(total(ovals, s) for s in prefixes)
                if observed[k] is None or value < observed[k]:
                    observed[k] = value
        print("Checked prefixes", min(start+25000, len(fifth)), "of", len(fifth), flush=True)
    assert min(total(ovals, s) for s in possible) == 19
    best = [s for s in possible if total(ovals, s) == 19]
    classify(ovals, labels, group, best)
    print("Minimum loss at weight at most -2 (None means no cases)", observed)
    for k, value in observed.items():
        assert value is None or value >= 6*k - 26


def classify(ovals, labels, group, best):
    example = [3238, 21257, 788568, 1188884, 6393857, 11076352, 18219168, 25190466]
    indices = tuple(labels[v] for v in example)
    assert total(ovals, indices) == 19
    orbit = {tuple(sorted(labels[row_image(g, v)] for v in example)) for g in group}
    assert len(orbit) == 6000 and all(len(set(s)) == 8 for s in orbit)
    assert best and set(best) <= orbit
    print("Sharp minimum for eight rectangles is 19.")
    print("Example as row and column masks", [ovals[i] for i in indices])
    print(f"One orbit of {len(orbit)} unordered families, "
          f"{len(orbit)*factorial(8)} labelled families.")
    # SevenOvals.py proves that the following seven-mask witness
    # represents every seven-rectangle minimizer up to affine maps.
    seven = tuple(labels[v] for v in
                  [8396899, 2631700, 332806, 3146121, 16980480, 4768896, 295480])
    assert total(ovals, seven) == 11
    for base, target, ways in [(seven, 25, 6), (indices, 39, 1)]:
        outcomes = [total(ovals, base + (v,)) for v in range(len(ovals))]
        assert min(outcomes) == target and outcomes.count(target) == ways
        print(f"Best extension of an optimal family of size {len(base)} "
              f"has loss {target} with {ways} possible additions.")
    nine = tuple(labels[v] for v in [3238, 6744, 24899, 1188884, 3473417, 11076352, 13156360, 16961568, 21242496])
    assert total(ovals, nine) == 32
    print("Nine rectangles with loss 32", [ovals[i] for i in nine])


def main():
    shared["main"]()
    ovals = shared["catalog"]()
    group = shared["transitive"](ovals)
    shared["point_inequality"](ovals)
    for d in range(4, 12):
        assert 8*d - 23 >= d - 1 + d*(d-1)//2
    search(ovals, group)
    print("Lower bounds for 9, 10, 11 and 12 rectangles",
          [6*n - 25 - 1 for n in range(9, 13)])


if __name__ == "__main__":
    main()
