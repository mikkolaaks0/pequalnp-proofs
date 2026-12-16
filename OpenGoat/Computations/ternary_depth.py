"""Worst simultaneous peeling depth for OpenGoat 62eaa945e962.

Use the supplied ternary_codes.py and ternary_peel.py with Python 3.
Depth zero means there were no columns after the deletion. Stuck means
that a nonempty core occurs in at least one of the fifteen systems.
"""
from itertools import combinations, product
from collections import Counter, defaultdict
from ternary_peel import CODES, triples, incidence, avoiding, layers, plain

C_CHOICES = tuple(combinations(range(7), 3))


def evaluate(patterns, i, j, c):
    removed = (i, 7+j, *(14+k for k in c))
    stats = []
    for code, rows, stars in patterns:
        cuts, core = layers(stars, removed)
        assert (cuts, core) == plain(rows, removed)
        remaining = avoiding(stars, removed)
        counts = [remaining.bit_count()]
        for cut in cuts:
            assert cut and cut & remaining == cut
            remaining ^= cut
            counts.append(remaining.bit_count())
        assert remaining == core
        stats.append((code, counts))
    depth = None if any(seq[-1] for _, seq in stats) else max(len(s)-1 for _, s in stats)
    return depth, stats


def census():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    patterns = [(code, triples(code), incidence(triples(code))) for code in CODES]
    # A small independent certificate that depth zero is impossible.
    union = set().union(*(set(rows) for _, rows, _ in patterns))
    assert len(union) == 22
    assert min(len({z for a,b,z in union if a != i and b != 7+j})
               for i,j in product(range(7), repeat=2)) == 4
    classes = defaultdict(lambda: [0]*49)
    counts = Counter()
    best = None
    for i, j in product(range(7), repeat=2):
        for bit, c in enumerate(C_CHOICES):
            depth, stats = evaluate(patterns, i, j, c)
            classes[depth][7*i+j] |= 1 << bit
            counts[depth] += 1
            if depth is not None and (best is None or depth < best[0]):
                best = (depth, i, j, c, stats)
    assert sum(counts.values()) == 1715
    for index in range(49):
        bits = 0
        for row in classes.values():
            assert bits & row[index] == 0
            bits |= row[index]
        assert bits == (1 << 35) - 1
    print("C triples, in order from bit 0 to bit 34")
    print(" ".join("".join(map(str,c)) for c in C_CHOICES))
    print("Exact worst depth. Each block contains 7 rows Ai and 7 columns Bj, zero-based.")
    print("Hexadecimal bitsets. Missing depths have identically zero bitsets.")
    for d in sorted(counts, key=lambda a: 100 if a is None else a):
        row = classes[d]
        assert sum(b.bit_count() for b in row) == counts[d]
        print("depth", "stuck" if d is None else d, "count", counts[d])
        for i in range(7):
            print(" ".join(f"{z:09x}" for z in row[7*i:7*i+7]))
    depth, i, j, c, stats = best
    print("First optimum", depth, "A", i, "B", j, "C", *c)
    print("Survivors after deletion and then after each simultaneous round")
    for code, seq in stats:
        print(code, *seq)


if __name__ == "__main__":
    census()
