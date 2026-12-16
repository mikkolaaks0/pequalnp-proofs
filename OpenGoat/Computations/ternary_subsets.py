"""Vertex supports of stopping subfamilies, OpenGoat 68c3bb3e35f6.

Branch on skipping or selecting each triple. Maintain 'used' = vertices
of positive degree and 'twice' = vertices of degree at least two.
They are equal precisely for a stopping subfamily. Counts of supports
are distinct over all codes, not sums of the individual counts.
"""
from collections import Counter
from ternary_codes import CODES, edges, encode
from ternary_peel import triples, plain


def search(code):
    matrix = edges(code)
    supports = {}
    counts = Counter()

    def visit(i, used, twice, selected):
        if i == len(matrix):
            if selected and used == twice:
                supports.setdefault(used, selected)
                counts[used.bit_count()] += 1
            return
        visit(i+1, used, twice, selected)
        col = matrix[i]
        visit(i+1, used | col, twice | (used & col), selected | (1 << i))

    visit(0, 0, 0, 0)
    return supports, counts


def verify(code, selected, support):
    rows = triples(code)
    deg = Counter(v for j,t in enumerate(rows) if selected >> j & 1 for v in t)
    assert selected and min(deg.values()) >= 2 and encode(deg) == support


def census():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    by_support = {}
    totals = Counter()
    print("code, nonempty stopping subfamilies, distinct supports")
    for code in CODES:
        supports, counts = search(code)
        totals += counts
        print(code, sum(counts.values()), len(supports))
        for s, witness in supports.items():
            verify(code, witness, s)
            by_support.setdefault(s, (code,witness))
    small = []
    for s in sorted(by_support, key=lambda x:(x.bit_count(),x)):
        if not any(t & s == t for t in small):
            small.append(s)
    assert all(any(t & s == t for t in small) for s in by_support)
    histogram = Counter(s.bit_count() for s in by_support)
    reduced = Counter(s.bit_count() for s in small)
    print("size, raw, distinct across all codes, globally minimal")
    for size in sorted(totals):
        print(size, totals[size], histogram[size], reduced[size])
    print("totals", sum(totals.values()), len(by_support), len(small))
    print("vertex mask, code, column mask (all masks hex, zero-based indices)")
    for s in small:
        code, w = by_support[s]
        print(f"{s:06x}", code, f"{w:05x}")
        # A stopping subset with strictly smaller support would miss
        # at least one of the vertices of s. Test every such omission in
        # all codes with a separate direct degree-one scan.
        for v in range(21):
            if s >> v & 1:
                cut = [j for j in range(21) if j == v or not s >> j & 1]
                for c in CODES:
                    assert not plain(triples(c), cut)[1]
    core = (1 << 21)-1
    for s in small:
        core &= s
    print("common vertices", *[v for v in range(21) if core >> v & 1])


if __name__ == "__main__":
    census()
