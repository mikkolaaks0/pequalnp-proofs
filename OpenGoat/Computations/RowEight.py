"""Exhaustive integer verification for OpenGoat 48ddd903a19b.

Use Python 3.10+ without -O. Put RowEight.xz beside this file.
No solver, external package, executable input, or floating point is used.
"""
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import lzma

M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
POINTS = (1 << 25) - 1
LINES = (1 << 30) - 1
R = 1 << 8


def code(xs):
    return sum(1 << x for x in xs)


def bits(x):
    while x:
        k = x & -x
        yield k.bit_length() - 1
        x -= k


def clear(u):
    c = LINES
    for i in bits(u):
        c &= ~M[i]
    return c


def close(c):
    return code(i for i, mask in enumerate(M) if c & mask == 0)


def rectangles():
    # Build every intersection of a subset of the 25 clear column sets.
    family = {LINES}
    for mask in M:
        family.update([c & ~mask for c in family])
    for c in family:
        if c and c != LINES:
            u = close(c)
            assert u and clear(u) == c
            yield u, c


def all_cases():
    # Do not impose closure on A or B. Only their cardinalities, cell
    # memberships, exclusions and the explicit overlap tests may be used.
    fixed = (code((0, 1, 5, 6, 13, 23)), code((2, 3, 5, 6)))
    A0 = code((3, 8, 20))
    As = [A0 | code(t) for t in combinations(bits(POINTS ^ (A0 | (1 << 5))), 2)]
    As = [(a, clear(a)) for a in As if clear(a) & (1 << 9) and clear(a) & (1 << 2)]
    Bs = [R | code(t) for t in combinations(bits(POINTS ^ R), 4)]
    Bs = [(b, clear(b)) for b in Bs if clear(b) & (1 << 12)]
    for a, ca in As:
        for b, cb in Bs:
            if a & b != R:
                continue
            j = LINES & ~(M[8] | ca | cb)
            if j.bit_count() > 7:
                continue
            h = close(j)
            if h.bit_count() != 5 or a & h != R or b & h != R:
                continue
            e = [LINES ^ v for v in M]
            for u in (*fixed, a, b, h):
                c = clear(u)
                for i in bits(u):
                    e[i] &= ~c
            assert e[8] == 0
            yield (a, b, h), tuple(e)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases = dict(all_cases())
    assert len(cases) == 9290
    regions = set(cases.values())
    assert len(regions) == 9217
    domain = [(i, j) for i in range(25) for j in range(30)
              if any(e[i] >> j & 1 for e in regions)]
    n = len(domain)
    assert n == 478
    ordering = sorted(bytes(e[i] >> j & 1 for i, j in domain) for e in regions)
    assert len(set(ordering)) == len(regions)

    data = lzma.decompress(Path(__file__).with_suffix('.xz').read_bytes())
    assert sha256(data).hexdigest() == "3bf53f15d568bdae8e4382a0be6923fb6ef55924b36712f3164bf46013f87b13"
    assert len(data) == n * len(regions) and max(data) <= 17
    totals = []
    for k, indicator in enumerate(ordering):
        prices = data[k*n:(k+1)*n]
        assert all(not w or belongs for w, belongs in zip(prices, indicator))
        totals.append(sum(prices))
    assert min(totals) > 2300
    print("Triples, regions, cells", len(cases), len(regions), n, flush=True)
    print("Minimum and maximum of sums on E", min(totals), max(totals), flush=True)

    # Pack regions as independent 16-bit integers. Even a sum over all
    # 478 cells is <= 8126, so there is no carry between regions.
    assert n * max(data) + 1 < 65536
    table = [[0] * 30 for _ in range(25)]
    for k, (i, j) in enumerate(domain):
        padded = bytearray(2 * len(regions))
        padded[::2] = data[k::n]
        table[i][j] = int.from_bytes(padded, "little")
    ones = ((1 << (16 * len(regions))) - 1) // 65535
    high = ones * 0xff00
    total = eligible = 0
    tight = False
    for u, c in rectangles():
        total += 1
        if u & R:
            continue
        eligible += 1
        js = tuple(bits(c))
        s = sum(table[i][j] for i in bits(u) for j in js)
        assert not s & high, ("overpriced", u, c)
        if not tight and (s + ones) & high:
            tight = True
    assert (total, eligible) == (360905, 262930)
    print("Closed rectangles, eligible ones", total, eligible)
    print("Exact inequalities checked", eligible * len(regions))
    print("All costs <= 255. Is equality attained?", tight)


if __name__ == "__main__":
    verify()
