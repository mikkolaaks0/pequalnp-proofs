"""Integer verification for OpenGoat 7975dd4474a6 and the associated cases.

Run Python 3.10+ without -O. Keep RowEight.py, RowEight.xz and the four
WideEight*.xz data files here. No third-party packages are required.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import lzma

from RowEight import M, POINTS, LINES, R, bits, code, clear, close, rectangles

DIGEST = "34e0fd9e97c7ed13b3516a0acb32c66eeab111113f9e4da16c5c50852ee62328"


def cases():
    fixed = (code((0, 1, 5, 6, 13, 23)), code((2, 3, 5, 6)))
    seed = R | (1 << 20)
    As = [seed | code(t) for t in combinations(bits(POINTS ^ seed), 3)]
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
            # Verify these rather than use them as extra filters.
            assert not a & (1 << 5)
            assert a == close(ca) and b == close(cb)
            assert min(ca.bit_count(), cb.bit_count()) >= 4
            assert j.bit_count() in (6, 7)
            e = [LINES ^ v for v in M]
            for u in (*fixed, a, b, h):
                c = clear(u)
                for i in bits(u):
                    e[i] &= ~c
            assert e[8] == 0
            yield a, b, h, j.bit_count(), tuple(e)


def support(es):
    used = [0]*25
    for e in es:
        for i, mask in enumerate(e):
            used[i] |= mask
    return [(i, j) for i in range(25) for j in bits(used[i])]


def encode(e, domain):
    return bytes(e[i] >> j & 1 for i, j in domain)


def assemble():
    all_regions, old_regions = set(), set()
    triples, sizes, branch16, branch621 = set(), Counter(), [], []
    for a, b, h, size, e in cases():
        assert (a, b, h) not in triples
        triples.add((a, b, h))
        sizes[size] += 1
        all_regions.add(e)
        if a >> 3 & 1:
            old_regions.add(e)
        if a >> 16 & 1:
            branch16.append(e)
        if not (a >> 3 & 1 or a >> 16 & 1) and (a >> 6 & 1 or a >> 21 & 1):
            branch621.append(e)
    assert sizes == {6: 851, 7: 43928}
    assert (len(triples), len(all_regions), len(old_regions)) == (44779, 44528, 9217)
    print("Triples by J size", dict(sorted(sizes.items())))
    print("Row 16 branch, triples and regions", len(branch16), len(set(branch16)))
    print("Rows 6 or 21 branch, triples and regions", len(branch621), len(set(branch621)))
    domain, old_domain = support(all_regions), support(old_regions)
    n = len(domain)
    assert (n, len(old_domain)) == (480, 478)
    old_idx = [domain.index(x) for x in old_domain]
    old = sorted((encode(e, old_domain), encode(e, domain)) for e in old_regions)
    base = Path(__file__).parent
    prices = lzma.decompress((base / "RowEight.xz").read_bytes())
    assert len(prices) == 478 * len(old)
    records = {}
    for k, (_, region) in enumerate(old):
        p = bytearray(n)
        for t, j in enumerate(old_idx):
            p[j] = prices[478*k+t]
        records[region] = bytes(p)
    new = sorted(encode(e, domain) for e in all_regions - old_regions)
    extra = b"".join(lzma.decompress((base / f"WideEight{j}.xz").read_bytes()) for j in range(4))
    assert len(extra) == len(new)*n
    for k, region in enumerate(new):
        assert region not in records
        records[region] = extra[n*k:n*(k+1)]
    assert len(records) == len(all_regions)
    assert all(encode(e, domain) in records for e in all_regions)
    data = b"".join(records[k] for k in sorted(records))
    assert sha256(data).hexdigest() == DIGEST
    assert max(data) <= 255 and n * max(data) + 1 < 65536
    for region, p in records.items():
        assert all(not w or belongs for w, belongs in zip(p, region))
        assert sum(p) > 2300
    totals = [sum(w) for w in records.values()]
    print("Regions, min and max totals, max cell", len(records), min(totals), max(totals), max(data), flush=True)
    for name, group in (("row 16", branch16), ("row 6 or 21", branch621)):
        print("Min total in", name, min(sum(records[encode(e, domain)]) for e in set(group)), flush=True)
    return domain, data


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    domain, data = assemble()
    n = len(domain)
    size = len(data) // n
    # Positions off the union of the residuals have zero price.
    # No addition carries between the independently packed 16-bit digits.
    table = [[0] * 30 for _ in range(25)]
    for k, (i, j) in enumerate(domain):
        padded = bytearray(2 * size)
        padded[::2] = data[k::n]
        table[i][j] = int.from_bytes(padded, "little")
    ones = ((1 << (16*size)) - 1) // 65535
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
    print("Exact inequalities checked", eligible * size)
    print("All costs <= 255. Is equality attained?", tight)


if __name__ == "__main__":
    verify()
