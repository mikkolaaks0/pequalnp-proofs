"""Relative closures and base-18 score filters, OpenGoat 43d62c9c2ab8.

Use with ag25_uniform.py in the same folder. D there is the set E here.
A row set is represented by its 25-bit integer with original indices.
"""
from ag25_uniform import code, bits, rows, columns, MASKS, D, INDEX

E = D
DROP = 1 << 18
BASE = ((1 << 25)-1) ^ DROP
FULL = (1 << 30)-1
CLEAN = tuple(code(j for a,j in E if a == i) for i in range(25))
PACKED = (
    "60f7f4db5af429b424347cd96dddb124016a0032a365e359a5137943ae052350ebcc89f1a9a7"
    "83ba408e587ffaa81cd1bff6cdd7fc96364b62a2223ea5b37fd861d4433e3f0a7aa6e3735500"
    "54b3f7e7cb3cf5ed9bd0877f9a5bfcd9547a95cc7b8676c99fabd0d3dba11c304dd62711d7b8"
    "95c9cc5de0cf5b79b29cafdfeb18580cd3f7f96025da298b6b34e78a5d3c42bde80d17d9fb3c"
    "727d114a7786eba507fd4e2ca808f5e79f9676462cae5254aa750d73799505d6bb462c6896b3"
    "02e878a671323bfab21e3a424ada903e1b76193c903f330eb4448790d103c33cee5afa07e597"
    "727ed73ff8080f6c3c71df8d8f2eb7593c4527d"
)
WEIGHTS = tuple(int(PACKED,16) // 18**k % 18 for k in range(len(E)))


def relative():
    # Closed sets on the retained rows are exactly the intersections
    # of column zero sets on those rows, including the empty intersection.
    family = {BASE}
    for j in range(30):
        allowed = rows(1 << j)
        family.update({r & allowed for r in family})
    return family


def boxes():
    for s in relative():
        c = columns(s)
        assert s == rows(c) & BASE
        # The second branch supplies c itself as the generator.
        assert s.bit_count() <= 7 or c.bit_count() <= 6
        yield s, c


def gain(s,c):
    return sum((c & CLEAN[i]).bit_count() for i in bits(s))


def indices(s,c):
    return [INDEX[i,j] for i in bits(s) for j in bits(c & CLEAN[i])]


def score(s,c):
    return sum(WEIGHTS[k] for k in indices(s,c))


def check_interval(lo=2138272, hi=2621632):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(E) == 475 and E == sorted(set(E))
    assert all(i != 18 for i,j in E)
    assert sum(WEIGHTS) == 3409
    # First implementation: generate the full family by intersections.
    family = relative()
    closed = {s for s in family if lo <= s <= hi}
    good = {}
    passed_area = 0
    for s in closed:
        c = columns(s)
        assert s.bit_count() <= 7 or c.bit_count() <= 6
        assert rows(c) & BASE == s
        m = gain(s,c)
        if m < 19:
            continue
        passed_area += 1
        w = score(s,c)
        if w > 308:
            good[s] = (c,m,w)
    # Independent direction: scan all integer keys, reconstruct columns
    # via forbidden bits and check every extra row, including indices
    # outside the interval. Use full E order and successive divisions.
    direct = set()
    filtered = {}
    d = int(PACKED,16)
    digits = []
    for _ in E:
        d,r = divmod(d,18)
        digits.append(r)
    assert d == 0 and tuple(digits) == WEIGHTS
    for s in range(lo,hi+1):
        if s & DROP:
            continue
        c = FULL
        for i in bits(s):
            c &= ~MASKS[i]
        if any(not (mask & c) for i,mask in enumerate(MASKS)
               if i != 18 and not (s >> i & 1)):
            continue
        direct.add(s)
        assert s.bit_count() <= 7 or c.bit_count() <= 6
        hit = [v for (i,j),v in zip(E,digits) if s >> i & 1 and c >> j & 1]
        if len(hit) >= 19 and sum(hit) > 308:
            filtered[s] = (c,len(hit),sum(hit))
    assert direct == closed and filtered == good
    print("All relative sets", len(family), "interval size", hi-lo+1)
    print("closed",len(closed),"area at least 19",passed_area,"hot",len(good))
    print("row mask, column mask, residual area, digit sum")
    for s in sorted(good):
        print(s,*good[s])


if __name__ == "__main__":
    check_interval()
