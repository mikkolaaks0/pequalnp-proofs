"""Exact integer and rational checks for OpenGoat a25d9d7549ed."""
from array import array
from hashlib import sha256
from pathlib import Path
import lzma
import sys
from collections import Counter, defaultdict
from functools import lru_cache

from RowEight import M, LINES, POINTS, bits, clear, close, code, rectangles

FIXED = code((0, 1, 5, 6, 13, 23))
BASE = code((2, 3, 5, 6))
OUTSTANDING = clear(1 << 3) & ~clear(BASE)
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]


def geometry():
    expected = [sum(1 << j for j in range(30)
                    if ((j//5*(r//5)+j%5)%5 == r%5 if j<25 else r//5 == j-25))
                for r in range(25)]
    assert list(M) == expected
    assert len(CELLS) == 600 and OUTSTANDING.bit_count() == 12
    yield 0, LINES
    yield from rectangles()
    yield POINTS, 0


@lru_cache(maxsize=32768)
def vector(c):
    return tuple(43*c.bit_count() - 200*(m & c).bit_count() for m in M)


def small_score(u,v,cu,cv):
    # q(3) is positive, as 3 belongs to BASE, U and V.
    # Substituting t=q(3)/norm turns 2t*q(3)-t^2*norm into q(3)^2/norm.
    a,b = u.bit_count(), v.bit_count()
    common = 4*a*b
    delta = 29561*common - 8580*5*(a*b + 4*b + 4*a)
    if delta <= 0:
        return False
    q = [x+y+z for x,y,z in zip(vector(clear(BASE)),vector(cu),vector(cv))]
    assert q[3] > 0
    return 8580*common*q[3]**2 < delta*sum(x*x for x in q)


def candidates():
    closed = [(s,c) for s,c in geometry() if s & (1<<3)]
    right = defaultdict(list)
    for v,cv in closed:
        if True:
            right[cv & OUTSTANDING].append((v,cv))

    @lru_cache(maxsize=None)
    def bins(need):
        return [r for mask, r in right.items() if mask & need == need]

    pairs = []
    for u,cu in closed:
        if not (True):
            continue
        need = OUTSTANDING & ~cu
        for group in bins(need):
            for v,cv in group:
                if (True) and small_score(u,v,cu,cv):
                    pairs.append((u,v))
    assert len(set(pairs)) == len(pairs)
    return sorted(pairs)


def demands(u,v):
    rows = (FIXED, BASE, u, v)
    cols = tuple(clear(s) for s in rows)
    d = [1-sum((s>>i & 1)*(c>>j & 1) for s,c in zip(rows,cols)) for i,j in CELLS]
    d.extend(3-sum(s>>i & 1 for s in rows) for i in range(25))
    return d


import PricePointA, PricePointB, PricePointC, PricePointE

COUNT = 104
WIDTH = 625
CAP = 1_000_000


def direct_bill(p, s):
    c = clear(s)
    return sum(p[600+i] for i in bits(s)) + sum(
        p[k] for k,(i,j) in enumerate(CELLS) if s >> i & 1 and c >> j & 1)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ordered = candidates()
    assert len(ordered) == 352
    assert {(v,u) for u,v in ordered} == set(ordered)
    assert sum(u.bit_count() <= 9 for u,v in ordered) == 350
    all_keys = {tuple(sorted(uv)) for uv in ordered}
    assert len(all_keys) == 176
    # Recheck the previously certified subfamilies. The smaller capped
    # denominator in those searches does not change any vector's bill.
    known = set()
    for part in (PricePointA, PricePointB, PricePointC, PricePointE):
        part.check()
        selected = {tuple(sorted(uv)) for uv in part.candidates()}
        assert not known & selected
        assert selected <= all_keys
        known.update(selected)
    assert len(known) == 72
    keys = sorted(all_keys - known)
    assert len(keys) == COUNT
    print("Combined cases, keys and load tests:", len(ordered), len(all_keys),
          360907 * len(all_keys))
    print("ordered cases and price vectors:", len(ordered), len(keys))
    raw = bytearray(COUNT * WIDTH * 4)
    planes = lzma.decompress(Path(__file__).with_name("PricePointAll0.xz").read_bytes())
    assert len(planes) == len(raw)
    size = COUNT * WIDTH
    for i in range(4):
        raw[i::4] = planes[i*size:(i+1)*size]
    assert sha256(raw).hexdigest() == "89e45f624e94aa2c06f50bfae552026336ebf537d2977f8597f96016d74803a1"
    prices = array("I")
    assert prices.itemsize == 4
    prices.frombytes(raw)
    if sys.byteorder == "big":
        prices.byteswap()
    assert max(prices) <= 79_000
    assert WIDTH * 79_000 < 1 << 31

    totals = []
    for h,(u,v) in enumerate(keys):
        p = prices[h*WIDTH:(h+1)*WIDTH]
        # Check the literal budget inequality, independently of the search.
        need = sum(direct_bill(p, s) for s in (FIXED, BASE, u, v))
        net = 3*sum(p[600:]) + sum(p[:600]) - need
        assert net == sum(x*z for x,z in zip(p,demands(u,v)))
        assert net >= 10_012_000
        totals.append(net)
    print("minimum and maximum net:", min(totals), max(totals))
    print("largest coordinate:", max(prices))

    # Integer lanes give the exact bill for every stored vector at once.
    packed = [sum(prices[h*WIDTH+j] << (32*h) for h in range(COUNT))
              for j in range(WIDTH)]
    table = [[0] * 30 for _ in range(25)]
    for k,(i,j) in enumerate(CELLS):
        table[i][j] = packed[k]
    lanes = ((1 << (32*COUNT))-1) // ((1 << 32)-1)
    bias = lanes * ((1 << 31) - 1 - CAP)
    top = lanes << 31
    checked = 0
    for s,c in geometry():
        value = sum(packed[600+i] for i in bits(s))
        value += sum(table[i][j] for i in bits(s) for j in bits(c))
        assert not ((value + bias) & top), s
        checked += 1
    assert checked == 360907
    print("eligible loads checked:", COUNT * checked)
    print("All eligible loads <= 1000000")


if __name__ == "__main__":
    check()
