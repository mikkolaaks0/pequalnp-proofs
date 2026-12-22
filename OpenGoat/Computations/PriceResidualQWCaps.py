"""Classify the twenty remaining cases of the 1/25 price cap.

Run after PriceResidualQS.py and PriceResidualQW.py. For four masks the
file contains a replacement price vector. For the other sixteen it gives
fractional partial covers with a rigorous deficit allowance.
"""
from pathlib import Path
from hashlib import sha256
from struct import iter_unpack
import json
import lzma
from PriceResidualQS import CAP, BOUND, MASK, CELLS, INDEX
from PriceResidualQW import data
from RowEight import rectangles, bits, clear, close


def verify_caps():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw = lzma.decompress(Path(__file__).with_name("PriceResidualQW3.xz").read_bytes())
    assert sha256(raw).hexdigest() == "68fbcccf2add5fecfc9c80f3c03b69a1dbc367058ac80e3c646f0251b1997494"
    entry = json.loads(raw)
    prices = {int(z): p for z,p in entry["prices"].items()}
    covers = {int(z): p for z,p in entry["covers"].items()}
    exceptions = {z for z,*p in iter_unpack("<601I",data()) if max(p)>BOUND}
    assert len(exceptions) == 20 and len(prices) == 4 and len(covers) == 16
    assert set(prices) | set(covers) == exceptions
    E = {(i,j) for i,m in enumerate(MASK) for j in bits(m)}
    D = {z: E - {(i,j) for i in bits(z) for j in bits(clear(z))} for z in exceptions}
    for z,p in prices.items():
        assert len(p) == 600 and all(type(x) is int and 0 <= x <= BOUND for x in p)
        assert sum(p[INDEX[x]] for x in D[z]) == sum(p) > 10 * CAP
        print("Additional capped witness:", z, sum(p))
    packed = [sum(v << (32*i) for i,v in enumerate(row)) for row in zip(*prices.values())]
    assert 600 * BOUND < (1<<31)
    one = sum(1 << (32*i) for i in range(len(prices)))
    bias = one * ((1<<31)-1-CAP)
    count = 0
    for u,c in rectangles():
        load = sum(packed[INDEX[i,j]] for i in bits(u) for j in bits(c))
        assert not (load+bias)&(one<<31)
        count += 1
    assert count == 360905
    N = 10**9
    costs = []
    used = 0
    for z,records in covers.items():
        hits = {x: 0 for x in D[z]}
        total = 0
        for u,m in records:
            assert type(u) is int and type(m) is int and 0 < u < (1<<25) and m > 0
            c = clear(u)
            assert c and close(c) == u
            total += m
            used += 1
            for i in bits(u):
                for j in bits(c):
                    if (i,j) in hits:
                        hits[i,j] += m
        gap = sum(max(0,N-a) for a in hits.values())
        cost = 25*total + gap
        assert cost <= 25*N*10
        costs.append(cost)
        print("Cap excluded:", z, total, gap, cost)
    print("Capped cases:", 3137-len(covers))
    print("Excluded cases:", len(covers))
    print("Fractional blocks, maximum scaled cost:", used, max(costs))


if __name__ == "__main__":
    verify_caps()
