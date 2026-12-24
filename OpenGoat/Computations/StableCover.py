"""An integer check of all pivots of weight 252 in OpenGoat f0819723c1f1.

Use Python 3.10+ without -O. Companion files are WeightedErase.py
and StableCover.json. The computation does not need a numerical solver.
"""
from pathlib import Path
from hashlib import sha256
import json

from WeightedErase import M, ALL, bits, weight


def common(rows):
    a = ALL
    for i in bits(rows):
        a &= ~M[i]
    return a


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw = Path(__file__).with_suffix('.json').read_bytes()
    assert sha256(raw).hexdigest() == "471249d745f3620287a1a4219af465d393aaa4a5ef1f6245fe688c79d9732d34"
    data = json.loads(raw)
    assert len(data) == 37
    cells = [(i,j) for i in range(25) for j in range(30) if weight(i,j)]
    assert len(cells) == 441 and sum(weight(*x) for x in cells) == 2619
    assert all(i and not (M[i] >> j) & 1 for i,j in cells)
    prices = [[0]*30 for _ in range(25)]
    totals = []
    for h,(r,c,p) in enumerate(data):
        assert len(p) == len(cells)
        assert all(type(v) is int and 0 <= v < (1<<32)//len(cells) for v in p)
        for (i,j),v in zip(cells,p):
            if (r >> i)&1 and (c >> j)&1:
                assert v == 0
            prices[i][j] += v << (32*h)
        assert sum(p) > 10_000_000
        totals.append(sum(p))

    # Obtain the closures as a set of intersections over nonzero rows.
    masks = {ALL}
    for b in M[1:]:
        masks.update([c & ~b for c in masks])
    assert len(masks) == 283656
    scores = [[weight(i,j) for j in range(30)] for i in range(25)]
    pivots = []
    eligible = stable = above = 0
    maximum = 0
    for c in masks:
        rows = [i for i in range(1,25) if not M[i] & c]
        r = sum(1<<i for i in rows)
        assert common(r) == c
        cols = list(bits(c))
        g = sum(scores[i][j] for i in rows for j in cols)
        if g >= 233:
            for i in rows:
                if common(r ^ (1<<i)) == c:
                    stable += 1
                    assert g <= 261
                    assert g - sum(scores[i][j] for j in cols) <= 232
        if g == 252:
            pivots.append((r,c))
        if g > 262:
            above += 1
            continue
        eligible += 1
        # A packed sum has one 32-bit lane per price vector. Each lane
        # sums at most 441 nonzero values and cannot overflow by the
        # per-coordinate check above. Extract and check every lane.
        packed = sum(prices[i][j] for i in rows for j in cols)
        for h in range(len(data)):
            v = (packed >> (32*h)) & 0xFFFFFFFF
            assert v <= 1_000_000
            maximum = max(maximum, v)

    assert sorted(pivots) == [(r,c) for r,c,p in data]
    assert stable == 7092 and above == 54 and eligible == 283602
    print("Pivots, stable erasures, eligible closed sets:",len(pivots),stable,eligible)
    print("Min and max residual demand:",min(totals),max(totals))
    print("All loads checked, largest load:",eligible*len(data),maximum)
    print("All conditions verified")


if __name__ == "__main__":
    verify()
