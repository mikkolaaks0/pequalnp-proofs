"""Exact two-level pricing for OpenGoat 7a5968224f10.

Run python -B PriceColumnHG.py with assertions enabled in this directory.
Only RowEight.py and the companion XZ data are needed.
"""
from array import array
from hashlib import sha256
from pathlib import Path
import lzma
import sys
from RowEight import M, LINES, bits, code, clear, rectangles

WIDTH = 655
CAP = 1_000_000
COUNT = 4153
FIXED = [code(rows) for rows in [(0,1,5,6,13,23), (3,20,)]]
CELLS = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]
INDEX = dict(zip(CELLS, range(600)))


def inside(u,c):
    for i in bits(u):
        for j in bits(c):
            yield INDEX[i,j]
        yield 600+i
    for j in bits(c):
        yield 625+j


def demand(rows):
    # Remove the third block on the specified columns.
    mask = code((0,1,5,6,12,14,15,16,17,19,22,24,26,29,))
    d = [int(not ((mask >> j) & 1 and not M[i] & mask))
         for i, j in CELLS] + [0]*55
    for u in rows:
        for i in inside(u,clear(u)):
            d[i] = max(0, d[i] - 1)
    return d


def data(prefix, pieces, digest, count):
    # Each part has four byte planes of equal length, from low to high.
    raw = bytearray()
    for part in range(pieces):
        z = Path(__file__).with_name(f'{prefix}{part}.xz')
        q = lzma.decompress(z.read_bytes())
        assert len(q) % (4 * WIDTH) == 0
        n = len(q) // 4
        d = bytearray(len(q))
        for i in range(4):
            d[i::4] = q[i*n:(i+1)*n]
        raw.extend(d)
    assert len(raw) == count * WIDTH * 4
    assert sha256(raw).hexdigest() == digest
    return raw


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(INDEX) == 600
    # Reconstruct the stated residual directly as a separate test.
    assert clear(FIXED[1]).bit_count() == 19
    pair = code((0,1,5,6,12,14,15,16,17,19,22,24,26,29,))
    rows = sum(1<<i for i in range(25) if not M[i] & pair)
    assert clear(rows) == pair
    assert rows == code((3,14,17,))
    assert clear(FIXED[0]) == code((2,4,7,8,12,19,23,24,28))
    raw = data("PriceColumnHG", 3, "4cc592448079be29b2763051888afade78f78c762f8055b70aa642807b33e37d", COUNT + 4)
    weights = array("I")
    assert weights.itemsize == 4
    weights.frombytes(raw)
    if sys.byteorder == "big":
        weights.byteswap()
    p, root = weights[:WIDTH], weights[WIDTH:2*WIDTH]
    mixture = weights[2*WIDTH:4*WIDTH]
    assert not any(mixture[848:])
    d = demand(FIXED)
    assert sum(d[:600]) == 475 and sum(d[600:]) == 0
    assert all(v or not (x or y) for v,x,y in zip(d,p,root))
    assert not any(d[600:]) and set(d[:600]) <= {0, 1}
    remaining = set(CELLS)
    for r in FIXED + [rows]:
        remaining.difference_update((a,b) for a in bits(r) for b in bits(clear(r)))
    assert remaining == {c for c, active in zip(CELLS,d) if active}
    lower = sum(z*x for z,x in zip(d,p))
    total = sum(z*x for z,x in zip(d,root))
    rects = list(rectangles())
    assert len(rects) == 360905
    chosen = dict(zip(mixture[:848:2],mixture[1:848:2]))
    assert len(chosen) == 424
    covers = [0] * WIDTH
    support = 0
    exceptional = []
    for u,c in rects:
        ids = list(inside(u,c))
        if u in chosen:
            support += 1
            for j in ids:
                covers[j] += chosen[u]
        assert sum(p[j] for j in ids) <= 10**9
        if 11 * sum(root[j] for j in ids) >= total:
            exceptional.append(u)
    assert support == 424 and all(a >= b*10**9 for a,b in zip(covers,d))
    upper = sum(chosen.values())
    assert lower == 10409890942 and upper == 10409891370 < 11*10**9
    print("Root fractional interval in billionths:", lower, upper)
    assert len(exceptional) == COUNT
    print("Root price and number of second-level vectors:", total, len(exceptional))

    weights = weights[4*WIDTH:]
    raw = raw[4*4*WIDTH:]
    assert max(weights)*WIDTH < 1<<31
    demands = []
    for h,u in enumerate(sorted(exceptional)):
        y = weights[h*WIDTH:(h+1)*WIDTH]
        after = demand(FIXED + [u])
        assert all(z or not p for z,p in zip(after,y))
        val = sum(z*p for z,p in zip(after,y))
        assert val > 10 * CAP
        demands.append(val)
    print("minimum and maximum demand:", min(demands), max(demands))

    # Lane order is the increasing row mask of the first rectangle.
    # This second test allows every closed rectangle, including repeats.
    one = ((1 << (32*COUNT))-1)//((1<<32)-1)
    bias = one * ((1 << 31)-1-CAP)
    top = one << 31
    packed = []
    for j in range(WIDTH):
        v = bytearray(4*COUNT)
        for k in range(4):
            v[k::4] = raw[4*j+k::4*WIDTH]
        packed.append(int.from_bytes(v, "little"))
    for u,c in rects:
        cost = sum(packed[j] for j in inside(u,c))
        assert not (cost + bias) & top, u
    print("eligible loads checked:", COUNT*len(rects))
    print("All eligible loads <=", CAP)


if __name__ == "__main__":
    check()
