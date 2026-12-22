"""Exact integer verifier for OpenGoat 81e482a7cdea (row 4 present).

Run with Python 3.10+ and assertions enabled, alongside RowEight.py and
the Price49A*.xz records. All tests are independent of the price search.
"""
from array import array
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import lzma
import sys

from RowEight import M, LINES, bits, code, close, clear, rectangles

ROW = 1 << 1
A = code((0, 1, 5, 6, 13, 23))
B = code((1, 3, 7))
CAP = 1_000_000


def area(u, c):
    """The row-major 750-bit mask of B(u), with c = clear(u)."""
    return sum(c << (30 * i) for i in bits(u & ~ROW))


D = sum((LINES ^ M[i]) << (30*i) for i in range(25) if i != 1)
D &= ~area(A, clear(A)) & ~area(B, clear(B))
CELLS = list(bits(D))
WIDTH = len(CELLS) + 25 + 30


def starters():
    # Test every subset containing point 1, including the singleton.
    for k in range(8):
        for v in combinations([2, 4, 10, 11, 15, 22, 24], k):
            s = code((1, *v))
            c = clear(s)
            if c and close(c) == s:
                yield s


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


def verify(prefix, pieces, digest, count, include, gain):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(CELLS) == 501 and WIDTH == 556
    raw = data(prefix, pieces, digest, count)
    weights = array('I')
    assert weights.itemsize == 4
    weights.frombytes(raw)
    if sys.byteorder == "big":
        weights.byteswap()
    assert max(weights) * WIDTH < 1 << 31

    # Every closed rectangle is an intersection of per-point clear sets.
    # Filter out *all* rectangles containing row 1 before testing t or w.
    rects = sorted((u, c, area(u, c)) for u, c in rectangles() if not u & ROW)
    assert len(rects) == 262930
    groups, ts, totals, checked, pos = [], set(), [], 0, 0
    for s in sorted(filter(include, starters())):
        d = D & ~area(s, clear(s))
        first = pos
        eligible = 0
        for t, ct, bt in rects:
            q = (d & bt).bit_count()
            if q <= gain:
                eligible += 1
            if q != gain:
                continue
            e = d & ~bt
            ts.add(t)
            p = weights[pos*WIDTH:(pos+1)*WIDTH]
            assert pos < count
            # This support test makes the later sum over all of B(w)
            # equal to the sum over its intersection with e.
            assert all(not x or (e >> v) & 1 for v, x in zip(CELLS, p))
            rows = (A, B, s, t)
            cols = (clear(A), clear(B), clear(s), ct)
            total = sum(p[:501])
            for i in range(25):
                total += max(0, 3 - sum((r >> i) & 1 for r in rows)) * p[501+i]
            for j in range(30):
                total += max(0, 3 - sum((c >> j) & 1 for c in cols)) * p[526+j]
            assert total > 10 * CAP, (s, t, total)
            totals.append(total)
            pos += 1
        groups.append((s, d, first, pos))
        checked += (pos - first) * eligible
    assert pos == count
    print("s, pairs, distinct t:", len(groups), pos, len(ts))
    print("pairs per s:", [hi-lo for _, _, lo, hi in groups])
    print("minimum and maximum demand:", min(totals), max(totals))

    # Coordinate j is one integer with one unsigned 32-bit lane per pair.
    # The bound on max(weights) prevents carries in every sum, even
    # after adding the bias. Lane bit 31 is then set iff load > CAP.
    one = ((1 << (32*count)) - 1) // ((1 << 32) - 1)
    bias = one * ((1 << 31) - 1 - CAP)
    top = one << 31
    packed = []
    for j in range(WIDTH):
        v = bytearray(4*count)
        for k in range(4):
            v[k::4] = raw[4*j+k::4*WIDTH]
        packed.append(int.from_bytes(v, 'little'))
    by_cell = dict(zip(CELLS, packed))
    intervals = [(s, d, ((1 << (32*(hi-lo))) - 1) << (32*lo))
                 for s, d, lo, hi in groups]
    for w, cw, bw in rects:
        load = sum(by_cell[k] for k in bits(bw & D))
        load += sum(packed[501+i] for i in bits(w))
        load += sum(packed[526+j] for j in bits(cw))
        high = (load + bias) & top
        if high:
            for s, d, mask in intervals:
                if high & mask:
                    assert (d & bw).bit_count() > gain, (s, w)
    print("eligible loads checked:", checked)
    print("All eligible loads <=", CAP)


if __name__ == "__main__":
    verify("Price49A", 2, "6db778690378ecca88908014f70cecf994f25fa61c1bf8e8440754bff22961e1",
           1757, lambda s: s >> 22 & 1 and not (s >> 2 & 1) and s >> 4 & 1, 49)
