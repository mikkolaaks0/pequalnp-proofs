"""Independent verifier for OpenGoat 2bce6ed6c794.

Run using Python 3.10+ without -O in the same directory as Price49A.py
and RowEight.py. Each branch has a separate set of numerical records.
"""
from array import array
from itertools import combinations
import sys

from Price49A import CAP, ROW, D, CELLS, WIDTH, A, B, clear, bits, area
from Price49A import starters, rectangles, data


def verify(prefix, pieces, digest, count, include, gain, allow_t):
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
            if not allow_t(t):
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
    # Enumerate four-point t directly. The task does not assume closure.
    expected = {sum(1<<i for i in rows)
                for rows in combinations([i for i in range(25) if i != 1], 4)
                if not any(((16809990 >> i) & 1) for i in rows)}
    assert len(groups) == 1 and groups[0][0] == 16809990
    assert ts == expected and len(expected) == 5985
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
    # OpenGoat 2bce6ed6c794. The t filter never restricts w.
    verify("Price48KJ", 4, "224655db48798bf35fbaaed2308db09ea775d1ab9b6ca0e77e93171af21258d3",
           5985, lambda s: s == 16809990, 48,
           lambda t: t.bit_count()==4 and not (t & 16809990))
