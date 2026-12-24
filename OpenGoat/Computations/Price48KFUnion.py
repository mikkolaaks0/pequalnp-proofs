"""Check the shape split used to combine the two children of 6ae097aeddb9.

Run this together with Price48KE.py and Price48KF.py. No solver is used.
"""
from collections import Counter
from itertools import combinations
from Price49A import CELLS, ROW, D, area, clear, rectangles, starters
from RowEight import code


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    seeds = [s for s in starters() if s.bit_count() == 3]
    assert set(seeds) == {code((1,i,j)) for i,j in
                          combinations((2,4,10,11,15,22,24),2)}
    assert len(seeds) == 21 and len(CELLS) == D.bit_count() == 501
    blocks = [(t,t.bit_count(),c.bit_count(),area(t,c))
              for t,c in rectangles() if not t & ROW]
    counts = Counter()
    for s in seeds:
        c = clear(s)
        a = area(s,c)
        assert not a & ~D and c.bit_count() in (14,15)
        d = D & ~a
        for t,h,w,b in blocks:
            if (d & b).bit_count() != 48:
                continue
            e = d & ~b
            assert e != d
            assert (c.bit_count(),e.bit_count()) in ((14,425),(15,423))
            four = h == 4 and w == 12
            other = (h,w) in ((5,10),(6,8),(6,9))
            assert (h <= 6 and h != 3) == (four or other)
            if four or other:
                assert (b & ~d).bit_count() == h*w-48
                counts[h,w] += 1
    print("Pairs by shape:",sorted(counts.items()))
    assert counts[4,12] == 14349
    assert sum(counts.values())-counts[4,12] == 17959
    print("Parent pairs checked:",sum(counts.values()))


if __name__ == "__main__":
    check()
