"""Check the affine images and the bounded cell prices for OpenGoat 4e5541c4b553.

Run with Python 3.10+ and assertions enabled, alongside RowEight.py,
SixShape.py and SixWeights.json. Grid bit 30*i+j denotes cell (i,j).
"""
from collections import Counter
import json
from pathlib import Path
from RowEight import M, LINES, code, bits, clear, rectangles
from SixShape import sixes, rows, M as ORIGINAL

def cells(r, c):
    return sum(c << (30*i) for i in bits(r))

BOARD = sum((LINES ^ a) << (30*i) for i,a in enumerate(M))
A = code((0,1,5,6,13,23))
B = code((1,3,7))

def residual(tup):
    e = BOARD
    for c in tup:
        r = rows(c)
        assert r & 1 and clear(r) == c and c
        assert r.bit_count()*c.bit_count() < 54
        e &= ~cells(r,c)
    return e

def images():
    # A and B have all the common clear columns of their row sets.
    # A plane automorphism sends such a box to another one of this form.
    answer = set()
    seen = 0
    for a in range(5):
        for b in range(5):
            for c in range(5):
                for d in range(5):
                    if (a*d-b*c)%5 == 0:
                        continue
                    for e in range(5):
                        for f in range(5):
                            def point(i):
                                y, x = divmod(i,5)
                                return ((a*x+b*y+e)%5 + 5*((c*x+d*y+f)%5))
                            s = code(point(i) for i in bits(A))
                            t = code(point(i) for i in bits(B))
                            if (s | t)&1:
                                continue
                            seen += 1
                            answer.add(cells(s,clear(s)) | cells(t,clear(t)))
    assert len(answer) == seen == 8160
    return sorted(answer)

def options():
    # Ignore all boxes that contain point zero and all those of area 54.
    count = 0
    groups = {}
    for r,c in rectangles():
        count += 1
        n = r.bit_count()*c.bit_count()
        if r & 1 or n >= 54:
            continue
        groups.setdefault(n,[]).append(cells(r,c))
    assert count == 360905
    return groups

def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    assert list(M) == list(ORIGINAL)
    data = json.loads(Path(__file__).with_name("SixWeights.json").read_text())
    sections = sorted(set(sixes()))
    assert set(data)=={','.join(map(str,t)) for t in sections}
    shifts = images()
    groups = options()
    print("Affine images and eligible boxes:",len(shifts),sum(map(len,groups.values())))
    tested = 0
    worst = 10**9
    caps = Counter()
    for tup in sections:
        e = residual(tup)
        key = ','.join(map(str,tup))
        k, removed = data[key]
        assert isinstance(k,int) and k>=0
        assert len(removed)==len(set(removed))
        assert all(isinstance(i,int) and (0<=i<750) and e>>i&1 for i in removed)
        y = e ^ code(removed)
        # One unit on the surviving cells and zero elsewhere.
        # No rectangle of area at most k can break the cap.
        for n,options_n in groups.items():
            if n>k:
                assert all((y&r).bit_count()<=k for r in options_n)
                tested += len(options_n)
        least = y.bit_count() - max((y&im).bit_count() for im in shifts)
        assert least > 6*k
        worst = min(worst, least-6*k)
        caps[k] += 1
    print("Tuples and individual large-box checks:",len(sections),tested)
    print("Price caps:",sorted(caps.items()))
    print("Image checks:",len(sections)*len(shifts))
    print("Minimum surplus:",worst)

if __name__=="__main__":
    verify()
