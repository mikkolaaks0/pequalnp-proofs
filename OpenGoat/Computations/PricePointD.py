"""Sharp minimum with U containing points 0,3,8,19. OpenGoat e23a5ec31b1a.

Use Python 3.10+ without -O. This standalone check uses the affine
formula and exact rational arithmetic. No numerical solver is used.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb

ROWS = range(25)
COLS = range(30)
BASE = frozenset((2,3,5,6))
START = frozenset((0,3,8,19))
TARGET = F(29561,8580)
BEST = F(7073087,2052300)


def weight(i,j):
    hit = (j//5*(i//5) + j%5) % 5 == i%5 if j < 25 else i//5 == j-25
    return -157 if hit else 43


def clear(rows):
    return {j for j in COLS if all(weight(i,j) == 43 for i in rows)}


def rows(cols):
    return {i for i in ROWS if all(weight(i,j) == 43 for j in cols)}


def interval(lo,hi,k):
    assert lo <= hi
    return (lo.union(p) for p in combinations(sorted(hi-lo), k-len(lo)))


def base_score(x,y):
    return 5*(F(1,4) + F(1,min(9,x)) + F(1,y))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cb = clear(BASE)
    outstanding = clear({3}) - cb
    must = outstanding - clear(START)
    assert must == {0,5,7,22,26}
    vmax = rows(must)
    assert vmax == {1,3,4,11,13,16,17,22}
    assert 21 not in vmax and BEST - TARGET == F(26453,24456575)
    total = tested = closed = 0
    best, witness = None, None
    omitted = []
    for y in range(1,len(vmax)+1):
        for v in interval({3},vmax,y):
            cv = clear(v)
            umax = rows(outstanding - cv)
            assert START <= umax
            for x in range(len(START),len(umax)+1):
                count = comb(len(umax)-len(START),x-len(START))
                total += count
                initial = base_score(x,y)
                if initial > BEST:
                    omitted.append(initial)
                    continue
                for u in interval(START,umax,x):
                    tested += 1
                    cu = clear(u)
                    assert outstanding <= cu | cv
                    # Multiplicity matters when columns occur in two or three sets.
                    q = [sum(weight(i,j) for c in (cb,cu,cv) for j in c)
                         for i in ROWS]
                    den = sum(qi**2 for qi in q)
                    assert q[3] > 0
                    t = F(q[3],den)
                    value = initial + 2*t*q[3] - sum((t*qi)**2 for qi in q)
                    assert value == initial + F(q[3]**2,den)
                    assert value >= BEST
                    if rows(cu)==u and rows(cv)==v:
                        closed += 1
                    if best is None or value < best:
                        best, witness = value, (u,v,q[3],den)
    assert total == 2122558 and tested == 1069 and closed == 628
    assert min(omitted) == F(125,36) > BEST
    assert best == BEST > TARGET
    u,v,q3,den = witness
    assert u == {0,3,8,10,14,19} and v == {3,4,11,13,16,17}
    assert rows(clear(u)) == u and rows(clear(v)) == v
    assert (q3,den) == (1204,2736400)
    print("Pairs in the enlarged domain:", total)
    print("Direct projection checks and closed subcases:", tested, closed)
    print("Exact minimum:", best)
    print("Gap above threshold:", best-TARGET)
    print("Attained by", sorted(u), sorted(v))
    print("Ordered pairs below the threshold:", 0)


if __name__ == "__main__":
    main()
