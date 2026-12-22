"""An independent check of the minimum and its uniqueness for e23a5ec31b1a.

Use Python 3.10+ and assertions enabled with RowEight.py. The main
calculation uses inner products of columns instead of 25 row sums.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from RowEight import M, bits, clear, close, code

BASE = code((2, 3, 5, 6))
START = code((0, 3, 8, 19))
LEFT = clear(1 << 3) & ~clear(BASE)


def gram_check():
    weights = [[-157 if m >> j & 1 else 43 for m in M] for j in range(30)]
    for j in range(30):
        for k in range(30):
            inner = sum(x*y for x,y in zip(weights[j], weights[k]))
            assert inner == 225 + 200000*(j == k) - 40000*(j//5 == k//5)


def projection(cu,cv):
    hits = Counter(j for c in (clear(BASE),cu,cv) for j in bits(c))
    groups = Counter()
    for j,n in hits.items():
        assert not M[3] >> j & 1
        groups[j//5] += n
    a = sum(hits.values())
    norm = (225*a*a + 200000*sum(n*n for n in hits.values())
            - 40000*sum(t*t for t in groups.values()))
    assert a > 0 and norm > 0
    return F((43*a)**2,norm)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    gram_check()
    vmax = close(LEFT & ~clear(START))
    assert vmax == code((1,3,4,11,13,16,17,22))
    # Start with a concrete upper bound, not a purported minimum.
    example = (code((0,3,8,10,14,19)), code((3,4,11,13,16,17)))
    best = F(35,12) + projection(clear(example[0]), clear(example[1]))
    argmin = []
    total = checks = 0
    possible = list(bits(vmax & ~(1 << 3)))
    for k in range(8):
        for t in combinations(possible,k):
            v = code((3,*t))
            cv = clear(v)
            umax = close(LEFT & ~cv)
            if START & ~umax:
                continue
            other = list(bits(umax & ~START))
            for n in range(len(other)+1):
                total += comb(len(other),n)
                initial = 5*(F(1,4) + F(1,min(9,4+n)) + F(1,1+k))
                if initial > best:
                    continue
                for extra in combinations(other,n):
                    u = START | code(extra)
                    cu = clear(u)
                    assert not LEFT & ~(cu | cv)
                    checks += 1
                    score = initial + projection(cu,cv)
                    if score < best:
                        best, argmin = score, []
                    if score == best:
                        argmin.append((u,v))
    assert total == 2122558 and checks == 1069
    assert best == F(7073087,2052300) and argmin == [example]
    print("Verified 900 Gram entries.")
    print("Minimum:", best)
    print("Number of minimizers:", len(argmin))
    print("Unique pair:", [list(bits(z)) for z in argmin[0]])


if __name__ == "__main__":
    check()
