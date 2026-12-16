"""Pair-first audit of the 45 restricted incidence systems (OpenGoat 08ccc50f6d90).

Here both omitted vertices are fixed at zero BEFORE elimination. This
also handles the row-dependent masks and reports counts even for targets
unrelated to the first failure. No precomputed decoder lists are needed.
"""
from fractions import Fraction
from itertools import product
from ternary_codes import CODES, triples

PAIRS = ((0,16), (7,16), (16,20))


def counts(code, pair, examples=False):
    edges = triples(code)
    keep = [j for j in range(21) if j not in pair]
    assert len(keep) == 19
    r = [[Fraction(j in t) for j in keep] +
         [Fraction(i == j) for j in range(18)] for i, t in enumerate(edges)]
    pivots = []
    for c in range(19):
        k = len(pivots)
        z = next((z for z in range(k,18) if r[z][c]), None)
        if z is None:
            continue
        r[k], r[z] = r[z], r[k]
        lead = r[k][c]
        r[k] = [x/lead for x in r[k]]
        for j in range(18):
            if k != j:
                a = r[j][c]
                r[j] = [x-a*y for x,y in zip(r[j],r[k])]
        pivots.append(c)
    free = sorted(set(range(19))-set(pivots))
    rank = len(pivots)
    assert all(not any(row[:19]) for row in r[rank:])
    for row in r:
        # Row operations transform [A|I] to [UA|U].
        for j,v in enumerate(keep):
            assert row[j] == sum(row[19+i] for i,t in enumerate(edges) if v in t)
    totals = [0]*18
    failures = [[] for _ in edges]
    for u in product((-1,0,1), repeat=len(free)):
        shifts = [sum(row[j]*v for j,v in zip(free,u)) for row in r]
        for i in range(18):
            residual = [row[19+i]-shift for row,shift in zip(r,shifts)]
            if any(residual[rank:]):
                failures[i].append((u,"inconsistent"))
                continue
            bad = next((j for j in range(rank) if residual[j] not in (-1,0,1)), None)
            if bad is not None:
                failures[i].append((u,keep[pivots[bad]],str(residual[bad])))
                continue
            w = [0]*21
            for j, v in zip(free,u):
                w[keep[j]] = v
            for j, v in zip(pivots,residual):
                w[keep[j]] = int(v)
            assert all(-1 <= v <= 1 for v in w) and not any(w[j] for j in pair)
            assert all(sum(w[v] for v in e) == int(i == j) for j,e in enumerate(edges))
            totals[i] += 1
    assert all(n+len(f) == 3**len(free) for n,f in zip(totals,failures))
    if examples:
        i = totals.index(0)
        print(pair, "first failure", i, "free", [keep[j] for j in free],
              "assignment, vertex, forced value:", failures[i])
    return totals


def scan():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Pairs in order", PAIRS)
    print("Column t gives the number of bounded solutions for unit target t (0..17)")
    for code in CODES:
        for pair in PAIRS:
            row = counts(code, pair)
            print(code, *pair, ":", *row)
    print("Failures on the full rank mask 01040662")
    for pair in PAIRS:
        counts("01040662", pair, True)


if __name__ == "__main__":
    scan()
