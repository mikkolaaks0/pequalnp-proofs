"""Audit the shared-column reduction and its affine transport over F_5.

Run with Python assertions enabled. Pass --full to repeat the independent
integer checks from the individual certificates, one at a time.
"""
from collections import Counter
import itertools
from importlib import import_module
import sys
from RowEight import M, bits, code, clear

A = code((0, 1, 5, 6, 13, 23))
CA = clear(A)
assert tuple(bits(CA)) == (2, 4, 7, 8, 12, 19, 23, 24, 28)
OPENINGS = {
    263328: [[4,"FA"],[7,"GA"],[24,"GB"]],
    295968: [[2,"FG"],[4,"GN"],[24,"GO"]],
    525352: [[2,"GP"],[7,"FF"],[12,"FJ"],[24,"GQ"]],
    557096: [[2,"GC"],[12,"GD"],[19,"GE"],[24,"GF"]],
    589864: [[2,"GG"],[7,"GH"],[12,"GI"],[19,"GJ"]],
    1200: [[7,"FK"],[12,"FH"],[28,"FC"]],
    33840: [[2,"GT"],[12,"GL"]],
}


def orbit():
    lines = [code(i for i in range(25) if M[i] >> j & 1) for j in range(30)]
    ids = {x: j for j, x in enumerate(lines)}
    assert len(ids) == 30
    pairs = set()
    triples = set()
    count = 0
    for a, b, c, d, e, f in itertools.product(range(5), repeat=6):
        if (a*d - b*c) % 5 == 0:
            continue
        p = [((a*x+b*y+e) % 5) + 5*((c*x+d*y+f) % 5)
             for y in range(5) for x in range(5)]
        assert len(set(p)) == 25

        def send(s):
            return code(p[i] for i in bits(s))

        # Equality of all 30 incidence columns also transports nonincidence.
        q = [ids[send(s)] for s in lines]
        assert len(set(q)) == 30
        count += 1
        a1 = send(A)
        for mask, cases in OPENINGS.items():
            b1 = send(mask)
            pairs.add((a1, b1))
            for j, _ in cases:
                triples.add((a1, b1, q[j]))
    assert count == 12000
    assert len(pairs) == count * len(OPENINGS)
    assert len(triples) == count * sum(map(len, OPENINGS.values()))
    first = Counter(a for a, _ in pairs)
    assert len(first) == 1000 and set(first.values()) == {12*len(OPENINGS)}
    return len(pairs), len(triples)

def cells(rows, cols):
    return {(i, j) for i in bits(rows) for j in bits(cols)}


def rows_of(cols):
    return code(i for i in range(25) if not M[i] & cols)


def audit(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    residuals, branches = [], 0
    universe = {(i, j) for i in range(25) for j in range(30)
                if not (M[i] >> j) & 1}
    assert len(universe) == 600
    for b, cases in OPENINGS.items():
        cb = clear(b)
        assert b.bit_count() == 4 and cb.bit_count() == 11
        assert rows_of(cb) == b and rows_of(CA) == A
        assert [j for j, _ in cases] == list(bits(CA & cb))
        unseen = universe - cells(A, CA) - cells(b, cb)
        for j, tag in cases:
            h = code(i for i in range(25) if (i, j) in unseen)
            assert h.bit_count() == 11
            w = clear(h)
            assert w >> j & 1 and w.bit_count() in (1, 2)
            drop = cells(rows_of(w), w)
            # A third rectangle with column j must cover every row of h.
            # Its columns are a subset of w containing j. Check every
            # such choice with the largest possible row set.
            sub = w
            while sub:
                if sub >> j & 1:
                    assert unseen & cells(rows_of(sub), sub) <= drop
                sub = (sub-1) & w
            left = unseen - drop
            mod = import_module("PriceColumn" + tag)
            assert mod.FIXED == [A, b] and list(mod.M) == list(M)
            assert set(mod.CELLS) == universe and len(mod.CELLS) == 600
            expected = [int(x in left) for x in mod.CELLS] + [0]*55
            assert mod.demand(mod.FIXED) == expected
            if full:
                mod.check()
            residuals.append(len(left))
            branches += mod.COUNT
    return len(residuals), min(residuals), max(residuals), branches


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Cases, smallest and largest residual, conditional vectors:",
          *audit("--full" in sys.argv[1:]))
    print("Distinct ordered opening pairs and marked triples:", *orbit())
