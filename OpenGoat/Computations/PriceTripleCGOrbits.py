"""Check the nine reductions and transport them by verified affine maps.

Run after the nine individual PriceTriple scripts with assertions enabled.
The integer inequalities are checked by those scripts. Here we verify the
common incidence table, the R(0) classification, truncated demand for each
case, the geometric symmetry and the counts of distinct images.
"""
from importlib import import_module
from RowEight import rectangles
from RowEight import M, bits, clear, code, LINES
from PriceColumnFEOrbits import affine

A = (0,1,5,6,13,23)
B = (3,8,13,18)
SEEDS = [
    ("PriceTripleCA", (0,1,2,4), (3,8,13,18,23,26,27,28,29)),
    ("PriceTripleBX", (2,5,13,16), (4,5,11,15,16,18,19,23,29)),
    ("PriceTripleCB", (2,5,13,24), (1,8,10,15,16,18,19,24,28)),
    ("PriceTripleCC", (2,5,16,24), (3,6,14,15,16,18,19,20,27)),
    ("PriceTripleCD", (2,7,12,22), (0,1,3,4,9,11,18,20,28)),
    ("PriceTripleCE", (2,8,15,21), (4,5,6,8,9,10,18,21,27)),
    ("PriceTripleBY", (2,9,11,18), (0,6,10,11,13,14,18,24,29)),
    ("PriceTripleCF", (2,10,19,23), (1,5,14,18,20,21,23,24,26)),
    ("PriceTripleCG", (2,13,16,24), (0,9,13,15,16,18,19,21,26)),
]


def count():
    perm, heads, pairs, triples, sets = set(), set(), set(), set(), set()
    for p,q in affine():
        assert p not in perm
        perm.add(p)
        a = code(p[i] for i in A)
        b = code(p[i] for i in B)
        heads.add(a)
        pairs.add((a,b))
        for _,rows,cols in SEEDS:
            u = code(p[i] for i in rows)
            assert clear(u) == code(q[j] for j in cols)
            triples.add((a,b,u))
            sets.add((a,min(b,u),max(b,u)))
    values = (len(perm),len(heads),len(pairs),len(triples),len(sets))
    print("Affine maps, first blocks, pairs, ordered triples, unordered last two:", *values)
    pinned = {u for a,b,u in triples if a == code(A) and b == code(B)}
    both = {u for u,c in rectangles() if u.bit_count() == 4 and
            c.bit_count() == 9 and ((u >> 2 & 1 and c >> 18 & 1)
            or (u >> 4 & 1 and c >> 13 & 1))}
    assert pinned == both and len(pinned) == 17
    print("With the original opening pair:", len(pinned))
    return values


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    expected = {(code(rows),code(cols)) for _,rows,cols in SEEDS}
    actual = {(u,c) for u,c in rectangles() if u.bit_count() == 4 and
              c.bit_count() == 9 and u >> 2 & 1 and c >> 18 & 1}
    assert len(SEEDS) == len(expected) == 9 and expected == actual
    cells = [(i,j) for i in range(25) for j in bits(LINES ^ M[i])]
    choices = 0
    for name,rows,cols in SEEDS:
        cert = import_module(name)
        fixed = [code(A),code(B),code(rows)]
        assert cert.M == M and cert.FIXED == fixed and cert.CELLS == cells
        assert clear(fixed[2]) == code(cols)
        def supplied(i,j):
            return any((r >> i) & (clear(r) >> j) & 1 for r in fixed)
        d = [int(not supplied(i,j)) for i,j in cells]
        d += [3-sum((r >> i)&1 for r in fixed) for i in range(25)]
        d += [3-sum((clear(r) >> j)&1 for r in fixed) for j in range(30)]
        assert cert.demand(fixed) == d
        choices += cert.COUNT
    print("Conditional vectors and inequalities:", choices, choices*360905)
    results = count()
    assert results == (12000,1000,6000,102000,102000)


if __name__ == "__main__":
    verify()
