"""Transport existing exclusions through the 12,000 affine coordinate maps.

Run this after the individual verification scripts named in SEEDS. This file
checks the geometric transfer and counts ordered triples, independently of
the integer inequalities in the individual verification scripts.
"""
from itertools import product
from RowEight import M, clear, code

A = (0, 1, 5, 6, 13, 23)
SEEDS = [
    ("PriceResidualEL", (5, 8, 9, 10), (23, 26), 478),
    ("PriceColumnFA", (5, 7, 10, 18), (4,), 494),
    ("PriceColumnFB", (5, 7, 9, 18), (7, 26), 477),
    ("PriceColumnFC", (4, 5, 7, 10), (28,), 494),
    ("PriceColumnFD", (5, 10, 15, 18), (24,), 494),
    ("PriceColumnFE", (5, 9, 10, 15,), (0, 24,), 477),
]


def incident(j):
    return tuple(i for i in range(25) if M[i] >> j & 1)


def affine():
    lines = {incident(j): j for j in range(30)}
    assert len(lines) == 30 and all(len(line) == 5 for line in lines)
    xy = list(product(range(5), repeat=2))
    for a, b, c, d in product(range(5), repeat=4):
        if (a*d - b*c) % 5 == 0:
            continue
        for u, v in xy:
            p = tuple(5*((a*x+b*y+u) % 5) + (c*x+d*y+v) % 5 for x,y in xy)
            assert len(set(p)) == 25
            q = tuple(lines[tuple(sorted(p[i] for i in line))] for line in lines)
            assert len(set(q)) == 30
            # The exact image of every incident set is the incident set
            # of its new line. Bijections also preserve all clear entries.
            yield p, q


def clear_rows(columns):
    mask = code(columns)
    return code(i for i in range(25) if not M[i] & mask)


def verify_residual(name, b, columns, size):
    from importlib import import_module
    mod = import_module(name)
    assert mod.FIXED == [code(A), code(b)]
    a0, b0 = mod.FIXED
    c0 = clear_rows(columns)
    assert clear(c0) == code(columns)
    def missed(i, j):
        return all(not (r >> i & 1 and clear(r) >> j & 1) for r in (a0,b0,c0))
    D = [int(missed(i,j)) for i,j in mod.CELLS]
    assert len(D) == 600 and sum(D) == size
    assert D + [0]*55 == mod.demand([a0,b0])


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len({name for name, *_ in SEEDS}) == len(SEEDS)
    for entry in SEEDS:
        verify_residual(*entry)
    seen, pinned, first, permutations = set(), set(), set(), set()
    for p,q in affine():
        assert p not in permutations
        permutations.add(p)
        a = code(p[i] for i in A)
        first.add(a)
        for name, b, columns, size in SEEDS:
            opening = (a, code(p[i] for i in b), code(q[j] for j in columns))
            assert opening not in seen
            seen.add(opening)
            if a == code(A):
                pinned.add(opening)
    assert len(first) == 1000 and len(permutations) == 12000
    assert len(seen) == 12000*len(SEEDS)
    assert len(pinned) == 12*len(SEEDS)
    print("Distinct affine maps:", len(permutations))
    print("Distinct first blocks:", len(first))
    print("Ordered triples with the original first block:", len(pinned))
    print("Ordered triples in all seed orbits:", len(seen))


if __name__ == "__main__":
    main()
