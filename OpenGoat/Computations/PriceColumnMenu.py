"""Domain check for OpenGoat d3f01614ec51.

Run python -B PriceColumnMenu.py to check the reduction and link all
eleven residuals. Use --all to replay every numerical certificate too.
"""
from importlib import import_module
from itertools import combinations, product
import sys
from RowEight import M

A = {0, 1, 5, 6, 13, 23}
B = {3, 20}
D = {0, 6, 12, 24, 29}
CASES = {
    "HA": (3, 6, 14, 18),
    "HB": (3, 17, 22, 23),
    "HC": (3, 4, 6, 17),
    "HD": (3, 6, 22, 24),
    "HE": (3, 6, 9, 11),
    "HF": (3, 14, 23, 24),
    "HL": (0, 3, 5, 10, 14, 17),
    "HM": (3, 6, 17, 21, 23, 24),
    "HN": (1, 3, 7, 13, 14, 17),
    "HO": (1, 3, 6, 7, 14, 19),
    "HP": (3, 6, 7, 13, 14, 19),
}


def cols(rs):
    return {j for j in range(30) if all(not (M[i] >> j & 1) for i in rs)}


def rows(cs):
    return {i for i in range(25) if cs <= cols([i])}


def box(rs):
    return set(product(rs, cols(rs)))


def family():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    universe = {(i, j) for i in range(25) for j in cols([i])}
    H = universe - box(A) - box(B)
    assert len(universe) == 600 and len(H) == 508
    core = rows(D)
    assert core == {3, 6, 14, 17}
    seen = set()
    selected = set()
    for j in sorted(D):
        allowed = rows(D - {j})
        assert len(allowed) == 8 and core < allowed and 20 not in allowed
        n = 0
        for size in range(8):
            for extra in combinations(sorted(allowed - {3}), size):
                X = frozenset((3, *extra))
                if X <= core:
                    continue
                assert X not in seen and cols(X) & D == D - {j}
                n += 1
                seen.add(X)
                if rows(cols(X)) == X and len(H & box(X)) == 35:
                    selected.add(X)
        assert n == 120
    assert len(seen) == 600
    assert len(CASES) == len(selected) == 11
    assert selected == set(map(frozenset, CASES.values()))
    print("Candidates, closed cases with gain 35:", len(seen), len(selected))
    return H


def check(replay=False):
    H = family()
    total = 0
    for tag, X in CASES.items():
        check_case = import_module("PriceColumn" + tag)
        assert check_case.M == M
        assert check_case.FIXED == [sum(1 << i for i in S) for S in (A, B)]
        # Reconstruct the residual without the bit-mask enumerator.
        target = H - box(X)
        d = check_case.demand(check_case.FIXED)
        assert len(target) == 473 and len(d) == 655
        assert d == [int(x in target) for x in check_case.CELLS] + [0]*55
        assert len(set(check_case.CELLS)) == 600
        if replay:
            check_case.check()
        total += check_case.COUNT
        print(tag, X, check_case.COUNT)
    print("Total conditional price vectors:", total)


if __name__ == "__main__":
    check("--all" in sys.argv[1:])
