"""Exact omitted-pair sets for the fifteen masks of OpenGoat 26b593ad656a.

Use Python 3.10+ and the adjacent ternary_codes, ternary21 and
ternary_pairs modules. Bit p corresponds to PAIRS[p] in zero-based
lexicographic order. Each target may choose its own bounded weights.
The last two masks are row dependent. For a dependent system a single
nonzero entry of a row relation excludes the corresponding unit target,
regardless of the coordinates required to be zero.
"""
from fractions import Fraction
from itertools import product
from math import lcm
from ternary_codes import CODES, triples
from ternary21 import incidence, SIGNS, T
from ternary_pairs import audit, inverse, decode


def row_relation(rows):
    a = incidence(rows)
    b = [[Fraction(x) for x in line] + [Fraction(j == i) for j in range(18)]
         for i, line in enumerate(a)]
    k = 0
    for j in range(21):
        p = next((p for p in range(k, 18) if b[p][j]), None)
        if p is None:
            continue
        b[p], b[k] = b[k], b[p]
        scale = b[k][j]
        b[k] = [x / scale for x in b[k]]
        for r in range(k+1, 18):
            mult = b[r][j]
            b[r] = [x - mult*y for x, y in zip(b[r], b[k])]
        k += 1
    if k == 18:
        return None
    d = lcm(*(x.denominator for x in b[k][21:]))
    v = [int(x*d) for x in b[k][21:]]
    assert any(v) and all(sum(v[i]*a[i][j] for i in range(18)) == 0
                          for j in range(21))
    return k, v


def analyse(code):
    rows = triples(code)
    rel = row_relation(rows)
    if rel:
        k, v = rel
        return 0, "rank "+str(k)+" row relation "+" ".join(map(str, v))
    data, bits, lost, mask = audit(rows)
    if mask:
        for a, b in decode(mask):
            inverse(rows, data, a, b)
        return mask, "all survivors verified by matrix product"
    empty = [i for i, answers in enumerate(data) if not answers]
    assert empty and not bits[empty[0]]
    return 0, "no ternary unit solution for targets "+" ".join(map(str, empty))


def impossible(rows, target):
    # Full target obstruction, in the same pivot order as the bitset computation.
    # Assigning these three free variables determines all pivot variables.
    from ternary21 import eliminate
    det, pivots, free, b = eliminate(rows)
    assert free == [13, 17, 20]
    print("first obstruction: target", target, "det", det, "free", *free)
    print("each line: free triple, first impossible pivot and forced value")
    for x in product(SIGNS, repeat=3):
        for j, r in zip(pivots, b):
            value = r[21+target] - sum(r[c]*y for c, y in zip(free, x))
            if value not in SIGNS:
                print(*x, j, value)
                break
        else:
            raise AssertionError("an expected blocker has a solution")


def show_menu():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert triples("02044661") == T
    masks = []
    print("code 210-bit mask in hex size certificate")
    for code in CODES:
        mask, cert = analyse(code)
        print(code, format(mask, "053x"), mask.bit_count(), cert)
        masks.append(mask)
    print("empty masks", masks.count(0))
    assert masks.count(0) == 10
    for code, mask in zip(CODES, masks):
        if mask:
            print(code, decode(mask))
    impossible(triples("01043660"), 3)
    print("No pair menu covers all masks.")


if __name__ == "__main__":
    show_menu()
