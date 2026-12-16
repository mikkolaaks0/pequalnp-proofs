"""Height-one decoders for tripartite incidence matrices with 18 rows.

OpenGoat 9a1095e2c0fb. The row order for 02044661 is exactly that of
a995f2042e3b. Number the three shores 0..6, 7..13, 14..20. A zero set
is printed as the ordinary hexadecimal integer sum of 2**v over zero
coordinates v. Each three-digit symbol - 0 + means -1, 0, +1.

All elimination uses exact fractions. The product of successive pivots
with row-swap signs is the determinant of the selected square minor.
Pivot rows after reduction read x[p] + R[p,free] x[free] = U[p,i]
for unit target i, with U the inverse of that minor.
"""
from fractions import Fraction
from itertools import product, combinations

T = [(0,8,20), (0,10,19), (0,12,18), (0,13,18), (1,11,16),
     (2,7,20), (2,10,14), (2,11,15), (3,7,19), (3,12,17),
     (3,13,15), (4,7,19), (4,12,16), (5,7,18), (5,8,17),
     (5,9,14), (6,7,18), (6,9,16)]
SIGNS = (-1, 0, 1)
PAIRS = list(combinations(range(21), 2))


def incidence(triples):
    assert len(set(triples)) == len(triples) == 18
    assert all(0 <= i < 7 <= j < 14 <= k < 21 for i, j, k in triples)
    return [[int(v in edge) for v in range(21)] for edge in triples]


def eliminate(triples):
    a = incidence(triples)
    b = [[Fraction(x) for x in row] + [Fraction(j == i) for j in range(18)]
         for i, row in enumerate(a)]
    det = Fraction(1)
    pivots = []
    for c in range(21):
        i = len(pivots)
        r = next((r for r in range(i, 18) if b[r][c]), None)
        if r is None:
            continue
        if r != i:
            b[i], b[r] = b[r], b[i]
            det = -det
        p = b[i][c]
        det *= p
        b[i] = [v / p for v in b[i]]
        for r in range(18):
            if r != i and b[r][c]:
                scale = b[r][c]
                b[r] = [v-scale*w for v, w in zip(b[r], b[i])]
        pivots.append(c)
    assert len(pivots) == 18 and int(det) == det and det
    free = [j for j in range(21) if j not in pivots]
    # Check every column of U T = R, including the three nonpivots.
    for i, row in enumerate(b):
        assert [row[c] for c in pivots] == [int(i == j) for j in range(18)]
        for j in range(21):
            assert sum(row[21+k] for k in range(18) if a[k][j]) == row[j]
    return int(det), pivots, free, b


def check(triples, i, x):
    assert len(x) == 21 and all(type(y) is int and y in SIGNS for y in x)
    assert all(x[a] + x[b] + x[c] == int(i == j)
               for j, (a, b, c) in enumerate(triples))


def solve(triples):
    det, pivots, free, b = eliminate(triples)
    answers = [[] for _ in triples]
    for values in product(SIGNS, repeat=3):
        part = [sum(row[c]*v for c, v in zip(free, values)) for row in b]
        for i in range(18):
            vector = [row[21+i] - shift for row, shift in zip(b, part)]
            if not all(v in SIGNS for v in vector):
                continue
            x = [0]*21
            for j, v in zip(pivots, vector):
                x[j] = int(v)
            for j, v in zip(free, values):
                x[j] = v
            check(triples, i, x)
            zeros = sum(1 << v for v, t in enumerate(x) if not t)
            answers[i].append((values, zeros, tuple(x)))
    return det, pivots, free, answers


def show_02044661():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    det, pivots, free, answers = solve(T)
    print("mask 02044661, ordered rows", T)
    print("minor", *pivots, "det", det, "free", *free)
    print("target count  free signs : zero mask (bit v for vertex v)")
    for i, choices in enumerate(answers):
        codes = ["".join("-0+"[v+1] for v in a)+":"+format(z, "06x")
                 for a, z, _ in choices]
        print(i, len(choices), *codes)
    print("total", sum(map(len, answers)))


if __name__ == "__main__":
    show_02044661()
