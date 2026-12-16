"""Smith census of the union for OpenGoat 9b9eee0f34f9.

Python 3, using ternary_codes.py from the same directory. Vertices are
A0..6, B0..6, C0..6 in this order. A deleted vertex stays as a zero row.
All matrix arithmetic is exact. Each operation in smith is invertible
over the integers, and both accumulated transformation matrices are kept.
"""
from collections import Counter
from itertools import combinations
from math import comb
from ternary_codes import CODES, triples

UNION = sorted(set().union(*(set(triples(code)) for code in CODES)))
assert len(UNION) == 22


def avoiding_edges(h):
    return [t for t in UNION if set(t).isdisjoint(h)]


def matrix(edges):
    return [[int(v in edge) for edge in edges] for v in range(21)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x*y for x,y in zip(row, col, strict=True))
             for col in bt] for row in a]


def smith(m):
    r, n = len(m), len(m[0])
    a, u, v = [row[:] for row in m], eye(r), eye(n)
    def rows(i, j, c):
        for x in (a, u):
            x[i] = [s + c*t for s,t in zip(x[i], x[j])]
    def cols(i, j, c):
        for y in (a, v):
            for row in y:
                row[i] += c*row[j]
    factors = []
    for k in range(min(r, n)):
        while True:
            p = min(((abs(a[i][j]), i, j) for i in range(k,r)
                     for j in range(k,n) if a[i][j]), default=None)
            if p is None:
                break
            d, i, j = p
            for x in (a, u):
                x[k], x[i] = x[i], x[k]
            if a[k][j] < 0:
                for x in (a, u):
                    x[k] = [-z for z in x[k]]
            for y in (a, v):
                for row in y:
                    row[k], row[j] = row[j], row[k]
            assert a[k][k] == d
            for i in range(k+1, r):
                if a[i][k]:
                    rows(i, k, -(a[i][k] // d))
            for j in range(k+1, n):
                if a[k][j]:
                    cols(j, k, -(a[k][j] // d))
            # Any nonzero remainder strictly decreases the next pivot.
            if any(row[k] for row in a[k+1:]) or any(a[k][k+1:]):
                continue
            bad = next(((i,j) for i in range(k+1,r) for j in range(k+1,n)
                        if a[i][j] % d), None)
            if bad is None:
                factors.append(d)
                break
            # Expose an offending entry in the pivot row. Its remainder
            # on division by d is nonzero and smaller than d.
            i,j = bad
            rows(k, i, 1)
            cols(j, k, -(a[k][j] // d))
        if p is None:
            break
    assert all(t % s == 0 for s,t in zip(factors, factors[1:]))
    assert a == mul(mul(u, m), v)
    assert a == [[factors[i] if i == j and i < len(factors) else 0
                  for j in range(n)] for i in range(r)]
    return tuple(factors), u, v


def classify(edges):
    n = len(edges)
    m = matrix(edges)
    factors, u, v = smith(m)
    if len(factors) < n:
        # A nonzero integer right-kernel column.
        w = [row[len(factors)] for row in v]
        assert any(w) and mul(m, [[x] for x in w]) == [[0]]*21
        return "rank", factors, w
    if factors and factors[-1] > 1:
        d = factors[-1]
        p = next(z for z in range(2, d+1) if d % z == 0)
        w = [row[-1] % p for row in v]
        assert any(w) and all(t[0] % p == 0 for t in mul(m, [[x] for x in w]))
        return "torsion", factors, [p] + w
    decoder = mul(v, u[:n])
    assert len(decoder) == n and all(len(row) == 21 for row in decoder)
    assert mul(decoder, m) == eye(n)
    return "split", factors, decoder


def fmt(t):
    return ",".join(map(str,t)) or "-"


def census():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("A=0..6 B=7..13 C=14..20. Original columns in lex order")
    print(" ".join(fmt(e) for e in UNION))
    print("H, column count, class, nonzero Smith factors, dependency if needed")
    print("For torsion the dependency starts with the prime modulus.")
    first = None
    for k in range(22):
        counts = Counter()
        for h in combinations(range(21), k):
            e = avoiding_edges(h)
            label, factors, certificate = classify(e)
            counts[label] += 1
            if label == "split" and first is None:
                first = (h, e, certificate)
            print(fmt(h), len(e), label, fmt(factors),
                  fmt(certificate) if label != "split" else "-")
        assert sum(counts.values()) == comb(21,k)
        print("size", k, "rank", counts["rank"], "torsion", counts["torsion"],
              "split", counts["split"])
        if first:
            break
    h, e, decoder = first
    print("First optimum", fmt(h))
    print("Triple followed by its row of the integer left inverse")
    for t, row in zip(e, decoder, strict=True):
        print(fmt(t), *row)


if __name__ == "__main__":
    census()
