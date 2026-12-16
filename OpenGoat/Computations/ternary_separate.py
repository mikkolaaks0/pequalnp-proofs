"""Minimum common vertex deletions with separate peeling (51659b4851d0).

A nonempty residual subfamily in which no used vertex has degree one
survives every peeling order: while it remains intact, a vertex touching
it has at least two incident triples. Conversely every stall exhibits
such a subfamily. Deleting more vertices cannot create a new such
subfamily, so success is monotone. The search also checks every smaller
cardinality explicitly. All combinations are in lexicographic order.
"""
from itertools import combinations
from math import comb
from ternary_peel import CODES, triples, incidence, layers, plain


def first_size():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stars = [incidence(triples(code)) for code in CODES]
    print("first failure counts in order", *CODES)
    for k in range(22):
        fails = [0]*len(CODES)
        wins = []
        for h in combinations(range(21), k):
            for i, matrix in enumerate(stars):
                if layers(matrix, h)[1]:
                    fails[i] += 1
                    break
            else:
                wins.append(h)
        assert sum(fails) + len(wins) == comb(21,k)
        print("size", k, "total", comb(21,k), "successes", len(wins), "first fails", *fails)
        if wins:
            break
    h = wins[0]
    print("first optimum", *h)
    print("code, nonempty rounds, cut masks in original column order")
    for code, matrix in zip(CODES, stars):
        steps, left = layers(matrix, h)
        assert not left and plain(triples(code), h) == (steps, 0)
        print(code, len(steps), *(format(s,"05x") for s in steps))
    print("all optimal deletions", *wins)


if __name__ == "__main__":
    first_size()
