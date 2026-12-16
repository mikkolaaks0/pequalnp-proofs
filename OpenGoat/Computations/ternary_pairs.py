"""Audit all unordered pairs on a 21-vertex tripartite mask.

Needs ternary21.py. Use bit p for pair PAIRS[p] in lexicographic order.
Solutions for different targets are independent. Thus the intersection
of the 18 bitsets describes exactly the columns that can be omitted
together from a height-one integer right inverse of the 18 by 21 T.
"""
from ternary21 import PAIRS, T, solve, check, incidence


def targets(table):
    marks = []
    for answers in table:
        zero_pairs = 0
        for p, (a, b) in enumerate(PAIRS):
            if any((z >> a) & (z >> b) & 1 for _, z, _ in answers):
                zero_pairs |= 1 << p
        marks.append(zero_pairs)
    return marks


def audit(rows):
    _, _, _, table = solve(rows)
    bits = targets(table)
    survivors = (1 << len(PAIRS))-1
    lost = []
    for row in bits:
        lost.append(survivors & ~row)
        survivors &= row
    assert sum(lost)+survivors == (1 << 210)-1
    for p, (a, b) in enumerate(PAIRS):
        first = next((i for i, solutions in enumerate(table)
                      if not any(x[a] == x[b] == 0 for _, _, x in solutions)), None)
        assert bool(survivors >> p & 1) == (first is None)
        assert [i for i, val in enumerate(lost) if val >> p & 1] == (
            [] if first is None else [first])
    return table, bits, lost, survivors


def decode(mask):
    return [pair for p, pair in enumerate(PAIRS) if mask >> p & 1]


def inverse(rows, table, a, b):
    decoder = []
    for i, solutions in enumerate(table):
        x = next(x for _, _, x in solutions if x[a] == x[b] == 0)
        check(rows, i, x)
        decoder.append(x)
    matrix = incidence(rows)
    product = [[sum(u*v for u, v in zip(x, row)) for row in matrix] for x in decoder]
    assert product == [[int(i == j) for j in range(18)] for i in range(18)]
    return decoder


def show_pairs():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    answers, bits, lost, survivors = audit(T)
    print("02044661 | target, attainable pair mask, first removed mask, removed count")
    for i, (row, group) in enumerate(zip(bits, lost)):
        print(i, format(row, "053x"), format(group, "053x"), group.bit_count())
    print("first failed target : pairs")
    for i, group in enumerate(lost):
        if group:
            print(i, decode(group))
    print("survivors", decode(survivors))
    a, b = decode(survivors)[0]
    print("decoder rows for", a, b, "in zero-based target order, columns 0..20")
    X = inverse(T, answers, a, b)
    for row in X:
        print(*row)
    print("verified X times transpose(T) = identity, all entries ternary, columns", a, b, "zero")


if __name__ == "__main__":
    show_pairs()
