"""The 15 tripartite systems specified by OpenGoat 68c3bb3e35f6.

Every digit is zero-based. The four ordered AB pairs in each eight-digit
code are added to the fixed HIT rows. Keep precisely triples missing all
three HIT relations. Their lexicographic position is the column number.
"""
from itertools import product

AB = ("0", "01235", "126", "134", "234", "356", "456")
AC = ("0123", "0145", "2345", "0246", "1346", "1256", "0356")
BC = ("0123", "0245", "1345", "1246", "0346", "0156", "2356")
CODES = (
    "01040662", "01043660", "01043662", "01044660", "02040661",
    "02043660", "02044660", "02044661", "04053662", "01062460",
    "01064660", "02062460", "02063660", "03062460", "04054661",
)


def triples(code):
    assert code in CODES
    extra = {tuple(map(int, code[j:j+2])) for j in range(0, 8, 2)}
    assert len(extra) == 4 and all(str(b) not in AB[a] for a, b in extra)
    found = [(i, 7+j, 14+k) for i, j, k in product(range(7), repeat=3)
             if str(j) not in AB[i] and (i, j) not in extra
             and str(k) not in AC[i] and str(k) not in BC[j]]
    assert len(found) == 18 and sorted(set(found)) == found
    return found


def encode(vertices):
    return sum(1 << v for v in set(vertices))


def edges(code):
    return [encode(t) for t in triples(code)]
