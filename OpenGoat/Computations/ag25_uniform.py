"""Exact certificates for OpenGoat 6fc50f41a21a (parent 307ea7ed0cf0).

Use Python 3.10+ and the adjacent ag25_uniform.json. No LP software is
needed. The two duals give (full row mask, integer multiplicity) pairs
for openings H and comparison sets X. Row 18 is removed AFTER computing
the common columns. The four primal arrays give (omitted H mask, prices
on the lexicographically sorted D); every price outside D is zero.

Write W=w(D), Z=max_H w(D intersect f(H)), b=max w and d=max_X w(f(X)).
If the combined multiplicities at p in D are c[p], the deficit at target
M is L=sum_p max(0,M-c[p]). By summing against w and using w>=0 we have

    M W <= sum(H coefficients)*Z + sum(X coefficients)*d + L*b.

If the H coefficients sum to at most M, this bounds M*(W-Z). In the
second certificate L=0 even though no point cap is used. Conversely
every proper subset of the four distinguished H masks can be priced
simultaneously, as verified below against ALL comparison sets.
"""
import json
from pathlib import Path
from collections import Counter

MASKS = (
    34636833, 35719234, 37884036, 42213640, 50872848,
    69345793, 71581730, 76022852, 83921032, 68227344,
    138938625, 142643714, 151068708, 135413832, 136578192,
    276906113, 285345026, 269748740, 271061032, 272670800,
    553914433, 538452098, 539017476, 541132296, 545392688,
)


def code(indices):
    return sum(1 << i for i in indices)


def bits(x):
    while x:
        k = x & -x
        yield k.bit_length() - 1
        x -= k


def rows(c):
    return code(i for i, mask in enumerate(MASKS) if not mask & c)


def columns(r):
    result = (1 << 30) - 1
    for i in bits(r):
        result &= ~MASKS[i]
    return result


def cells(r, c):
    js = tuple(bits(c))
    return {(i, j) for i in bits(r) for j in js}


T = code([2, 4, 7, 8, 12, 19, 23, 24, 28])
D = {(i, j) for i in range(25) for j in range(30) if (MASKS[i] >> j) & 1 == 0}
D -= cells(rows(T), T)
for pin in [code([2, 18]), code([11, 18, 20])]:
    D -= cells(pin, columns(pin))
D = sorted(D)
INDEX = {p: k for k, p in enumerate(D)}


def f(r):
    return cells(r & ~(1 << 18), columns(r))


def enumerate_cases():
    # Every closed set is the intersection of its compatible columns'
    # row sets. Branch on adding or skipping each column, merging ties.
    family = {(1 << 25)-1}
    for j in range(30):
        allowed = rows(1 << j)
        family.update({r & allowed for r in family})
    X, H = set(), set()
    for r in family:
        c = columns(r)
        a = (r & ~(1 << 18)).bit_count()*c.bit_count()
        if 45 <= a <= 50:
            assert r == rows(c)
            X.add(r)
            if a == 50 and r & 1 and r.bit_count() >= 6:
                H.add(r)
    return X, H


def dual(data, X, H, M):
    total = Counter()
    masses = []
    for group, allowed in [('H', H), ('X', X)]:
        terms = data[group]
        assert len(dict(terms)) == len(terms)
        for r, k in terms:
            assert type(r) is int and r in allowed and type(k) is int and k > 0
            for p in f(r):
                total[p] += k
        masses.append(sum(k for r, k in terms))
    deficit = sum(max(0, M-total[p]) for p in D)
    print("target, H mass, X mass, deficit, minimum coverage:",
          M, *masses, deficit, min(total[p] for p in D))
    assert masses[0] <= M and masses[1] <= 10*M and deficit <= M
    return (*masses, deficit)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads(Path(__file__).with_suffix('.json').read_text(encoding="ascii"))
    X, H = enumerate_cases()
    assert (len(D), len(X), len(H)) == (475, 74480, 150)
    special = set(dict(data['four']['H']))
    assert special == {693657, 23318545, 6396465, 12768281}
    assert dual(data['four'], X, H, 1000000) == (999998, 9999802, 920030)
    assert dual(data['without_point_cap'], X, H, 10012) == (9996, 99990, 0)
    prices = dict(data['leave_one_out'])
    assert set(prices) == special and len(data['leave_one_out']) == 4
    for w in prices.values():
        assert len(w) == len(D) and all(type(q) is int and q >= 0 for q in w)
    maxima = {k: 0 for k in special}
    for r in X:
        support = [INDEX[p] for p in f(r) if p in INDEX]
        for k, w in prices.items():
            maxima[k] = max(maxima[k], sum(w[j] for j in support))
    print("omitted H, b, d, minimum price outside each of the other three H, slack")
    for k, w in prices.items():
        b, d = max(w), maxima[k]
        residual = min(sum(w)-sum(w[INDEX[p]] for p in f(r) if p in INDEX)
                       for r in special - {k})
        slack = residual-10*d-b
        assert slack > 0
        print(k, b, d, residual, slack)


if __name__ == "__main__":
    verify()
