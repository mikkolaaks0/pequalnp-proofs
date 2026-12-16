"""Least eligible common scan with a second implementation for checking.

OpenGoat 756155e510aa. Use ternary_codes.py from the same directory.
A vertex can be used if it touches at most one surviving triple in each
system separately. Removing it never increases any degree. In a stalled
set every vertex has a two-edge witness internal to the set; no legal
order can be the first to touch it. Thus the stalled set contains every
such witness-closed subset and the final remainder is independent of ties.
"""
from collections import Counter
from itertools import combinations
from math import comb
from ternary_codes import CODES, edges, encode

ALL = (1 << 21)-1
SYSTEMS = [edges(c) for c in CODES]


def members(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length()-1
        mask -= u


def blockers():
    result = []
    for v in range(21):
        # Record two incident triples in a single code for each forbidden set.
        by_set = {}
        for code, rows in zip(CODES, SYSTEMS):
            indices = [i for i,t in enumerate(rows) if t >> v & 1]
            for i,j in combinations(indices,2):
                by_set.setdefault(rows[i] | rows[j], (code,i,j))
        result.append(by_set)
    return result


PAIRS = blockers()


def stalled(mask):
    return bool(mask) and all(any(b & mask == b for b in PAIRS[v]) for v in members(mask))


def scan(mask):
    order = []
    while mask:
        v = next((v for v in members(mask)
                  if not any(b & mask == b for b in PAIRS[v])), None)
        if v is None:
            break
        mask ^= 1 << v
        order.append(v)
    return order, mask


def direct(h, reverse=False, trace=False):
    remaining = set(range(21))-set(h)
    rows = [[(i,t) for i,t in enumerate(matrix) if not t & encode(h)]
            for matrix in SYSTEMS]
    seq = []
    while remaining:
        for v in sorted(remaining, reverse=reverse):
            cuts = [[i for i,t in matrix if t >> v & 1] for matrix in rows]
            if max(map(len,cuts)) <= 1:
                if trace:
                    print(v, *[cut[0] if cut else "-" for cut in cuts])
                remaining.remove(v)
                seq.append(v)
                rows = [[(i,t) for i,t in matrix if not t >> v & 1] for matrix in rows]
                break
        else:
            break
    return seq, encode(remaining)


def summary():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in range(22):
        hist = Counter()
        wins = []
        for h in combinations(range(21),k):
            order, rest = scan(ALL ^ encode(h))
            assert direct(h) == (order,rest)
            assert direct(h,True)[1] == rest
            if rest:
                assert stalled(rest)
                hist[rest.bit_count()] += 1
            else:
                wins.append(h)
        assert len(wins) + sum(hist.values()) == comb(21,k)
        print("k", k, "checked", comb(21,k), "wins", len(wins),
              "stall sizes and counts", sorted(hist.items()))
        if wins:
            break
    print("first optimum", *wins[0])
    print("vertex, removed column by code (- for none)", *CODES)
    order, rest = direct(wins[0],trace=True)
    assert not rest
    print("schedule", *order)
    print("all optimum deletions", *wins)


if __name__ == "__main__":
    summary()
