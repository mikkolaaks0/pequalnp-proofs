"""A minimum four-set certificate with 48 local witnesses (08e200fe4597).

Only the four six-digit vertex masks and the lines beginning 'block'
are needed for the lower bound. For each member v the line lists a
single code and two distinct triples (global vertex indices) internal
to the mask and incident to v. No schedule can scan its first member
until the deletion has hit the mask. The four masks have empty common
intersection. The pair 0,3 hits all the masks and admits a full scan.

The additional 24-set certificate exactly separates all winning from
all losing pairs. Private pairs prove no smaller list of minimal stalled
sets can separate the two classes. All subset tests are exact.
"""
from ternary_common import CODES, SYSTEMS, ALL, members, PAIRS, stalled, scan, encode
from itertools import combinations
from functools import reduce
from operator import and_, or_
from collections import Counter


def closed():
    # If S is stalled, then S is unchanged by scanning; no vertex in S
    # can be the first deleted while S is intact. Starting from the
    # largest remainder, branch by removing one of its vertices. Every
    # proper stalled subset omits at least one such vertex, so it remains
    # in at least one child. Cache identical remainders.
    pending = [scan(ALL)[1]]
    seen = set()
    while pending:
        r = pending.pop()
        if not r or r in seen:
            continue
        assert stalled(r)
        seen.add(r)
        for v in members(r):
            pending.append(scan(r ^ (1 << v))[1])
    return sorted(seen)


def minima(family):
    return [s for s in family if not any(t != s and t & s == t for t in family)]


def no_intersection(family, k):
    return [g for g in combinations(family,k) if reduce(and_, g) == 0]


def check_vertex(s, v):
    for mask, (code,i,j) in PAIRS[v].items():
        if mask & s == mask:
            row = SYSTEMS[CODES.index(code)]
            a, b = row[i], row[j]
            assert i != j and a & b & (1 << v) and a | b == mask
            return code, tuple(members(a)), tuple(members(b))
    raise AssertionError("not stalled")


def certificate():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    family = closed()
    m = minima(family)
    assert len(family) == 99 and len(m) == 28
    assert not no_intersection(m, 3)
    groups = no_intersection(m, 4)
    cost = min(sum(s.bit_count() for s in g) for g in groups)
    cheap = [g for g in groups if sum(s.bit_count() for s in g) == cost]
    assert (len(groups), cost, len(cheap)) == (43,48,2)
    print("99 stalled sets, 28 inclusion minima, 43 quadruples, two of cost 48")
    print("all minima in index order:", *(f"{s:06x}" for s in m))
    for g in cheap:
        print("smallest certificate", *(f"{s:06x}" for s in g))
    chosen = cheap[0]
    assert not any(all(s >> v & 1 for s in chosen) for v in range(21))
    for s in chosen:
        for v in members(s):
            print("block", f"{s:06x}", v, *check_vertex(s, v))
    order, rest = scan(ALL ^ encode((0,3)))
    assert not rest
    print("delete 0 3; winning order", *order)

    # A second certificate: characterize *all* optimal pairs, not just
    # their size. Every losing pair disjoint from exactly one minimal
    # stall forces its inclusion in a complete list.
    missed = {}
    mandatory = {}
    for pair in combinations(range(21), 2):
        avoid = {i for i,s in enumerate(m) if not s & encode(pair)}
        assert bool(avoid) == bool(scan(ALL ^ encode(pair))[1])
        missed[pair] = avoid
        if len(avoid) == 1:
            mandatory.setdefault(next(iter(avoid)), pair)
    assert len(mandatory) == 24
    assert all(not indices or indices.intersection(mandatory) for indices in missed.values())
    print("24 sufficient and necessary minimum-set indices and private pairs")
    for i, pair in sorted(mandatory.items()):
        print(i, f"{m[i]:06x}", pair)
    wins = [pair for pair,s in missed.items() if not s]
    assert len(wins) == 26
    print("optimal pairs", *wins)


if __name__ == "__main__":
    certificate()
