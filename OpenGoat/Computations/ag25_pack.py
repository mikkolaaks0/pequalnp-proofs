"""Exact price-cover certificates for five-mask packs.

Use with an adjacent ag25_uniform.py and one or more block data files.
All masks are sums of 2**i for row indices i. For every pack we classify
all 31 nonempty subfamilies. A table covers a requested subfamily if and
only if it is included in the certified "hits" for that table. Negative
certificates apply to *all* larger subfamilies by monotonicity.

Let W=w(D), Z the maximum deletion charge on a subfamily and L the
aggregate coverage deficit at scale M. Summing the X and H multiplicities
against w bounds M W by (X mass)*d + (H mass)*Z + L*b, at most
M (10*d + Z + b). A strict win on the entire subfamily is impossible.
All arithmetic below uses integers. No numerical solver is required.
"""
import json
from itertools import combinations
from pathlib import Path
import sys
from ag25_uniform import D, INDEX, code, rows, columns, f, enumerate_cases, dual


def nonempty_subsets(items):
    for k in range(1, len(items)+1):
        for group in combinations(items, k):
            yield frozenset(group)


def verify(path):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads(Path(path).read_text(encoding="ascii"))
    k = data["group"]
    assert type(k) is int and 0 <= k < 1056
    X, _ = enumerate_cases()
    choices = []
    for group in combinations([i for i in range(25) if i != 18], 5):
        h = code(group)
        c = columns(h)
        if c.bit_count() == 10 and rows(c) == h:
            choices.append(h)
    choices.sort()
    assert choices == sorted(r for r in X if r.bit_count() == 5
                             and not r >> 18 & 1 and columns(r).bit_count() == 10)
    assert (len(D), len(X), len(choices)) == (475, 74480, 5280)
    block = choices[5*k:5*k+5]
    assert block == data["masks"]
    print("ranks", 5*k, "to", 5*k+4, "masks", block)

    no = []
    for item in data["exclusions"]:
        group = frozenset(dict(item["H"]))
        assert group and group <= set(block)
        M = item["scale"]
        assert type(M) is int and M > 0
        assert dual(item, X, group, M)[2] == item["loss"]
        no.append(group)

    weights = []
    for _, w in data["tables"]:
        assert len(w) == 475 and all(type(z) is int and z >= 0 for z in w)
        weights.append(w)
    maxima = [0]*len(weights)
    for r in X:
        support = [INDEX[p] for p in f(r) if p in INDEX]
        for j, w in enumerate(weights):
            maxima[j] = max(maxima[j], sum(w[i] for i in support))
    yes = []
    for (hits, w), d in zip(data["tables"], maxima):
        b = max(w)
        slack = [sum(w) - sum(w[INDEX[p]] for p in f(h) if p in INDEX)
                 - 10*d - b for h in block]
        assert hits == [h for h, s in zip(block, slack) if s > 0]
        print("b, d, slack:", b, d, slack)
        yes.append(frozenset(hits))

    for sub in nonempty_subsets(block):
        assert any(sub <= t for t in yes) != any(q <= sub for q in no)
    # Every feasible table's set of hits is contained in the hits of
    # one displayed table, so finite set cover gives the true minimum.
    covers = [s for s in nonempty_subsets(range(len(yes)))
              if set().union(*(yes[i] for i in s)) == set(block)]
    minimum = min(map(len, covers), default=None)
    print("minimum", minimum, "optimal index sets",
          [sorted(s) for s in covers if len(s) == minimum])
    assert minimum == data["minimum"]


if __name__ == "__main__":
    for filename in sys.argv[1:] or ["ag25_pack68.json"]:
        verify(Path(__file__).with_name(filename))
