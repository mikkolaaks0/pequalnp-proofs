"""Verify the minimum for group 250, OpenGoat d778caa01ca4.

Files used: ag25_cover250.json and ag25_uniform.py in this directory.
All sums are integer. Prices in each array are in lexicographic D order
and zero off D. Each of the two arrays has its own two caps.
"""
from pathlib import Path
from itertools import combinations
import json
from ag25_uniform import D, INDEX, code, columns, rows, f, dual, enumerate_cases


def group():
    choices = []
    for r in combinations([i for i in range(25) if i != 18], 5):
        h = code(r)
        c = columns(h)
        if c.bit_count() == 10 and rows(c) == h:
            choices.append(h)
    choices.sort()
    assert len(choices) == 5280
    block = choices[1250:1255]
    assert block == [527520,527874,527904,528000,528466]
    return block


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    data = json.loads(Path(__file__).with_suffix('.json').read_text(encoding="ascii"))
    block = group()
    X, _ = enumerate_cases()
    assert (len(D),len(X)) == (475,74480)
    assert set(block) <= X
    print("ranks 1250 to 1254", *block)
    item = data["obstruction"]
    assert item["scale"] == 1000000
    # M times the total is bounded by H mass times the largest deleted
    # amount plus X mass times d plus pointwise deficit sum times b.
    m, x, deficit = dual(item, X, set(block), item["scale"])
    assert deficit == item["loss"]
    assert m <= 1000000 and x <= 10000000 and deficit <= 1000000
    assert len(data["tables"]) == 2
    hits = set()
    for wanted, w in data["tables"]:
        assert len(w) == len(D) and all(type(z) is int and z >= 0 for z in w)
        def charge(r):
            return sum(w[INDEX[p]] for p in f(r) if p in INDEX)
        b = max(w)
        d = max(map(charge, X))
        slack = [sum(w)-charge(h)-10*d-b for h in block]
        assert [h for h,a in zip(block, slack) if a > 0] == wanted
        print("W, b, d, slacks", sum(w), b, d, *slack)
        hits.update(wanted)
    assert hits == set(block)
    print("Exactly two tables are necessary and sufficient.")


if __name__ == "__main__":
    verify()
