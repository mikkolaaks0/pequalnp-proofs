"""A consecutive five-mask counterexample for OpenGoat da6a1050e421.

Needs ag25_uniform.py and the matching ag25_group.json in the same folder.
Entries in H and X are full row masks and integer coefficients.
"""
from itertools import combinations
from pathlib import Path
import json
from ag25_uniform import D, INDEX, code, rows, columns, f, enumerate_cases, dual


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    package = json.loads(Path(__file__).with_suffix('.json').read_text(encoding="ascii"))
    data = package["whole"]
    masks = []
    for group in combinations([i for i in range(25) if i != 18], 5):
        h = code(group)
        c = columns(h)
        if c.bit_count() == 10 and rows(c) == h:
            masks.append(h)
    masks.sort()
    X, _ = enumerate_cases()
    # Independent check from the full list of closed comparison sets.
    assert masks == sorted(r for r in X if r.bit_count() == 5
                           and not r >> 18 & 1 and columns(r).bit_count() == 10)
    assert len(masks) == 5280
    block = masks[5*365:5*366]
    assert block == [1099792, 1101952, 1106432, 1114154, 1114181]
    print("deletions, groups:", len(masks), len(masks)//5)
    print("group 366, positions 1826-1830 (one-based):", block)
    assert set(dict(data["H"])) == set(block)
    assert dual(data, X, set(block), 100008) == (99802, 998217, 0)
    # For W=w(D), Z=max w(D intersect f(H)) in this block:
    # 100008 W <= 99802 Z + 998217 d, whence W-Z < 10d when d>0.
    # For d=0 the same argument gives W-Z <= 0.

    # There is no single valid vector for any four of the five deletions.
    # In fact a particular triple already obstructs uniform pricing.
    missing = set()
    for item in package['subsets']:
        h = set(dict(item['H']))
        assert h < set(block)
        coeff = dual(item, X, h, item['scale'])
        assert coeff[2] == item['loss']
        if len(h) == 4:
            missing.update(set(block) - h)
        else:
            assert h == {1101952, 1106432, 1114181}
    assert missing == set(block)
    assert any(len(item['H']) == 3 for item in package['subsets'])

    # Two price vectors suffice. All prices are listed in lexicographic
    # order on D, zero elsewhere.
    reached = set()
    assert len(package['prices']) == 2
    for group, w in package['prices']:
        assert set(group) <= set(block)
        assert len(w) == len(D) and all(type(z) is int and z >= 0 for z in w)
        def charge(r):
            return sum(w[INDEX[p]] for p in f(r) if p in INDEX)
        b, d = max(w), max(map(charge, X))
        gap = min(sum(w) - charge(r) - 10*d - b for r in group)
        assert gap > 0
        reached.update(group)
        print("masks, b, d, minimum slack:", group, b, d, gap)
    assert reached == set(block)


if __name__ == "__main__":
    verify()
