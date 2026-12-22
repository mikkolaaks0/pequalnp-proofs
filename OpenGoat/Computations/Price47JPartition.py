"""Audit the gain-47 partition independently of the five price verifiers.

Run the individual checks first. This file checks the case split and
the number of tests, while the individual scripts check the actual loads.
"""
from Price49A import starters, rectangles, area, D, clear, ROW


def labels(s, t):
    x, y, z = (bool(t >> j & 1) for j in (24,20,9))
    return [label for label, good in [
        ("J", x),
        ("AG", not x and y),
        ("I", not (x or y or z)),
        ("K", s.bit_count() >= 6 and not (x or y) and z),
        ("AU", s.bit_count() <= 2 and not (x or y) and z)
    ] if good]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    expected = {"I":[8478,2204061144,1161],"J":[8145,2116192307,1395],"K":[4466,1169918529,757],"AG":[8451,2201433640,926],"AU":[3674,950469916,609]}
    ss = [s for s in starters() if s.bit_count() <= 2 or s.bit_count() >= 6]
    assert len(ss) == len(set(ss)) == 27
    r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
    assert len(r) == len({u for u,b in r}) == 262930
    cnt = {label: [0,0,set()] for label in expected}
    union = set()
    for s in ss:
        d = D & ~area(s, clear(s))
        first = [u for u,b in r if (d & b).bit_count() == 47]
        legal = sum((d & b).bit_count() <= 47 for _,b in r)
        for t in first:
            label, = labels(s,t)
            group = cnt[label]
            group[0] += 1
            group[1] += legal
            group[2].add(t)
        union.update(first)
    actual = {label:[n,m,len(c)] for label,(n,m,c) in cnt.items()}
    assert actual == expected
    assert len(union) == 4482
    assert sum(v[0] for v in actual.values()) == 33214
    assert sum(v[1] for v in actual.values()) == 8642075536
    print("Distinct second choices:",len(union))
    print("Pairs:",sum(v[0] for v in actual.values()))
    print("Comparisons:",sum(v[1] for v in actual.values()))


if __name__ == "__main__":
    main()
