"""Simultaneous degree-one peeling for OpenGoat 8ce92be650a1.

Use with ternary_codes.py. All column masks refer to the unmodified
lexicographic order of triples within a single code. A round removes a
column only once even if two or three of its vertices qualify.
"""
from collections import Counter
from ternary_codes import CODES, triples, encode

H = (0, 7, 18, 19, 20)


def incidence(rows):
    return [encode(i for i, t in enumerate(rows) if v in t) for v in range(21)]


def avoiding(stars, removed, n=18):
    active = (1 << n)-1
    for v in removed:
        active &= ~stars[v]
    return active


def round_one(stars, active):
    cut = 0
    for col in stars:
        part = col & active
        if part and not part & (part-1):
            cut |= part
    return cut


def layers(stars, removed, n=18):
    active = avoiding(stars, removed, n)
    result = []
    while active:
        cut = round_one(stars, active)
        if not cut:
            break
        result.append(cut)
        active ^= cut
    return result, active


def plain(rows, removed):
    # Independent reference, working directly with sets of indices.
    left = {j for j,t in enumerate(rows) if set(t).isdisjoint(removed)}
    steps = []
    while left:
        deg = Counter(v for j in left for v in rows[j])
        cut = {j for j in left if any(deg[v] == 1 for v in rows[j])}
        if not cut:
            break
        left -= cut
        steps.append(encode(cut))
    return steps, encode(left)


def fixed():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Removed vertices:", *H)
    print("code columns avoiding first-cut core rounds all successive cuts (hex)")
    for code in CODES:
        rows = triples(code)
        stars = incidence(rows)
        active = avoiding(stars, H)
        first = round_one(stars, active)
        steps, core = layers(stars, H)
        assert len(rows) == 18 and (steps, core) == plain(rows, H)
        assert first == (steps[0] if steps else 0)
        assert active == encode(j for j,t in enumerate(rows) if not set(t) & set(H))
        assert active == sum(steps)+core
        print(code, len(rows), f"{active:05x}", f"{first:05x}", f"{core:05x}",
              len(steps), *(f"{s:05x}" for s in steps))


if __name__ == "__main__":
    fixed()
