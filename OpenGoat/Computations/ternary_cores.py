"""Degree-one decoders and exact core classes for OpenGoat 85a3eaa171e9.

Use ternary_smith.py (and ternary_codes.py) from the same directory.
Rows are zero-based, with A, B and C in consecutive blocks. Column
indices always refer to the unmodified lexicographic 22-edge union.
"""
from collections import Counter
from itertools import combinations
from ternary_smith import UNION, matrix, eye, mul, classify, fmt


def peel(h):
    left = {j for j,t in enumerate(UNION) if set(t).isdisjoint(h)}
    cols = sorted(left)
    rows = eye(21)
    decoder = {}
    pivots = []
    while left:
        stars = [[j for j in left if v in UNION[j]] for v in range(21)]
        v = next((v for v in range(21) if len(stars[v]) == 1), None)
        if v is None:
            break
        j, = stars[v]
        pivots.append((v,j))
        decoder[j] = rows[v][:]
        left.remove(j)
        for w in UNION[j]:
            rows[w] = [a-b for a,b in zip(rows[w], decoder[j])]
    # Check every retrieved coefficient against the original columns.
    e = [UNION[j] for j in cols]
    if decoder:
        assert mul([decoder[j] for j in sorted(decoder)], matrix(e)) == [
            eye(len(cols))[cols.index(j)] for j in sorted(decoder)]
    core = [UNION[j] for j in sorted(left)]
    assert all(d >= 2 for d in Counter(v for t in core for v in t).values())
    return core, pivots, decoder


def row_colours(e):
    deg = [sum(v in t for t in e) for v in range(21)]
    signatures = {t: tuple(sorted(deg[v] for v in t)) for t in e}
    return [tuple(sorted(signatures[t] for t in e if v in t))
            for v in range(21)]


def transport(e, f):
    # Rows may move across the shore boundaries. All columns are distinct.
    s, t = row_colours(e), row_colours(f)
    if sorted(s) != sorted(t):
        return None
    options = [[j for j in range(21) if t[j] == s[i]] for i in range(21)]
    order = sorted((i for i in range(21) if s[i]), key=lambda i: len(options[i]))
    p = {}
    def go(a):
        if a == len(order):
            return True
        i = order[a]
        for j in options[i]:
            if j in p.values():
                continue
            p[i] = j
            # Equal multiset of columns restricted to the matched rows
            # is necessary at every node and sufficient at a leaf.
            used = set(p.values())
            l = Counter(tuple(sorted(p[v] for v in g if v in p)) for g in e)
            r = Counter(tuple(v for v in g if v in used) for g in f)
            if l == r and go(a+1):
                return True
            del p[i]
        return False
    if not go(0):
        return None
    for i, j in zip((i for i in range(21) if not s[i]),
                    (j for j in range(21) if not t[j]), strict=True):
        p[i] = j
    perm = tuple(p[i] for i in range(21))
    assert sorted(perm) == list(range(21))
    assert sorted(tuple(sorted(p[v] for v in g)) for g in e) == f
    return perm


def audit():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Union columns", *map(fmt, UNION))
    classes = []
    ok = []
    stalled_split = []
    for k in range(3):
        for h in combinations(range(21), k):
            e, pivots, decoder = peel(h)
            if not e:
                assert k == 2
                ok.append(h)
                continue
            if k == 2:
                if classify(e)[0] == "split":
                    stalled_split.append(h)
                continue
            for f, members in classes:
                p = transport(f, e)
                if p is not None:
                    members.append((h, p))
                    break
            else:
                classes.append((e, [(h, tuple(range(21)))]))
    print("Minimum 2. All", len(ok), "peelable pairs", *map(fmt,ok))
    print("Additional stalled pairs with split core", len(stalled_split),
          *map(fmt, stalled_split))
    print("Exact classes of cores for size 0 or 1", len(classes))
    assert sum(len(m) for e,m in classes) == 22
    # A shorter invariant independently separates all representatives.
    signatures = set()
    for e, _ in classes:
        deg = Counter(v for g in e for v in g)
        signatures.add(tuple(sorted(tuple(sorted(deg[v] for v in g)) for g in e)))
    assert len(signatures) == len(classes)
    print("Each transport maps the representative onto the indicated core.")
    print("Column permutation is induced by the row permutation on triples.")
    for i,(e, members) in enumerate(classes):
        label, factors, w = classify(e)
        assert label == "rank"
        odd = [j for j,x in enumerate(w) if x % 2]
        assert odd and all(sum(v in e[j] for j in odd)%2 == 0 for v in range(21))
        print("Class", i, "columns", fmt(UNION.index(g) for g in e),
              "rank", len(factors), "zero XOR", fmt(UNION.index(e[j]) for j in odd))
        for h,p in members:
            print("  H", fmt(h), "permutation", fmt(p))
    print("First optimum", fmt(ok[0]))
    e,pivots,decoder = peel(ok[0])
    print("Pivots row,column", *map(fmt,pivots))
    print("Original column followed by decoder row")
    for j in sorted(decoder):
        print(j, *decoder[j])


if __name__ == "__main__":
    audit()
