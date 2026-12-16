"""Local degree-four certificates for 1f0b4deb6e86, Python 3.10+.

Use ag25_marked.py, ag25_burnside.py, ag25_inventory.py. As in
ag25_twotriples.py the affine group exhausts table symmetries. Minimize
over the entire stabilizer BEFORE filtering row zero. Witness columns are
recoverable from the listed row masks as all lines missing those points.
Different rows have independent local witnesses; no joint cover is claimed.
"""
from collections import Counter
from itertools import combinations
from ag25_marked import MASKS, LINES, affine, bits, code, columns, move
from ag25_inventory import clear_rows
from ag25_burnside import candidates


B = code([0, 1, 5])
W = clear_rows(B)


def minima():
    group = [p for p in affine() if move(p, W) == W]
    assert len(group) == 8 and columns(W) == B
    for p in group:
        q = tuple(LINES.index(move(p, line)) for line in LINES)
        assert sorted(q) == list(range(30)) and move(q, B) == B
    tops = candidates()
    seen, ans = set(), {}
    for r in sorted(tops):
        if r in seen:
            continue
        orbit = {move(p, r) for p in group}
        assert min(orbit) == r and orbit <= tops.keys() and orbit.isdisjoint(seen)
        seen.update(orbit)
        if r & 1 == 0:
            ans[r] = (tops[r], len(orbit))
    assert len(seen) == len(tops) == 1000 and len(ans) == 110
    return ans


def local(i, reps):
    need = columns(1 << i) & ~B
    options = []
    for four in combinations([j for j in range(25) if i != j], 4):
        s = code(four) | (1 << i)
        options.append((s, columns(s)))
    # Bit u represents the u-th five-row box through i.
    avail = {j: code(u for u, (s, c) in enumerate(options) if c >> j & 1)
             for j in bits(need)}

    def find(goal, n):
        if n == 1:
            ok = (1 << len(options)) - 1
            for j in bits(goal):
                ok &= avail[j]
                if not ok:
                    return None
            return (options[(ok & -ok).bit_length()-1][0],)
        for s, c in options:
            extra = find(goal & ~c, n-1)
            if extra:
                return (s,) + extra
        return None

    triples = find(need, 3)
    result = {}
    for r, (c, size) in reps.items():
        hit = (r >> i) & 1
        visits = find(need & ~c, 2) if hit else triples
        assert visits and len(visits) + 1 + hit == 4
        covered = B | (c if hit else 0)
        for s in visits:
            cols = columns(s)
            assert s.bit_count() == 5 and s >> i & 1
            assert clear_rows(cols) == s and cols.bit_count() >= 3
            covered |= cols
        assert covered == ((1 << 30) - 1) ^ MASKS[i]
        result[r] = visits
    return result


def report():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    reps = minima()
    witness = {i: local(i, reps) for i in bits(W)}
    print("B", B, "W", W, "rows", *bits(W))
    print("least_rows columns orbit_size local_degree_four_rows")
    for r, (c, n) in reps.items():
        possible = code(i for i in bits(W) if witness[i][r])
        assert possible == W
        print(r, c, n, possible)
    print("least_rows row remaining_visits_as_row_masks")
    for r in reps:
        for i in bits(W):
            print(r, i, *witness[i][r])
    hist = Counter((r & W).bit_count() for r in reps)
    print("by_rows_shared_with_opening", dict(sorted(hist.items())))
    print("candidates", len(reps), "local_witnesses", len(reps)*len(witness))


if __name__ == "__main__":
    report()
