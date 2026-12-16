"""Exact third-slot orbit census for the marked column of AG(2,5).

Place this next to ag25_marked.py and run python ag25_triples.py. Standard
output is the table. Masks are in the original coordinates of 2f3d1d740b7c.
A row in the table gives the least (A,B,C) in lexicographic row-mask order.
The 25 final digits, indexed from zero, give visits still required to reach
three, after the three slots shown. Multiplicities count ordered slots with
distinguished mark. The last multiplicity ranges over marks 8 through 14.
"""
import sys
from ag25_marked import ALL, LINES, MARK, bits, code, columns, group, marked, move, pair_orbits
from itertools import combinations
from collections import Counter


def thirds(j):
    candidates = set()
    for points in combinations(range(25), 6):
        s = code(points)
        if not s & LINES[j]:
            continue
        c = columns(s)
        if c.bit_count() != 9:
            continue
        closure = ALL
        for ell in bits(c):
            closure &= ~LINES[ell]
        if closure == s:
            candidates.add(s)
    return candidates


def census():
    col, starts, pairs = marked()
    G = group()
    candidates = thirds(MARK)
    # Independent closure check for the six-row candidates. There are exactly
    # 1,000 closed six-by-nine boxes in the plane and 700 omit column 8.
    from ag25_marked import closed_rows
    all_sixes = {s for s in closed_rows(ALL) if s.bit_count() == 6 and columns(s).bit_count() == 9}
    assert len(all_sixes) == 1000
    assert {s for s in all_sixes if s & LINES[MARK]} == candidates
    assert len(candidates) == 700
    direct = Counter()
    # Enumerate ordered slots, without imposing distinct row masks.
    for a, b in pairs:
        for c in candidates:
            direct[col[b].bit_count()] += 1
    print("A B C pair_orbit third_orbit stabilizer mark8 seven_marks deficits_0_to_24")
    counts, total = [], Counter()
    for a, b, m, H in pair_orbits(pairs, G):
        remaining = set(candidates)
        n = subtotal = 0
        while remaining:
            c = min(remaining)
            orbit = {move(p, c) for p in H}
            assert orbit <= remaining
            remaining -= orbit
            f = sum(move(p, c) == c for p in H)
            assert f * len(orbit) == len(H)
            # Directly transporting the ordered triple is a separate size check.
            mult = len({(move(p, a), move(p, b), move(p, c)) for p in G})
            assert mult == m * len(orbit) and mult * f == len(G)
            deficits = ''.join(str(3 - sum((s >> i) & 1 for s in (a, b, c))) for i in range(25))
            assert sum(map(int, deficits)) == 75 - a.bit_count() - b.bit_count() - 6
            print(a, b, c, m, len(orbit), f, mult, 7 * mult, deficits)
            total[col[b].bit_count()] += mult
            n += 1
            subtotal += mult
        assert subtotal == m * len(candidates)
        counts.append(n)
    assert total == direct
    assert sum(total.values()) == 1_206_800
    assert sum(counts) == 3184
    return counts, total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    census()
