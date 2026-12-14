"""Exact weight certificates for the three branches of OpenGoat d456540d4340.

Run with Python 3.10+ and NumPy from an intact checkout. The six-row
tables are in the sibling directory AG3133. Use --branch short, six or
long to run one part. The default checks all the tables. No optimizer or
network access is needed.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import numpy as np


M = (34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688)
ROWS = range(25)
COLS = range(30)
ROOT = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def free(i, j):
    return not (M[i] >> j) & 1


def columns(u):
    return [j for j in COLS if all(free(i, j) for i in u)]


def code(u):
    return sum(1 << i for i in u)


def grid(u, v):
    return {(i, j) for i in u for j in v}


def residual():
    cells = {(i, j) for i in ROWS for j in COLS if i != 10 and free(i, j)}
    cells -= grid((0, 1, 5, 6, 13, 23), (2, 4, 7, 8, 12, 19, 23, 24, 28))
    for u in [(3, 10), (9, 10, 16, 22)]:
        cells -= grid(u, columns(u))
    check(len(cells) == 476, "residual")
    return sorted(cells)


def closed_supports():
    # Closed sets are exactly intersections of column supports.
    # Start with the empty intersection and consider every column.
    states = {(1 << 25) - 1}
    for j in COLS:
        mask = code(i for i in ROWS if free(i, j))
        states.update({s & mask for s in states})
    return states


def rectangle_table(cells, states):
    # Entry (k, j) encodes which of cells[8*j:8*j+8] belong to
    # rectangle k. Each group of eight cells represents a byte.
    supports = np.array(sorted(states), dtype=np.uint32)
    rows = np.array([code(i for i in ROWS if not free(i, j)) for j in COLS],
                    dtype=np.uint32)
    out = []
    for pos in range(0, len(cells), 8):
        bits = np.zeros(len(supports), dtype=np.uint8)
        for k, (i, j) in enumerate(cells[pos:pos + 8]):
            inside = ((supports >> i) & 1) & ((supports & rows[j]) == 0)
            bits |= inside.astype(np.uint8) << k
        out.append(bits)
    return out


def families(cells, states):
    """Enumerate all closed supports by intersections, with no row-size filter."""
    free_masks = [code(i for i in ROWS if free(i, j)) for j in COLS]
    indexed = {e: k for k, e in enumerate(cells)}
    result = {}
    avoiding = Counter()
    gain_counts = Counter()
    first = set()
    best_deletion = 0
    for b in states:
        size = b.bit_count()
        js = [j for j, a in enumerate(free_masks) if b & a == b]
        if size * len(js) < 48:
            continue
        u = [i for i in ROWS if (b >> i) & 1]
        hits = [indexed[i, j] for i in u for j in js if (i, j) in indexed]
        if len(hits) < 48:
            continue
        # A proper subset with this closure has the same columns,
        # and omits at least one row. Every single-row deletion
        # already drops the gain strictly below 48.
        used = Counter(cells[k][0] for k in hits)
        best_deletion = max(best_deletion, len(hits) - min(used[i] for i in u))
        check(best_deletion < 48, ("nonclosed support", b))
        check(10 not in u, ("row ten", b))
        if 8 not in js:
            avoiding[len(hits)] += 1
        gain_counts[size, len(hits)] += 1
        loss = size * len(js) - len(hits)
        if size < 6:
            check((size, len(js)) in [(4, 12), (5, 10)], "small shape")
            check(all(sum(not free(i, j) for i in u) <= 2 for j in COLS), "arc")
            first.add(b)
        if size > 6:
            check((size, len(js)) in [(7, 7), (8, 6), (10, 5)], "large shape")
            check(code(i for i in ROWS if all(free(i, j) for j in js)) == b, "closure")
        result[b] = (size, loss, hits)
    # The four small-arc statements do not assume closure. Check those
    # hypotheses independently so omitting closure cannot add a case.
    other = set()
    for k in (4, 5):
        for u in combinations(ROWS, k):
            js = columns(u)
            if (k, len(js)) not in [(4, 12), (5, 10)]:
                continue
            if len(grid(u, js).intersection(indexed)) < 48:
                continue
            if all(sum(not free(i, j) for i in u) <= 2 for j in COLS):
                other.add(code(u))
    check(other == first, "small-arc domain")
    check(avoiding == {48: 37, 49: 38, 50: 13, 51: 13}, ("pinned", avoiding))
    check(len(result) == 2057 and len(states) == 360907, "domain size")
    check(Counter(a for a, _, _ in result.values()) ==
          {4: 520, 5: 563, 6: 571, 7: 344, 8: 34, 10: 25}, "support classes")
    check(best_deletion == 45, "deletion bound")
    print("Maximum gain after deleting one row at fixed columns", best_deletion)
    print("All eligible supports by size and gain", sorted(gain_counts.items()))
    print("Avoiding row 10 and column 8", sum(avoiding.values()), sorted(avoiding.items()))
    return result


def group(size):
    return "short" if size < 6 else "six" if size == 6 else "long"


def certificates(choose):
    for category, count, folder, prefix in [
        ("short", 16, ROOT, "short"),
        ("six", 12, ROOT.parent / "AG3133", "bank"),
        ("long", 6, ROOT, "long"),
    ]:
        if choose not in ("all", category):
            continue
        for k in range(1, count + 1):
            file = folder / f"{prefix}{k:02d}.txt"
            for line in file.read_text(encoding="ascii").splitlines():
                b, d, *nums = map(int, line.split())
                check(group(b.bit_count()) == category, ("wrong file", b))
                yield b, d, nums


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--branch", choices=("all", "short", "six", "long"), default="all")
    choose = parser.parse_args().branch
    cells = residual()
    states = closed_supports()
    cases = families(cells, states)
    wanted = {b: hits for b, (size, _, hits) in cases.items()
              if choose in ("all", group(size))}
    table = rectangle_table(cells, states)
    # This limit keeps every possible sum <= 476 * 33 * 10**6,
    # far below 2**63. The exact integer computation below is
    # independent of the floating-point search for the witnesses.
    seen = set()
    low = None
    high = 0
    lookup = np.array([[(b >> k) & 1 for k in range(8)]
                       for b in range(256)], dtype=np.int64)
    for b, d, nums in certificates(choose):
        check(b in wanted and b not in seen, ("mask", b))
        check(0 < d <= 10**6, ("denominator", b))
        check(len(nums) == 476 and all(0 <= n <= 33*d for n in nums), ("weights", b))
        check(all(nums[i] == 0 for i in wanted[b]), ("support", b))
        total = sum(nums)
        check(total >= 5044*d, ("total", b))
        weights = np.array(nums + [0]*4, dtype=np.int64).reshape(-1, 8)
        sums = np.zeros(len(states), dtype=np.int64)
        for indices, w in zip(table, weights):
            sums += np.take(lookup @ w, indices, mode="clip")
        maximum = int(sums.max())
        check(maximum <= 500*d, ("rectangle", b))
        value = Fraction(total, d)
        low = min(value, low) if low is not None else value
        high = max(high, Fraction(maximum, d))
        seen.add(b)
    check(seen == set(wanted), "missing support")
    print("Verified", len(seen), "supports and", len(states), "closed row sets")
    print("Rectangle inequalities", len(states) * len(seen))
    print("Minimum mass", low, "maximum rectangle weight", high)


if __name__ == "__main__":
    main()
