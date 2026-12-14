"""Exact certificate check for OpenGoat 3133b4b4464c. Requires NumPy.

The input contains one record per qualifying support. Each line is a
25-bit row mask, a common positive denominator, then the 476 numerators
on residual cells, in lexicographic (row, column) order. Every omitted
cell has weight zero. This verifier uses no optimizer or floating point.
"""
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


def eligible(cells, states):
    # A direct pass over all C(25,6) candidate supports.
    cell_set = set(cells)
    wanted = {}
    for u in combinations(ROWS, 6):
        b = code(u)
        if b not in states:
            continue
        v = grid(u, columns(u)) & cell_set
        if len(v) >= 48:
            wanted[b] = [i for i, e in enumerate(cells) if e in v]
    return wanted


def certificates():
    for bank in range(1, 13):
        file = ROOT / f"bank{bank:02d}.txt"
        for line in file.read_text(encoding="ascii").splitlines():
            b, d, *nums = map(int, line.split())
            yield b, d, nums


def main():
    cells = residual()
    states = closed_supports()
    wanted = eligible(cells, states)
    check(len(wanted) == 571, "support count")
    table = rectangle_table(cells, states)
    # This limit keeps every possible sum <= 476 * 33 * 10**6,
    # far below 2**63. The exact integer computation below is
    # independent of the floating-point search for the witnesses.
    seen = set()
    low = None
    high = 0
    lookup = np.array([[(b >> k) & 1 for k in range(8)]
                       for b in range(256)], dtype=np.int64)
    for b, d, nums in certificates():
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
    print("Minimum mass", low, "maximum rectangle weight", high)


if __name__ == "__main__":
    main()
