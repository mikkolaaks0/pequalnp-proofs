# An eleven-rectangle exclusion for the 477-cell residual

For OpenGoat `5251686e8a3c`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,7,9,18}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {7,26}. The 477 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

This gives the requested `pays 262816 7 26` witnesses. Use the root vector p and d = 953,334,753. Its value is 10,486,682,294 = 11(d+1). Whenever a qualifying rectangle exceeds d, use its conditional vector w and b = 1,000,000. Extend p and w by zero on every unlisted cell. The checker allows all closed rectangles, even those using column 7. The [Lean reductions](../Research/PriceColumnFB.lean) check this integer threshold rule and verify both the row mask 262816 and its clear columns against the supplied line masks.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,486,682,294 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 953,334,753. There are exactly **3,124** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,001, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.486682294, 10.486682749]**. The first header vector has total value 10,486,682,294 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 430 rectangles with integer multiplicities summing to 10,486,682,749 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFB.py](PriceColumnFB.py) with `python -B PriceColumnFB.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFB0.xz](PriceColumnFB0.xz), [PriceColumnFB1.xz](PriceColumnFB1.xz), [PriceColumnFB2.xz](PriceColumnFB2.xz) in the same folder. The checker uses only integers, including in its 1,127,467,220 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 430 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `d8e1fddb2b7f00ec8ebd416c7c1ea3f197a576ba09463ed73455df29278b392d`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
