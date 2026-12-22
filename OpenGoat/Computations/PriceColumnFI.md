# An eleven-rectangle exclusion for the 477-cell residual

For OpenGoat `753728fa7d30`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,9,10,15}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {2,16}. The 477 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

For `pays 34336 2 16`, use the first vector p, extended by zero, and d = 950226559. Each legal rectangle above that threshold has its own conditional vector w and b = 1,000,000. The load test allows every closed rectangle, including those containing column 2. Thus the extra restriction on that column is unnecessary. The [Lean proof](../Research/PriceColumnFI.lean) checks both directions of the point and line mask conversion, the exact threshold and the final strict numerical comparison.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,452,492,150 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 950,226,559. There are exactly **3,168** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,006, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.452492150, 10.452492582]**. The first header vector has total value 10,452,492,150 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 417 rectangles with integer multiplicities summing to 10,452,492,582 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFI.py](PriceColumnFI.py) with `python -B PriceColumnFI.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFI0.xz](PriceColumnFI0.xz), [PriceColumnFI1.xz](PriceColumnFI1.xz), [PriceColumnFI2.xz](PriceColumnFI2.xz) in the same folder. The checker uses only integers, including in its 1,143,347,040 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 417 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `315d2a38e3c8050260fbfc49de9d835a389045aa76d060044dfdbcef5692240f`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
