# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `c925264f8f09`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,10,15,18}, taking all their common clear columns. Delete their cells and those of the maximal block on column 2. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The residual is exactly E(2) from the task. The hypothesis `covers j U` with j = 2 makes every product a clear rectangle and says that the eleven products cover this set. This already contradicts the certificate, independently of reduction, ordering, the number of large products or the charge test.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,540,206,572 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 958,200,597. There are exactly **2,615** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,004, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.540206572, 10.540207029]**. The first header vector has total value 10,540,206,572 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 436 rectangles with integer multiplicities summing to 10,540,207,029 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFG.py](PriceColumnFG.py) with `python -B PriceColumnFG.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFG0.xz](PriceColumnFG0.xz), [PriceColumnFG1.xz](PriceColumnFG1.xz) in the same folder. The checker uses only integers, including in its 943,766,575 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 436 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `6057cee84f431ff6b9614f000c48f4231cb31be6a0a906dbf8d4f248fcdec246`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
