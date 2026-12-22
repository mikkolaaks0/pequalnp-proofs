# An eleven-rectangle exclusion for the 477-cell residual

For OpenGoat `ee81450b2ac4`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {4,5,10,15}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {2,14}. The 477 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

This is an extension of the task to the other shared column of second row mask 33840. Suppose only one further rectangle contains the shared column 2. That rectangle has to contain all eleven rows {3,8,9,11,14,16,18,19,20,21,24} outside the first two row sets that are clear on this column. The common clear columns of those eleven rows are exactly {2,14}. When the third rectangle also uses the other column, it lies inside the deleted block. When it uses the shared column alone, every cell it covers outside the first two blocks is one of the eleven required entries, also deleted. Either way, the remaining eleven rectangles must cover this residual. This is impossible by the certificate below, so this shared column occurs at least four times in any fourteen-block cover with the two prescribed openings.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,456,278,074 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 950,570,733. There are exactly **3,159** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,004, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.456278074, 10.456278496]**. The first header vector has total value 10,456,278,074 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 414 rectangles with integer multiplicities summing to 10,456,278,496 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGT.py](PriceColumnGT.py) with `python -B PriceColumnGT.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGT0.xz](PriceColumnGT0.xz), [PriceColumnGT1.xz](PriceColumnGT1.xz), [PriceColumnGT2.xz](PriceColumnGT2.xz) in the same folder. The checker uses only integers, including in its 1,140,098,895 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 414 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `740420bbd6c506b51c5db0666757e4ee3893527120d9bfc7844bf3e8616ca98c`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
