# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `0103e553267a`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,10,15,18}, taking all their common clear columns. Delete their cells and those of the maximal block on column 4. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

This is an extension of the task to another allowed second row mask, 295968. Suppose only one further rectangle contains the shared column 4. That rectangle has to contain all eleven rows {2,3,7,8,11,12,16,17,20,21,22} outside the first two row sets that are clear on this column. The common clear columns of those eleven rows are exactly {4}. Thus after deleting the third block the eleven remaining rectangles would have to cover at least the residual above. This is impossible by the certificate below, so this shared column occurs at least four times in any fourteen-block cover with the two prescribed openings.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,575,978,859 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 961,452,623. There are exactly **2,408** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,001, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.575978859, 10.575979326]**. The first header vector has total value 10,575,978,859 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 439 rectangles with integer multiplicities summing to 10,575,979,326 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGN.py](PriceColumnGN.py) with `python -B PriceColumnGN.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGN0.xz](PriceColumnGN0.xz), [PriceColumnGN1.xz](PriceColumnGN1.xz) in the same folder. The checker uses only integers, including in its 869,059,240 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 439 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `80427d87b837d821a462e52fc8093580aba8bf7e50d2bdde6c6d3024fcf73d7e`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
