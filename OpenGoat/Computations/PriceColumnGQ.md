# An eleven-rectangle exclusion for the 495-cell residual

For OpenGoat `e6bcba524c9f`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,10,19}, taking all their common clear columns. Delete their cells and those of the maximal block on column 24. The 495 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

This is an extension of the task to another allowed second row mask, 525352. Suppose only one further rectangle contains the shared column 24. That rectangle has to contain all eleven rows {2,7,9,11,14,15,17,18,21,22,24} outside the first two row sets that are clear on this column. The common clear columns of those eleven rows are exactly {24}. Thus after deleting the third block the eleven remaining rectangles would have to cover at least the residual above. This is impossible by the certificate below, so this shared column occurs at least four times in any fourteen-block cover with the two prescribed openings.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,570,604,084 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,964,007. There are exactly **2,281** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,020, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.570604084, 10.570604528]**. The first header vector has total value 10,570,604,084 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 427 rectangles with integer multiplicities summing to 10,570,604,528 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGQ.py](PriceColumnGQ.py) with `python -B PriceColumnGQ.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGQ0.xz](PriceColumnGQ0.xz), [PriceColumnGQ1.xz](PriceColumnGQ1.xz) in the same folder. The checker uses only integers, including in its 823,224,305 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 427 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `1cd27fb66e40c74bf753b171842ef6bc020b23c7bd5411a8e4ccfe84245c8716`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
