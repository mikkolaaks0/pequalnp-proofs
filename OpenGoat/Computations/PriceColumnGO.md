# An eleven-rectangle exclusion for the 478-cell residual

For OpenGoat `0103e553267a`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,10,15,18}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,24}. The 478 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

This is an extension of the task to another allowed second row mask, 295968. Suppose only one further rectangle contains the shared column 24. That rectangle has to contain all eleven rows {2,3,7,9,11,14,17,19,21,22,24} outside the first two row sets that are clear on this column. The common clear columns of those eleven rows are exactly {0,24}. When the third rectangle also uses the other column, it lies inside the deleted block. When it uses the shared column alone, every cell it covers outside the first two blocks is one of the eleven required entries, also deleted. Either way, the remaining eleven rectangles must cover this residual. This is impossible by the certificate below, so this shared column occurs at least four times in any fourteen-block cover with the two prescribed openings.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,469,936,823 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 951,812,438. There are exactly **3,240** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,032, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.469936823, 10.469937256]**. The first header vector has total value 10,469,936,823 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 422 rectangles with integer multiplicities summing to 10,469,937,256 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGO.py](PriceColumnGO.py) with `python -B PriceColumnGO.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGO0.xz](PriceColumnGO0.xz), [PriceColumnGO1.xz](PriceColumnGO1.xz), [PriceColumnGO2.xz](PriceColumnGO2.xz) in the same folder. The checker uses only integers, including in its 1,169,332,200 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 422 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `277b589bdc9d5d69ddecbedda397d931a2829f3df97c60803fc6b0843450781e`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
