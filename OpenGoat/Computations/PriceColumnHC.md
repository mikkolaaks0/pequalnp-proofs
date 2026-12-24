# An eleven-rectangle exclusion for the 473-cell residual

For OpenGoat `35acc0af445d`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,20}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,6,7,10,12,15,16,17,21,27,29}. The 473 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In the task X is fixed to {3,4,6,17}. Its row set is exactly the common clear rows on the specified columns. The equality in the row-3 pair condition places X in V, even if the two entries of the displayed pair happen to coincide. Erase X, leaving at most eight rectangles. For each of the three colors of the cells in H left uncovered by V, take the set of its rows and all their common clear columns. Every cell of that color belongs to the resulting rectangle, by applying the condition on ordered pairs of cells to a representative of each row and to the cell itself. These eight plus three rectangles would cover every cell of H outside the rectangle of X. The contradiction is independent of the payment estimate and even the row-20 pair. See [the projection and erasure lemmas](../Research/PriceColumnHA.lean), with m = 8 and k = 3.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,426,899,134 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 947,899,921. There are exactly **3,810** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,015, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.426899134, 10.426899601]**. The first header vector has total value 10,426,899,134 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 437 rectangles with integer multiplicities summing to 10,426,899,601 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnHC.py](PriceColumnHC.py) with `python -B PriceColumnHC.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnHC0.xz](PriceColumnHC0.xz), [PriceColumnHC1.xz](PriceColumnHC1.xz), [PriceColumnHC2.xz](PriceColumnHC2.xz) in the same folder. The checker uses only integers, including in its 1,375,048,050 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 437 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `c6535b202d2a2c8c73e38c56187562cfdfe43f2b221cdb3d0f6fb3c15b067d60`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
