# An eleven-rectangle exclusion for the 473-cell residual

For OpenGoat `d42dfdf19e0d`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,20}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,1,2,6,12,14,15,19,20,24,26,28}. The 473 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In the task X is fixed to {3,14,23,24}. Its row set is exactly the common clear rows on the specified columns. The equality in the row-3 pair condition places X in V, even if the two entries of the displayed pair happen to coincide. Erase X, leaving at most eight rectangles. For each of the three colors of the cells in H left uncovered by V, take the set of its rows and all their common clear columns. Every cell of that color belongs to the resulting rectangle, by applying the condition on ordered pairs of cells to a representative of each row and to the cell itself. These eight plus three rectangles would cover every cell of H outside the rectangle of X. The contradiction is independent of the payment estimate and even the row-20 pair. See [the projection and erasure lemmas](../Research/PriceColumnHA.lean), with m = 8 and k = 3.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,395,288,548 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 945,026,231. There are exactly **4,181** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,006, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.395288548, 10.395288987]**. The first header vector has total value 10,395,288,548 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 430 rectangles with integer multiplicities summing to 10,395,288,987 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnHF.py](PriceColumnHF.py) with `python -B PriceColumnHF.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnHF0.xz](PriceColumnHF0.xz), [PriceColumnHF1.xz](PriceColumnHF1.xz), [PriceColumnHF2.xz](PriceColumnHF2.xz) in the same folder. The checker uses only integers, including in its 1,508,943,805 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 430 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `10005434df7f9fa4e4c9035d6be0f02f77431b88a95fe7379a808cd5a735a6e4`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
