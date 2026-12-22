# An eleven-rectangle exclusion for the 479-cell residual

For OpenGoat `23ed2592e406`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,10,19}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {7,22}. The 479 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The third block has all rows clear in both columns 7 and 22. Its common columns are exactly those two. In `23ed2592e406`, `89a8bd7f123a` and `094fb3bc4ad7` the lengths give |T| + |R| + |Q| = 2 + 9 = 11. In `4ac1597d4d3a` the lengths are 2, 7 and 2, respectively. In `9f1339ccfcf3`, `7050fdf12589` and `6dc3d02e2f7c` they are 2, 6 and 3. In every version the covering clause of `fit` would therefore supply an eleven-rectangle cover after removing these three blocks. So the hypotheses are inconsistent, without using any of the area, ordering, row membership or quota conditions.

[Lean checks the three length patterns and the reduction to the same residual](../Research/PriceColumnFF.lean). The seven statements differ in their other hypotheses or their conclusions. Each requires `fit`, which is excluded here.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,498,026,803 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 954,366,072. There are exactly **2,923** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,011, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.498026803, 10.498027254]**. The first header vector has total value 10,498,026,803 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 424 rectangles with integer multiplicities summing to 10,498,027,254 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFF.py](PriceColumnFF.py) with `python -B PriceColumnFF.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFF0.xz](PriceColumnFF0.xz), [PriceColumnFF1.xz](PriceColumnFF1.xz), [PriceColumnFF2.xz](PriceColumnFF2.xz) in the same folder. The checker uses only integers, including in its 1,054,925,315 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 424 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `b47dd156a8017f0c45370ab64025d59ae32a912ead19b907e92bcb67fd9bd5b5`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
