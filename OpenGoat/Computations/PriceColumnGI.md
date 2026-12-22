# An eleven-rectangle exclusion for the 495-cell residual

For OpenGoat `e6bcba524c9f`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,16,19}, taking all their common clear columns. Delete their cells and those of the maximal block on column 12. The 495 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The sum of distinct powers of two encoding b uniquely forces the row set {3,5,16,19} because its value is 589864. The hypothesis `fit` requires all common clear columns and no other columns. The singleton column of t must be j. Thus after deleting j and the openings, T has to cover the displayed residual with eleven clear rectangles. Here j = 12. The certificate rules out this case without restrictions on ordering, quotas or multiplicities.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,572,882,388 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 961,171,126. There are exactly **2,415** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,039, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.572882388, 10.572882858]**. The first header vector has total value 10,572,882,388 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 444 rectangles with integer multiplicities summing to 10,572,882,858 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGI.py](PriceColumnGI.py) with `python -B PriceColumnGI.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGI0.xz](PriceColumnGI0.xz), [PriceColumnGI1.xz](PriceColumnGI1.xz) in the same folder. The checker uses only integers, including in its 871,585,575 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 444 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `81c913624aac8366bf37a1f292ccffe6e639e71c689133068abc8adedb25a0d8`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
