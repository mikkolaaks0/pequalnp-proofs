# An eleven-rectangle exclusion for the 495-cell residual

For OpenGoat `0103e553267a`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,15,19}, taking all their common clear columns. Delete their cells and those of the maximal block on column 2. The 495 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The sum of distinct powers of two encoding b uniquely forces the row set {3,5,15,19} because its value is 557096. The hypothesis `fit` requires all common clear columns and no other columns. The singleton column of t must be j. Thus after deleting j and the openings, T has to cover the displayed residual with eleven clear rectangles. Here j = 2. The certificate rules out this case without restrictions on ordering, quotas or multiplicities.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,558,590,319 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 959,871,847. There are exactly **2,303** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,028, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.558590319, 10.558590762]**. The first header vector has total value 10,558,590,319 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 431 rectangles with integer multiplicities summing to 10,558,590,762 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGC.py](PriceColumnGC.py) with `python -B PriceColumnGC.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGC0.xz](PriceColumnGC0.xz), [PriceColumnGC1.xz](PriceColumnGC1.xz) in the same folder. The checker uses only integers, including in its 831,164,215 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 431 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `84d72f5afbcf218ac5c14636c1bde6cfe0b6930f159d5e234f4e86a36aaaee8b`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
