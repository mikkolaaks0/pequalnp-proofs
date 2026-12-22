# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `d6b4e250fbdd`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,7,10,18}, taking all their common clear columns. Delete their cells and those of the maximal block on column 24. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The sum of distinct powers of two encoding b uniquely forces the row set {5,7,10,18} because its value is 263328. The hypothesis `fit` requires all common clear columns and no other columns. The singleton column of t must be j. Thus after deleting j and the openings, T has to cover the displayed residual with eleven clear rectangles. Here j = 24. The certificate rules out this case without restrictions on ordering, quotas or multiplicities.

## All cases of the task

The only common columns of the two openings are {4, 7, 24}. Each is excluded below, since the third rectangle occupies only the shared column j. The stated contradiction therefore holds without the additional arithmetic filters. In particular, both branches d6b4e250fbdd and e7b8be2d7e90 follow regardless of H.

| Row mask | Deleted columns | Residual size | Root threshold d | Conditional vectors | Minimum demand | Proof |
|---:|:---|---:|---:|---:|---:|:---|
| 263328 | 4 | 494 | 960430693 | 2307 | 10000002 | [FA](PriceColumnFA.md) |
| 263328 | 7 | 494 | 959437128 | 2524 | 10000004 | [GA](PriceColumnGA.md) |
| 263328 | 24 | 494 | 959265613 | 2457 | 10000039 | Here |

The listed checks cover 7,288 conditional vectors and 2,630,275,640 exact comparisons. None of the conditional demands is less than 10,000,002.

[Lean verification](../Research/PriceColumnGB.lean) checks the finite geometric reduction described here. The listed integer arrays are verified separately in Python.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,551,921,753 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 959,265,613. There are exactly **2,457** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,039, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.551921753, 10.551922208]**. The first header vector has total value 10,551,921,753 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 430 rectangles with integer multiplicities summing to 10,551,922,208 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGB.py](PriceColumnGB.py) with `python -B PriceColumnGB.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGB0.xz](PriceColumnGB0.xz), [PriceColumnGB1.xz](PriceColumnGB1.xz) in the same folder. The checker uses only integers, including in its 886,743,585 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 430 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `4fc68e80a408485b9846c627e684f87374b295cc2cabd6e5e97e4b28b8dc513d`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
