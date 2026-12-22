# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `6281089c2bda`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {4,5,7,10}, taking all their common clear columns. Delete their cells and those of the maximal block on column 12. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In `6281089c2bda`, remove the two openings and all clear cells of column 12. The covering hypothesis supplies an eleven-rectangle cover of precisely the remaining set, which is impossible by this certificate. The row and column quotas and the ban on using column 12 are unnecessary.

## Why column 12 must occur at least four times

The following stronger consequence does not assume closure of the proposed fourteen blocks. Suppose two are the prescribed openings A and B. Among the remaining twelve positions, some position r must cover a cell of column 12 outside the openings. If only r does, all required cells on 12 belong to r. For each k different from 12, the [Lean proof](../Research/PriceColumnFH.lean) checks a point clear on 12 and outside both opening row sets that is not clear on k. Therefore r cannot contain k. Removing r would leave the other eleven positions covering every required cell outside 12. This is precisely the cover excluded here. At least two of the twelve positions must meet column 12, giving at least four occurrences when A and B are included.

The same Lean reduction covers all three shared columns, 7, 12 and 28, conditional on the corresponding eleven-block exclusions. The exclusion at [28](PriceColumnFC.md) was already checked.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,561,554,186 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,141,289. There are exactly **2,660** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,008, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.561554186, 10.561554677]**. The first header vector has total value 10,561,554,186 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 452 rectangles with integer multiplicities summing to 10,561,554,677 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFH.py](PriceColumnFH.py) with `python -B PriceColumnFH.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFH0.xz](PriceColumnFH0.xz), [PriceColumnFH1.xz](PriceColumnFH1.xz) in the same folder. The checker uses only integers, including in its 960,007,300 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 452 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `3dbd7ba03894016bb2fe0a65d603085f0adc2674db34337ec7022abb2ca9607e`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
