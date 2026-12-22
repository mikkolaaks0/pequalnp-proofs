# An eleven-rectangle exclusion for the 479-cell residual

For OpenGoat `fa89db92b528`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,10,19}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {12,22}. The 479 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The condition that 15 is absent from B forces B = {3,5,10,19} and j = 12. The points clear on 12 outside the two fixed row sets are {4,7,8,12,14,15,16,17,21,22,24}. Their common clear columns are exactly W = {12,22}, as checked in [Lean](../Research/PriceColumnFJ.lean). The set D is what remains after additionally deleting the nine rectangles from T. Each color on D fits into the product of its row and column projections, since the enlarged row projection still has every cross entry clear. Hence those two products together with the nine members of T would cover the residual, contradicting the certificate. No area or ordering condition is needed. In particular the two branches `fa89db92b528` and `cd13ffcdc825` impose opposite bounds on m. The same calculation covers both.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,509,193,007 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 955,381,182. There are exactly **2,861** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,006, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.509193007, 10.509193450]**. The first header vector has total value 10,509,193,007 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 414 rectangles with integer multiplicities summing to 10,509,193,450 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFJ.py](PriceColumnFJ.py) with `python -B PriceColumnFJ.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFJ0.xz](PriceColumnFJ0.xz), [PriceColumnFJ1.xz](PriceColumnFJ1.xz), [PriceColumnFJ2.xz](PriceColumnFJ2.xz) in the same folder. The checker uses only integers, including in its 1,032,549,205 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 414 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `bc1e4f8bd4824e76a8d8bbe09f75d8d81254e4fd04fd763228d6a4690b735939`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
