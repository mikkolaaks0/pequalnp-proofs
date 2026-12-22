# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `f3019cd8e472`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,10,15,18}, taking all their common clear columns. Delete their cells and those of the maximal block on column 24. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The residual is exactly E(24) from the task. The hypothesis `covers 24 U` makes every product a clear rectangle and says that the eleven products cover this set. This already contradicts the certificate, independently of reduction, ordering, the number of large products or the charge test.

Each product in the cover is a compatible subset of a closed rectangle. Use [the extension lemma](../Research/PriceResidualEL.lean) and [the transfer and exclusion theorems](../Research/PriceColumnFC.lean) with the eleven indices of U. This includes empty products and does not assume distinct sets.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,545,584,911 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 958,689,537. There are exactly **2,402** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,003, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.545584911, 10.545585373]**. The first header vector has total value 10,545,584,911 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 434 rectangles with integer multiplicities summing to 10,545,585,373 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFD.py](PriceColumnFD.py) with `python -B PriceColumnFD.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFD0.xz](PriceColumnFD0.xz), [PriceColumnFD1.xz](PriceColumnFD1.xz) in the same folder. The checker uses only integers, including in its 866,893,810 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 434 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `08f0dd8251289062740433a36d2111d6e13eaa1db6809aaa4c4f7107ed24ee07`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
