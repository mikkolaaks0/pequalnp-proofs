# An eleven-rectangle exclusion for the 483-cell residual

For OpenGoat `ea0fb426252f`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,13,17,19}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {1,3,4,5,6,8,10,11,14,15,16,18,19,20,23,24,27,28,29}. The 483 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The row sets of the first two blocks are specified in the problem. The third block is R(0), whose row set is {2,5}. Its common clear columns are the nineteen columns listed above. Restrict the given cover to cells outside these three blocks. Only indices 1 through 11 remain, independently of any pins or degree constraints on those entries. Thus the exclusion applies even after dropping the extra conditions on R(1). The [Lean proof](../Research/PriceColumnHI.lean) checks both displayed column sets and proves that restricting the cover to the last eleven indices suffices. The [packed arithmetic lemma](../Research/PriceColumnLanes.lean) verifies the high-bit test used to compare integer loads.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,457,473,548 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 950,679,413. There are exactly **3,286** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,004, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.457473548, 10.457473987]**. The first header vector has total value 10,457,473,548 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 437 rectangles with integer multiplicities summing to 10,457,473,987 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnHI.py](PriceColumnHI.py) with `python -B PriceColumnHI.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnHI0.xz](PriceColumnHI0.xz), [PriceColumnHI1.xz](PriceColumnHI1.xz), [PriceColumnHI2.xz](PriceColumnHI2.xz) in the same folder. The checker uses only integers, including in its 1,185,933,830 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 437 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `2341ee824cc6c68280fedca4abaa7eb495bc934922f6fe5398f7105c94ce67eb`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
