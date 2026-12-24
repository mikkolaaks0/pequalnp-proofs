# An eleven-rectangle exclusion for the 480-cell residual

For OpenGoat `dfbc099a8d9b`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,20}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,4,6,7,10,12,15,16,17,19,21,24,27,29}. The 480 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In this branch the twelve-entry list R contains the block with row set {3,6,17}. The listed columns are precisely its common clear columns. Delete one occurrence from R. Any clear cell outside the two initial blocks and this one would still have to be covered by the eleven remaining entries. Repetitions are harmless. This argument uses neither the row-20 repair set nor the restrictions on row and column multiplicities. The [Lean reduction](../Research/PriceColumnHG.lean) checks the computed column sets and the erasure of a single occurrence.

Together with [the other open branch](PriceColumnHG.md), this handles the two remaining three-row choices shown in the task tree of `8c05af7a15e1` at the time of this computation. In fact, a three-element subset of {3,6,14,17} containing 3 has only the alternatives {3,6,14}, {3,6,17} and {3,14,17}. The task tree already reported one settled branch. This calculation makes no independent claim about that branch.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,402,134,039 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 945,648,548. There are exactly **4,242** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,002, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.402134039, 10.402134507]**. The first header vector has total value 10,402,134,039 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 441 rectangles with integer multiplicities summing to 10,402,134,507 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnHH.py](PriceColumnHH.py) with `python -B PriceColumnHH.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnHH0.xz](PriceColumnHH0.xz), [PriceColumnHH1.xz](PriceColumnHH1.xz), [PriceColumnHH2.xz](PriceColumnHH2.xz), [PriceColumnHH3.xz](PriceColumnHH3.xz) in the same folder. The checker uses only integers, including in its 1,530,959,010 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 441 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `0551fc06e40ec9b55699f39ef5538cc0cc12f805976e954a96715bcf8b35dc46`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
