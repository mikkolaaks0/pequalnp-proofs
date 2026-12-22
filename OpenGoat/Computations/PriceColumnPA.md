# An eleven-rectangle exclusion for the 466-cell residual

For OpenGoat `02e27107d83e`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {2,7,22}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,1,3,4,6,8,10,14,15,19,21,23,26,29}. The 466 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The third block has exactly the rows {2,12,17}. Thus the three openings are the two fixed triples through point 2 and the six-point opening. For `02e27107d83e`, `5456e2d76ec6`, `b9520e1a63d0`, `eadd45985eda`, `b9e811f5b3b2`, `4c470347d922`, `cb86679f82c7`, `871096e614cf`, `9984ba734217`, `a64fda19c0ca`, `b70792f55f31`, the seven named row sets and at most four further entries would give an eleven-rectangle cover, padding if needed. No pinning, exclusion, symmetry, or height restrictions on the additional blocks are required.

For `63a80ed56261`, suppose ten more row sets left no incompatible pair of cells. Collect the rows of the uncovered cells in a set. Every column of an uncovered cell is clear on this entire set, by failure of incompatibility. Those rows and their common clear columns give one more rectangle covering all the remaining cells. This contradicts the same bound. The [Lean proof](../Research/PriceColumnPA.lean) checks the three column sides, the inverse closure of the third block, the count for the seven named sets and the reduction to an incompatible pair. Only one finding is submitted for these applications.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,369,324,430 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 942,665,857. There are exactly **4,448** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,003, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.369324430, 10.369324873]**. The first header vector has total value 10,369,324,430 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 420 rectangles with integer multiplicities summing to 10,369,324,873 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnPA.py](PriceColumnPA.py) with `python -B PriceColumnPA.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnPA0.xz](PriceColumnPA0.xz), [PriceColumnPA1.xz](PriceColumnPA1.xz), [PriceColumnPA2.xz](PriceColumnPA2.xz), [PriceColumnPA3.xz](PriceColumnPA3.xz) in the same folder. The checker uses only integers, including in its 1,605,305,440 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 420 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `9d96ac4715ff8d1719eababb4b6c2f14c728772d97cc3c3c11b109935a76858a`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
