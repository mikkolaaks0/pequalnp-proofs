# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `d79ef10fc1fe`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {4,5,7,10}, taking all their common clear columns. Delete their cells and those of the maximal block on column 28. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In OpenGoat `d79ef10fc1fe` the third block is the full clear part of column 28. The hypothesis on T covers every remaining clear cell outside the first two blocks and column 28. The certificate rules this out even if some blocks in T use column 28. Neither the minimum row count for a large block nor the row and column quotas are needed.

[ConditionalCaps](../Research/PriceColumnFC.lean) proves that a two-stage certificate transfers to any larger residual and any family of subsets of the checked blocks. It also proves the eleven-entry list contradiction directly from the two-stage inequalities with no assumption that the entries are distinct. Here each entry is itself closed and nonempty. Use its product for `f` and take `legal` to mean a nonempty closed rectangle.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,567,402,985 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,672,998. There are exactly **2,597** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,010, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.567402985, 10.567403468]**. The first header vector has total value 10,567,402,985 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 448 rectangles with integer multiplicities summing to 10,567,403,468 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFC.py](PriceColumnFC.py) with `python -B PriceColumnFC.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFC0.xz](PriceColumnFC0.xz), [PriceColumnFC1.xz](PriceColumnFC1.xz) in the same folder. The checker uses only integers, including in its 937,270,285 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 448 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `09fbffd434e25cd053a1a8fa7a9164f0de67ec8150073782a545798842ebe7b1`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
