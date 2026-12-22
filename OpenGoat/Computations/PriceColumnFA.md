# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `45f9b0309a7a`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,7,10,18}, taking all their common clear columns. Delete their cells and those of the maximal block on column 4. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

In the task the distinguished box t contains column 4 and has exactly one column. No cell of the residual can lie in t. The fixed second box is precisely the one on mask 263328. The list T of length eleven would have to cover the residual by itself. This contradiction already follows from the covering condition, without the assumptions on W, multiplicities or D2.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,564,737,632 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,430,693. There are exactly **2,307** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,002, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.564737632, 10.564738094]**. The first header vector has total value 10,564,737,632 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 436 rectangles with integer multiplicities summing to 10,564,738,094 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFA.py](PriceColumnFA.py) with `python -B PriceColumnFA.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFA0.xz](PriceColumnFA0.xz), [PriceColumnFA1.xz](PriceColumnFA1.xz) in the same folder. The checker uses only integers, including in its 832,607,835 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 436 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `da1131271bfb49112e81e317b2164ae22fba666dc4699ae3de10cff466ab17cd`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
