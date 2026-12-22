# An eleven-rectangle exclusion for the 494-cell residual

For OpenGoat `85831b4f7c08`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {4,5,7,10}, taking all their common clear columns. Delete their cells and those of the maximal block on column 7. The 494 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

For `85831b4f7c08` all eleven members of T are clear rectangles. After deleting the two specified blocks and every clear cell of column 7 the coverage condition gives exactly the excluded cover. Quotas, the prohibition of column 7 and the seven-row hypothesis play no role.

## Every shared column occurs at least four times

The intersection of the opening column sets is {7, 12, 28}. The earlier certificates at [12](PriceColumnFH.md) and [28](PriceColumnFC.md), together with this one at 7, exclude an eleven-rectangle cover after removing any one of these columns. In particular this rules out the simultaneous clearance and coverage hypotheses in `90d3b71b3760`, without any other constraints on T.

More generally, suppose a fourteen-position cover has the two fixed openings. For each shared column j there must be a third position r covering a point of j outside both opening row sets. If no fourth position meets j, then r covers all such points. For every other column k, one of these points is not clear on k. Hence r uses only j. The other eleven positions would have to cover the residual outside j, a contradiction. This argument allows repeats and does not assume closure of the fourteen rectangles. The [Lean proof](../Research/PriceColumnFH.lean) checks the finite list of separating points and derives the two extra occurrences from the corresponding residual exclusion.

The three data sets cover 7,604 conditional price vectors and 2,744,321,620 exact conditional comparisons in total.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,559,700,196 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 959,972,745. There are exactly **2,347** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,014, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.559700196, 10.559700631]**. The first header vector has total value 10,559,700,196 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 427 rectangles with integer multiplicities summing to 10,559,700,631 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFK.py](PriceColumnFK.py) with `python -B PriceColumnFK.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFK0.xz](PriceColumnFK0.xz), [PriceColumnFK1.xz](PriceColumnFK1.xz) in the same folder. The checker uses only integers, including in its 847,044,035 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 427 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `00af5360e80cb49caef365f72b696c3a85fc8cceef535de64a93449d57eddc7a`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
