# The three prescribed blocks already rule out completion

For OpenGoat `2793a4e1bb52` take the two openings A on {0,1,5,6,13,23} and B on {3,8,13,18}. The row set of R(0) is {2,5,13,16}. By closure its columns are exactly {4,5,11,15,16,18,19,23,29}. These three blocks cannot be completed by eleven closed nonempty blocks satisfying the coverage and row and column quotas. No marked cells, total area bounds, multiplicity bounds or moment estimates are required.

[Lean verifies the three column sets and the residual reduction](../Research/PriceTripleBX.lean). The [two-stage argument](../Research/PriceEleven.lean) is also checked in Lean. The finite inequalities are certified by [integer verification](PriceTripleBX.py) and have yet to be formalized.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 484 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.627076071, 10.627076558]**. The first endpoint comes from nonnegative prices with total required value 10,627,076,071 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 454 distinct rectangles with sum 10,627,076,558. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 2,227 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,008. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleBX.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleBX0.xz](PriceTripleBX0.xz), [PriceTripleBX1.xz](PriceTripleBX1.xz) alongside the verifier. All 803,735,435 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 2,227 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 454 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `b25fadbefe1331043c500268bf29e3d818d655638cd793c95396cc7e1e02e653`.
