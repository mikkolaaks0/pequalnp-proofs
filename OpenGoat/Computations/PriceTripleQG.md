# The opening triple rules out an eleven-block completion

In OpenGoat `a33a76b1e6ea`, A, B and C have row sets {0,1,5,6,13,23}, {3,8,13,18} and {2,5,13,16,24} respectively, with all common clear columns. These three blocks cannot be completed by eleven closed nonempty blocks. No condition on the height of any of the eleven blocks or on covering a designated cell at a particular position is needed.

This separate result uses a [general two-stage argument proved in Lean](../Research/PriceEleven.lean) and [concrete inequalities verified in Python](PriceTripleQG.py). The finite checks have yet to be formalized. This argument alone gives no direct price for an arbitrary specified fourth block.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 495 cells and a total of 128 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.718167550, 10.718168056]**. The first endpoint comes from nonnegative prices with total required value 10,718,167,550 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 468 distinct rectangles with sum 10,718,168,056. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 1,583 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,101. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleQG.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleQG0.xz](PriceTripleQG0.xz), [PriceTripleQG1.xz](PriceTripleQG1.xz) alongside the verifier. All 571,312,615 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 1,583 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 468 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `e8709714e477af26e0862b6784ae8fdb9c088a7f78762273e1db3b3653d40fb3`.
