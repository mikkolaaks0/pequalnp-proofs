# Eleven further rectangles cannot suffice

OpenGoat `4170450186b9` fixes A with rows {0,1,5,6,13,23}, B with rows {1,5,10,19}, and the singleton-row block {11} in position 1. In each case take all common clear columns. The following computation excludes a completion by **any eleven** maximal nonempty rectangles. It needs no marked positions for the remaining rectangles, no limits on their areas, no injectivity and no forbidden lists. The coverage and row and column quotas suffice.

This is a computer-assisted result. The [Lean proof](../Research/PriceEleven.lean) covers the general two-stage argument. The concrete hypotheses are verified by the [integer checker](PriceEleven.py) and have yet to be formalized in Lean.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 484 cells and a total of 109 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.539798460, 10.539798943]**. The first endpoint comes from nonnegative prices with total required value 10,539,798,460 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 447 distinct rectangles with sum 10,539,798,943. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 2,811 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,005. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceEleven.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceEleven0.xz](PriceEleven0.xz), [PriceEleven1.xz](PriceEleven1.xz), [PriceEleven2.xz](PriceEleven2.xz) alongside the verifier. All 1,014,503,955 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 2,811 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 447 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `d2e5d6cfd2be23552da4a55ef94dab855054c6196c3e66984c83fbe484f3ab5f`.
