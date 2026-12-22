# The third block cannot occur in any of the twelve positions

For OpenGoat `52d7d831450b`, take the common clear columns for the row sets {0,1,5,6,13,23}, {3,5,10,19} and {5,9,15,16,21}. No eleven nonempty clear rectangles can meet all remaining demands. This rules out the third block at every position k of R, for any values of the heights in the first few positions. In particular it excludes the three branches `52d7d831450b`, `fa4e456ac78a` and `132211a84645`. It also allows further occurrences of row 5 and disregards the symmetry and mark hypotheses.

[Lean verifies the column sets and subtraction of any specified position](../Research/PriceTripleFN.lean). The [two-stage argument](../Research/PriceEleven.lean) and [extension to closed products](../Research/PriceTripleBY.lean) are also checked in Lean. The finite inequalities are certified by [integer verification](PriceTripleFN.py) and have yet to be formalized.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 458 cells and a total of 120 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.390133273, 10.390133718]**. The first endpoint comes from nonnegative prices with total required value 10,390,133,273 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 420 distinct rectangles with sum 10,390,133,718. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 4,966 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,001. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleFN.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleFN0.xz](PriceTripleFN0.xz), [PriceTripleFN1.xz](PriceTripleFN1.xz), [PriceTripleFN2.xz](PriceTripleFN2.xz), [PriceTripleFN3.xz](PriceTripleFN3.xz) alongside the verifier. All 1,792,254,230 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 4,966 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 420 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `42a0cfcbd5cf0cdcb5e36db5b1feb4efa0a3721c34347a03a964c5658e58e357`.
