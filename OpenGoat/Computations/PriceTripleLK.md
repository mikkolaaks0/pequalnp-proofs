# The 476 remaining cells need more than eleven clear rectangles

For OpenGoat `30099356baa3`, take the common clear columns for the row sets {0,1,5,6,13,23}, {3,10}, {9,10,16,22}. The resulting 476-cell residual is exactly H, since the last two blocks already cover every clear entry of row 10. Eleven rectangles cannot cover H, even allowing repeats and all clear rectangles. In particular no restriction on the presence of row 10, the leading member u, or total area is needed. The same calculation covers all three branches `30099356baa3`, `59d929d0a484` and `1e7da019e774`.

[Lean verifies the column sets, removal of row 10 and reduction to full products](../Research/PriceTripleLK.lean). The [two-stage argument](../Research/PriceEleven.lean) and [extension to closed products](../Research/PriceTripleBY.lean) are also checked in Lean. The finite inequalities are certified by [integer verification](PriceTripleLK.py) and have yet to be formalized.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, zero per point and zero per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 476 cells with no additional quotas.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.406965278, 10.406965731]**. The first endpoint comes from nonnegative prices with total required value 10,406,965,278 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 436 distinct rectangles with sum 10,406,965,731. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 4,221 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,008. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleLK.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleLK0.xz](PriceTripleLK0.xz), [PriceTripleLK1.xz](PriceTripleLK1.xz), [PriceTripleLK2.xz](PriceTripleLK2.xz), [PriceTripleLK3.xz](PriceTripleLK3.xz) alongside the verifier. All 1,523,380,005 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 4,221 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 436 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `84aea66fb3762a4dd258c6133055c9b4917b742e604decbacb382cdb08d19ab9`.
