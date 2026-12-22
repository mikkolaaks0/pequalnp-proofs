# The opening triple with third row set {2,5,16,24}

For OpenGoat `36e69d1aa966`, use A on {0,1,5,6,13,23} and B on {3,8,13,18}. In this case the row set of R(0) is {2,5,16,24}. Closure fixes its columns to {3,6,14,15,16,18,19,20,27}. No eleven nonempty clear blocks can complete the three to meet the clear cell coverage and the row and column quotas. Total area, marks and multiplicity restrictions are unnecessary.

[Extension to closed blocks](../Research/PriceTripleBY.lean) is valid for any two nonempty sides of a clear rectangle. Every clear block extends to a closed one by taking all common clear columns and then all compatible rows. Neither side shrinks, so supplies only increase. The [general pricing argument](../Research/PriceEleven.lean) is verified in Lean. The finite inequalities are certified by [integer verification](PriceTripleCC.py) and have yet to be formalized.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 477 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.649622138, 10.649622649]**. The first endpoint comes from nonnegative prices with total required value 10,649,622,138 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 467 distinct rectangles with sum 10,649,622,649. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 1,965 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,001. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleCC.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleCC0.xz](PriceTripleCC0.xz), [PriceTripleCC1.xz](PriceTripleCC1.xz) alongside the verifier. All 709,178,325 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 1,965 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 467 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `9ec1055a3405f46b74db1b4986d9e2df00440dd7acd2cf896218aef0b4fe363e`.
