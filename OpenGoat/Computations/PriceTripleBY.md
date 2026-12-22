# The opening triple with third row set {2,9,11,18}

For OpenGoat `8aa291d3893e`, use A on {0,1,5,6,13,23} and B on {3,8,13,18}. In this case the row set of R(0) is {2,9,11,18}. Closure fixes its columns to {0,6,10,11,13,14,18,24,29}. No eleven nonempty clear blocks can complete the three to meet the clear cell coverage and the row and column quotas. Total area, marks and multiplicity restrictions are unnecessary.

[Lean verifies the three column sets, subtraction and closure extension](../Research/PriceTripleBY.lean). Every clear block extends to a closed one by taking all common clear columns and then all compatible rows. Neither side shrinks, so supplies only increase. The [general pricing argument](../Research/PriceEleven.lean) is verified in Lean. The finite inequalities are certified by [integer verification](PriceTripleBY.py) and have yet to be formalized.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 479 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.671088657, 10.671089147]**. The first endpoint comes from nonnegative prices with total required value 10,671,088,657 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 458 distinct rectangles with sum 10,671,089,147. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 1,875 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,005. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleBY.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleBY0.xz](PriceTripleBY0.xz), [PriceTripleBY1.xz](PriceTripleBY1.xz) alongside the verifier. All 676,696,875 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 1,875 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 458 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `1116a6902bbd35d8d1dc96ab5facd9fc8acc6d6ec87ea74bae01b85ae438d631`.
