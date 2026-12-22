# The opening triple with third row set {2,8,15,21}

For OpenGoat `ac0074454016`, use A on {0,1,5,6,13,23} and B on {3,8,13,18}. In this case the row set of R(0) is {2,8,15,21}. Closure fixes its columns to {4,5,6,8,9,10,18,21,27}. No eleven nonempty clear blocks can complete the three to meet the clear cell coverage and the row and column quotas. Total area, marks and multiplicity restrictions are unnecessary.

[Extension to closed blocks](../Research/PriceTripleBY.lean) is valid for any two nonempty sides of a clear rectangle. Every clear block extends to a closed one by taking all common clear columns and then all compatible rows. Neither side shrinks, so supplies only increase. The [general pricing argument](../Research/PriceEleven.lean) is verified in Lean. The finite inequalities are certified by [integer verification](PriceTripleCE.py) and have yet to be formalized.

## All cases of this task

| Rows of R(0) | Cells left | Quota units left | Conditional prices | Least demand | Certificate |
|:---|---:|---:|---:|---:|:---|
| 0, 1, 2, 4 | 482 | 124 | 1,962 | 10,000,003 | [CA](PriceTripleCA.md) |
| 2, 7, 12, 22 | 476 | 124 | 2,144 | 10,000,048 | [CD](PriceTripleCD.md) |
| 2, 8, 15, 21 | 479 | 124 | 2,227 | 10,000,006 | Here |

In total these calculations check 6,333 conditional vectors and 2,285,611,365 rectangle inequalities. Each uses a bound of 1,000,000 per rectangle. The smallest demand is 10,000,003.

## Why exactly nine choices are possible at this size

The [Lean proof](../Research/PriceTripleCE.lean) classifies all closed four-by-nine blocks through (2,18) and checks their column sets using the actual incidence masks. This classification also covers row sets outside this task.

Let n(j) be the number of the four points incident with line j. Every point lies on six lines, and every pair lies on exactly one line. Consequently the sum of the n(j) is 24 and their sum of squares is 36. If no line contained the four points, each occupied line would satisfy n(j)² + 3 ≤ 4n(j). Exactly 21 lines are occupied because the other nine form the closed column set. Summing would give 36 + 63 ≤ 96, a contradiction. So the four points are obtained by deleting one point from a line through point 2. They must all avoid line 18. Five of the six lines through point 2 meet line 18 and force a unique deletion. The other line allows four deletions.

The classification and the column lists are proved in Lean. The price inequalities for the cases in the table are checked by the corresponding Python programs.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 479 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.640409726, 10.640410216]**. The first endpoint comes from nonnegative prices with total required value 10,640,409,726 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 455 distinct rectangles with sum 10,640,410,216. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 2,227 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,006. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleCE.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleCE0.xz](PriceTripleCE0.xz), [PriceTripleCE1.xz](PriceTripleCE1.xz) alongside the verifier. All 803,735,435 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 2,227 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 455 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `2ec6d5f0e1c8418ac8cdc254bd8d04c4e89fe12e879827ab9a0e5bf890ebaf84`.
