# The opening triple with third row set {2,10,19,23}

For OpenGoat `9ed7e1ecf2f1`, use A on {0,1,5,6,13,23} and B on {3,8,13,18}. In this case the row set of R(0) is {2,10,19,23}. Closure fixes its columns to {1,5,14,18,20,21,23,24,26}. No eleven nonempty clear blocks can complete the three to meet the clear cell coverage and the row and column quotas. Total area, marks and multiplicity restrictions are unnecessary.

[Extension to closed blocks](../Research/PriceTripleBY.lean) is valid for any two nonempty sides of a clear rectangle. Every clear block extends to a closed one by taking all common clear columns and then all compatible rows. Neither side shrinks, so supplies only increase. The [general pricing argument](../Research/PriceEleven.lean) is verified in Lean. The finite inequalities are certified by [integer verification](PriceTripleCF.py) and have yet to be formalized.

## All cases of this task

| Rows of R(0) | Cells left | Quota units left | Conditional prices | Least demand | Certificate |
|:---|---:|---:|---:|---:|:---|
| 2, 5, 13, 24 | 487 | 124 | 1,940 | 10,000,016 | [CB](PriceTripleCB.md) |
| 2, 10, 19, 23 | 478 | 124 | 2,064 | 10,000,093 | Here |

In total these calculations check 4,004 conditional vectors and 1,445,063,620 rectangle inequalities. Each uses a bound of 1,000,000 per rectangle. The smallest demand is 10,000,016.

## Why exactly nine choices are possible at this size

The [Lean proof](../Research/PriceTripleCE.lean) classifies all closed four-by-nine blocks through (2,18) and checks their column sets using the actual incidence masks. This classification also covers row sets outside this task.

Let n(j) be the number of the four points incident with line j. Every point lies on six lines, and every pair lies on exactly one line. Consequently the sum of the n(j) is 24 and their sum of squares is 36. If no line contained the four points, each occupied line would satisfy n(j)² + 3 ≤ 4n(j). Exactly 21 lines are occupied because the other nine form the closed column set. Summing would give 36 + 63 ≤ 96, a contradiction. So the four points are obtained by deleting one point from a line through point 2. They must all avoid line 18. Five of the six lines through point 2 meet line 18 and force a unique deletion. The other line allows four deletions.

The classification and the column lists are proved in Lean. The price inequalities for the cases in the table are checked by the corresponding Python programs.

## Reflection in the fixed opening

The [transport proof](../Research/PriceTripleCF.lean) checks that the involution sending the second base-five coordinate y to 1 minus y modulo five preserves the incidence table and fixes the two opening blocks. It takes (2,18) to (4,13). The same proof checks that pulling back a cover preserves cell coverage and the threefold quotas. Since the coordinate maps are permutations, the inverse images of nonempty clear blocks are again nonempty clear blocks. The two results therefore hold also for third rows {4,6,13,22} and {4,11,17,23} with their common clear columns.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 478 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.656037160, 10.656037668]**. The first endpoint comes from nonnegative prices with total required value 10,656,037,160 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 464 distinct rectangles with sum 10,656,037,668. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 2,064 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,093. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleCF.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleCF0.xz](PriceTripleCF0.xz), [PriceTripleCF1.xz](PriceTripleCF1.xz) alongside the verifier. All 744,907,920 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 2,064 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 464 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `33ee6d3440ccc04e530d66c89cb0d89af717fd63b656701f42faf8eca155e8a1`.
