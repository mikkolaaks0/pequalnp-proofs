# The opening triple with third row set {2,13,16,24}

For OpenGoat `36e69d1aa966`, use A on {0,1,5,6,13,23} and B on {3,8,13,18}. In this case the row set of R(0) is {2,13,16,24}. Closure fixes its columns to {0,9,13,15,16,18,19,21,26}. No eleven nonempty clear blocks can complete the three to meet the clear cell coverage and the row and column quotas. Total area, marks and multiplicity restrictions are unnecessary.

[Extension to closed blocks](../Research/PriceTripleBY.lean) is valid for any two nonempty sides of a clear rectangle. Every clear block extends to a closed one by taking all common clear columns and then all compatible rows. Neither side shrinks, so supplies only increase. The [general pricing argument](../Research/PriceEleven.lean) is verified in Lean. The finite inequalities are certified by [integer verification](PriceTripleCG.py) and have yet to be formalized.

## All cases of this task

| Rows of R(0) | Cells left | Quota units left | Conditional prices | Least demand | Certificate |
|:---|---:|---:|---:|---:|:---|
| 2, 5, 16, 24 | 477 | 124 | 1,965 | 10,000,001 | [CC](PriceTripleCC.md) |
| 2, 13, 16, 24 | 480 | 124 | 2,554 | 10,000,010 | Here |

In total these calculations check 4,519 conditional vectors and 1,630,929,695 rectangle inequalities. Each uses a bound of 1,000,000 per rectangle. The smallest demand is 10,000,001.

## Why exactly nine choices are possible at this size

The [Lean proof](../Research/PriceTripleCE.lean) classifies all closed four-by-nine blocks through (2,18) and checks their column sets using the actual incidence masks. This classification also covers row sets outside this task.

Let n(j) be the number of the four points incident with line j. Every point lies on six lines, and every pair lies on exactly one line. Consequently the sum of the n(j) is 24 and their sum of squares is 36. If no line contained the four points, each occupied line would satisfy n(j)² + 3 ≤ 4n(j). Exactly 21 lines are occupied because the other nine form the closed column set. Summing would give 36 + 63 ≤ 96, a contradiction. So the four points are obtained by deleting one point from a line through point 2. They must all avoid line 18. Five of the six lines through point 2 meet line 18 and force a unique deletion. The other line allows four deletions.

The classification and the column lists are proved in Lean. The price inequalities for the cases in the table are checked by the corresponding Python programs.

## The whole four-by-nine family

Combining this case with the previously checked cases excludes **all nine** closed choices for R(0) of this size through the designated cell. This uses only the opening pair, the first mark and the coverage and coordinate quotas. In particular it applies for every value of W and D. The two opposite multiplicity branches `aabc5ec749fb` and `e3c32b8ba223` are covered by BX and BY respectively.

| Rows of R(0) | Cells left | Quota units left | Conditional prices | Least demand | Certificate |
|:---|---:|---:|---:|---:|:---|
| 0, 1, 2, 4 | 482 | 124 | 1,962 | 10,000,003 | [CA](PriceTripleCA.md) |
| 2, 5, 13, 16 | 484 | 124 | 2,227 | 10,000,008 | [BX](PriceTripleBX.md) |
| 2, 5, 13, 24 | 487 | 124 | 1,940 | 10,000,016 | [CB](PriceTripleCB.md) |
| 2, 5, 16, 24 | 477 | 124 | 1,965 | 10,000,001 | [CC](PriceTripleCC.md) |
| 2, 7, 12, 22 | 476 | 124 | 2,144 | 10,000,048 | [CD](PriceTripleCD.md) |
| 2, 8, 15, 21 | 479 | 124 | 2,227 | 10,000,006 | [CE](PriceTripleCE.md) |
| 2, 9, 11, 18 | 479 | 124 | 1,875 | 10,000,005 | [BY](PriceTripleBY.md) |
| 2, 10, 19, 23 | 478 | 124 | 2,064 | 10,000,093 | [CF](PriceTripleCF.md) |
| 2, 13, 16, 24 | 480 | 124 | 2,554 | 10,000,010 | Here |

In total these calculations check 18,958 conditional vectors and 6,842,036,990 rectangle inequalities. Each uses a bound of 1,000,000 per rectangle. The smallest demand is 10,000,001.

## Affine images of the nine certificates

The [reflection and quota transport lemma](../Research/PriceTripleCF.lean) preserves the two openings and takes the marked cell (2,18) to (4,13). The nine cases and their images overlap only in the first case, giving 17 exclusions for the original opening pair. In particular either of those two marks can be used.

More generally, any invertible affine map of the 25 points permutes the 30 lines and preserves all clear entries. A cover of its image would pull back to a cover meeting the same demands, since each coordinate map is a permutation. There are 6,000 distinct ordered opening pairs in the orbit, each with 17 distinct excluded third blocks, hence 102,000 ordered triples. This counts geometric images of the nine exclusions. It involves no additional price searches.

After the nine scripts in the table, run `python -B PriceTripleCGOrbits.py` in the same folder. The [orbit check](PriceTripleCGOrbits.py) imports the coordinate generator from [PriceColumnFEOrbits.py](PriceColumnFEOrbits.py). It independently recomputes all nine truncated demand vectors, verifies the exact case list through the two marks, and deduplicates all images.

## Demands and supplies

Use all 600 clear cells in row-major order, then 25 points and 30 columns. Their original demands are one copy per cell, three per point and three per column. A rectangle contributes its incidence vector on these 655 coordinates. Subtract the three fixed vectors, truncating each difference at zero. This leaves 480 cells and a total of 124 units of row and column deficits.

The checker builds the 360,905 nonempty closed rectangles by all possible intersections of clear-column masks, completing each intersection to its set of compatible points. Any maximal rectangle is recovered because the common clear columns of its own points give one of these intersections. The two empty-side extremes cannot occur in the task.

## The gap between fractional and integral covers

The smallest cost of a fractional cover of the residual demands lies in **[10.606792474, 10.606792949]**. The first endpoint comes from nonnegative prices with total required value 10,606,792,474 and with each legal rectangle carrying at most a billion. In the other direction, the file supplies multiplicities in billionths on 451 distinct rectangles with sum 10,606,792,949. Each of the 655 demands is met. A single price vector therefore cannot exclude eleven positions.

Use the same price vector for the first stage of a conditional proof. In a hypothetical cover at least one of the eleven positions has load at least one eleventh of the required value. Only 2,554 rectangles meet that threshold. For **each** of them subtract the corresponding supply, again truncating at zero. The provided second-stage prices have required value at least 10,000,010. Each of the 360,905 rectangles has load at most 1,000,000. Ten remaining positions cannot attain the required value. This includes repetitions, since the averaging argument removes an indexed occurrence.

## Verification

Run `python -B PriceTripleCG.py` with assertions enabled in this directory using Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceTripleCG0.xz](PriceTripleCG0.xz), [PriceTripleCG1.xz](PriceTripleCG1.xz) alongside the verifier. All 921,751,370 second-stage comparisons are verified using nonnegative integer sums. The bound on the largest price guarantees independent 32-bit lanes with no carry between cases.

The decoded data have four header rows of 655 little-endian unsigned words followed by the 2,554 price vectors, in order of increasing exceptional row mask. The first two header rows are the lower-bound and selection prices, identical here. The next two contain 451 pairs of row masks and scaled multiplicities followed by zero padding. Each compressed part stores four byte planes, least significant first. SHA-256 of all decoded records is `38b723a8f4b60443c5b615f1472376d821733b3079e365492525c469a5155570`.
