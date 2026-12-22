# An unsplit certificate for OpenGoat 9aa35676e46b

For every admissible pair in this branch, one price vector suffices for both Boolean outcomes. Set `A(w) = false`, `l = 0`, `Z = 0`, and `M = 1,000,000`. The smallest certified demand is **10,000,001**. Every eligible block has load at most 1,000,000.

## Scope

Use the given 25 by 30 mask matrix, with point 1 removed from the products. The first two row sets are {0, 1, 5, 6, 13, 23} and {1, 3, 7}. Enumerate all closed sets s containing point 1 in {1, 2, 4, 10, 11, 15, 22, 24} such that point 22 belongs to s and neither point 2 nor point 4 belongs to s. For each, the second variable t ranges over all nonempty closed rectangles omitting row 1 and gaining exactly **49** cells of d. Each w subject to the load test is allowed to gain at most 49 cells of d.

| Quantity | Exact value |
|---|---:|
| Admissible s | 15 |
| Pairs (s,t) | 2,553 |
| Distinct t | 573 |
| Closed rectangles omitting point 1 | 262,930 |
| Eligible pair and block comparisons | 670,202,341 |
| Minimum demand | 10,000,001 |
| Maximum demand | 10,049,520 |

Together with [the complementary case](Price49A.md), these results cover all 4,310 admissible gain-49 pairs with point 22 present and point 2 absent. The two sets of pairs are disjoint because they impose opposite conditions on point 4.

The witness assigns nonnegative cell prices p, point prices f and line prices g. Cell prices vanish outside the residual e. The verifier computes row and column deficits by subtracting the number of occurrences among the four given rectangles from three, with a floor at zero. It checks the sum of residual prices plus the two deficit-weighted sums against ten times M. When summing charges on w, all point and line prices are counted once on their respective sets.

## Verification

Run `python -B Price49B.py` in this directory using Python 3.10+ with assertions enabled. Keep [RowEight.py](RowEight.py) and [Price49A.py](Price49A.py) alongside [Price49B0.xz](Price49B0.xz), [Price49B1.xz](Price49B1.xz). No numerical solver is required. The search used projections onto linear constraints, followed by rounding and an independent integer check.

Each record has 556 unsigned 32-bit entries in little-endian order. The first 501 are indexed by the cells of D in row-major order. Next come 25 point and 30 line prices. Records are ordered by increasing (s,t) bit masks and split into groups of up to 1,600. Each compressed part stores four byte planes, low byte first. SHA-256 of the concatenated decoded records is `65e598b8755d45a3b4becfd4aa86873718fa52c7d56cd15e0c2f061ebb5a9798`.

The verifier reconstructs every closed rectangle by intersecting clear-column sets and restoring the maximal row set. It enumerates the hypotheses anew. Each coordinate is packed across all records using 32-bit lanes. The largest coordinate is 84,218, so even 556 copies stay below 2³¹. Adding 2³¹ − 1 − M to each lane then flags loads exceeding M without a carry into the next lane. Every flagged pair is checked for ineligibility.

[Companion Lean proof](../Research/Price49A.lean) establishes the Boolean reduction and the obstruction to meeting the quotas with ten blocks, even allowing repeats. The enumeration and inequalities are verified by the Python program. A kernel proof of that finite computation remains open.
