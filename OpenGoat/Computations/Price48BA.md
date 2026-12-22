# Gain 48 with row and column quotas

For OpenGoat `8882a32cb51d`, the exhaustive test yields an integer certificate for each of the **829** admissible pairs. The smallest demand is 10,000,014, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size three, contains point 4, omits point 2 and differs from both {1,4,10} and {1,4,11}. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has seven points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## Why exactly one cell is lost

The masks give six parallel classes of five lines. Each point lies on one line per class and each pair of distinct points shares exactly one line. The verifier checks these facts on the 25 masks.

In one class, let r be the number of the seven selected points on a given line. Then

    3r + 4 [r = 0] ≤ 2 binom(r,2) + 4.

For r positive the gap is (r − 2)². Summing over five lines in the class shows that if h lines are empty, there are at least 2h + 1 pairs on lines of that class. Summing over all six classes counts the 21 pairs exactly once. The total number of empty lines is at most seven. Therefore a block gaining 48 cells from seven rows has exactly seven columns, with a single cell already removed.

The [Lean argument](../Research/Price48BA.lean) handles the inequality, the two counts and the residual overlap. The three possible s are {1,4,15}, {1,4,22} and {1,4,24}. Positive gain also gives d ≠ e automatically.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 3 |
| Distinct t | 436 |
| Pairs | 829 |
| Eligible comparisons | 217,384,663 |
| Smallest demand | 10,000,014 |
| Largest demand | 10,002,712 |

## Reproduce the check

Run `python -B Price48BA.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48BA0.xz](Price48BA0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 55,863. The verifier checks the lane bound independently. SHA-256 of decoded records is `949184f9d8b36c30a7da6b31efb0e985e376b3eb931c8ed6df3da748dd907cd8`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
