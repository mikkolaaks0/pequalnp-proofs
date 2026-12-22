# Gain 49 with row and column quotas

For OpenGoat `623df2361de3`, the exhaustive test yields an integer certificate for each of the **2,147** admissible pairs. The smallest demand is 10,000,003, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use A constantly false, l = 1 and Z = 0 for each Boolean outcome. A common vector for the two outcomes gives the strict demand inequality and the required load bounds.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has three points and omits points 2 and 22. Among the nonempty closed rectangles omitting point 1 that gain exactly 49 cells of d, select those for which t has at least five points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 49. No additional restrictions on t are applied to w.

## Why the t enumeration is exhaustive here

This task omits the closedness and point-1 exclusion hypotheses on t. They follow from the gain. For any t of positive gain let C be its common clear columns and let R be the set of all points clear on C. Then t is contained in R, and the common clear columns of R are exactly C. The rectangle (R,C) is therefore one of the enumerated closed rectangles.

Write x for the size of R and c for the size of C. If t omits any member of R, or if t contains point 1, then removing point 1 from t leaves at most x − 1 points. The resulting product has at most (x − 1)c cells. This bound is at most 45. Indeed [the projective estimate](../Research/ProjectiveBound.md) gives x(c+1) ≤ 60. If (x−1)c ≥ 46 then x−1+c ≥ 14 by the arithmetic-geometric mean inequality. This implies x(c+1) = (x−1)c + x + c ≥ 61, a contradiction.

Thus every t of gain at least 46 already equals R and omits point 1. This covers the required gain 49. The [Lean reduction](../Research/Price49Q.lean) checks the scalar argument and the finite set implication. The independent integer verifier also checks the maximum after removing one row across all 360,905 closed nonempty rectangles.

The same enumeration verifies that closed rectangles with at most four rows have area at most 48. Hence the lower bound of five on the size of t follows automatically as well. This covers all 2,147 admissible pairs with s of size three and points 2 and 22 outside s.

## Current branch

| Exhaustive count | Value |
|---|---:|
| Admissible s | 10 |
| Distinct t | 633 |
| Pairs | 2,147 |
| Eligible comparisons | 563,468,331 |
| Smallest demand | 10,000,003 |
| Largest demand | 10,002,965 |

## Reproduce the check

Run `python -B Price49Q.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price49Q0.xz](Price49Q0.xz), [Price49Q1.xz](Price49Q1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 61,049. The verifier checks the lane bound independently. SHA-256 of decoded records is `5c68403ed6c53b9b909c9f387140b0a665ad28a1908b96f80ada86adde16a3ae`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
