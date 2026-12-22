# Gain 49 with row and column quotas

For OpenGoat `47743512b5e0`, the exhaustive test yields an integer certificate for each of the **1,751** admissible pairs. The smallest demand is 10,000,020, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use A constantly false, l = 1 and Z = 0 for each Boolean outcome. A common vector for the two outcomes gives the strict demand inequality and the required load bounds.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has exactly two points and omits points 2 and 22. Among the nonempty closed rectangles omitting point 1 that gain exactly 49 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 49. No additional restrictions on t are applied to w.

The hypothesis on t does not explicitly require closure. [The large-gain reduction](Price49Q.md#why-the-t-enumeration-is-exhaustive-here) shows that a gain above 45 forces t to equal its row closure and omit point 1. This uses the same masks and the same product with row 1 erased. The proof in [Price49Q.lean](../Research/Price49Q.lean) and the separate finite census in [Price49Q.py](Price49Q.py) apply here as well.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 5 |
| Distinct t | 614 |
| Pairs | 1,751 |
| Eligible comparisons | 459,154,776 |
| Smallest demand | 10,000,020 |
| Largest demand | 10,002,959 |

## Reproduce the check

Run `python -B Price49AD.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price49AD0.xz](Price49AD0.xz), [Price49AD1.xz](Price49AD1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 54,307. The verifier checks the lane bound independently. SHA-256 of decoded records is `2eb676ac0c55c56b7ff214bf2e43bf856a1c7fbca4ee9d8bd25b76aedc34dbb9`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
