# Gain 48 with row and column quotas

For OpenGoat `39056ee35592`, the exhaustive test yields an integer certificate for each of the **448** admissible pairs. The smallest demand is 10,000,022, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s contains all eight points. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## The seven possible dimensions at gain at least 47

Write x for the number of rows and c for the number of common clear columns. In a closed rectangle the points avoid the selected lines. Three independent bounds apply.

1. The x points hit at least 6x − x(x−1)/2 lines, so c ≤ 30 − 6x + x(x−1)/2. Equivalently, 13x + 2c ≤ 60 + x².
2. Dually, c lines hit at least 5c − c(c−1)/2 points. Parallel pairs only improve the bound. Therefore 11c + 2x ≤ 50 + c². This inequality excludes the tempting 12 by 4 case. Four lines hit at least fourteen points, leaving at most eleven.
3. [Projective completion](../Research/ProjectiveBound.md) gives x(c+1) ≤ 60.

Both incidence estimates use the [same union bound](../Research/Price50AK.lean) with degrees six and five. The gain cannot exceed xc. For xc ≥ 47 the projective bound gives x ≤ 13, and the three inequalities leave exactly seven candidates. [The Lean calculation](../Research/Price48Z.lean) proves this implication. A separate integer enumeration in [the verifier](Price48Z.py) checks the three numerical premises on all 360,905 closed rectangles, and confirms that every candidate occurs.

| Rows | Columns | Area | Number before excluding point 1 |
|---:|---:|---:|---:|
| 4 | 12 | 48 | 6,500 |
| 5 | 10 | 50 | 6,600 |
| 6 | 8 | 48 | 18,000 |
| 6 | 9 | 54 | 1,000 |
| 7 | 7 | 49 | 12,000 |
| 8 | 6 | 48 | 10,500 |
| 10 | 5 | 50 | 600 |

This reduces the list of possible high-gain products to **55,200** before any branch-specific restrictions. A gain above fifty forces a six by nine product. This reduction is only for high-gain products. The price verifier still considers every eligible w, including the small products.

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 1 |
| Distinct t | 448 |
| Pairs | 448 |
| Eligible comparisons | 117,694,976 |
| Smallest demand | 10,000,022 |
| Largest demand | 10,002,538 |

## Reproduce the check

Run `python -B Price48Z.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48Z0.xz](Price48Z0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 61,474. The verifier checks the lane bound independently. SHA-256 of decoded records is `aa40b774027c3393faf878b443a3f6ef518faa59496ac67c48aa3102a019a82f`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
