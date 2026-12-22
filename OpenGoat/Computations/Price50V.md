# Gain 50 with row and column quotas

For OpenGoat `13a65586d233`, the exhaustive test yields an integer certificate for each of the **52** admissible pairs. The smallest demand is 10,000,032, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Each pair admits one price vector with cap M = 1,000,000.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s is exactly {1, 2, 4, 10, 11, 22, 24}. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 2 and has at most five points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

Here s is fixed. Each admissible t leaves exactly 409 cells. Of the 262,930 closed rectangles omitting point 1, exactly 49 exceed the permitted gain and 262,881 must be tested per case.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 1 |
| Distinct t | 52 |
| Pairs | 52 |
| Eligible comparisons | 13,669,812 |
| Smallest demand | 10,000,032 |
| Largest demand | 10,002,533 |

## Reproduce the check

Run `python -B Price50V.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50V0.xz](Price50V0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 79,106. The verifier checks the lane bound independently. SHA-256 of decoded records is `619643d825fbe3aea05abca38e72c471448c61a88fb727d1133f0f0435ab61c4`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
