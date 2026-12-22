# Gain 50 with row and column quotas

For OpenGoat `b5a01cc96090`, the exhaustive test yields an integer certificate for each of the **769** admissible pairs. The smallest demand is 10,000,003, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Set A constantly false, l = 12 and Z = 0 for each Boolean outcome. The same vector works for both. Conversely, when l > 11 the false outcome has 11 − l = 0, so its ordinary demand must already exceed ten times the cap. Dropping the nonnegative penalty from the load bound gives an ordinary certificate. The [Lean equivalence](../Research/Price50F.lean) treats the cut above eleven.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size five and omits point 2. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits points 10, 2 and 9. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

## Completion of the four cases of 09897997e8ca

At gain 50, suppose s contains five points and omits point 2. Split on point 10 in t, then point 2 and finally point 9. This gives four disjoint, exhaustive cases. The t masks from different cases are disjoint as families, so their counts also add.

| Restrictions on t | Pairs | Distinct t | Smallest demand |
|---|---:|---:|---:|
| [10 present](Price50D.md) | 516 | 177 | 10000011 |
| [10 absent, 2 present](Price50G.md) | 729 | 149 | 10000002 |
| [10 and 2 absent, 9 present](Price50F.md) | 792 | 149 | 10000006 |
| 10, 2 and 9 absent | 769 | 211 | 10000003 |
| All four | **2806** | **686** | **10000002** |

Across the four families there are 737,578,970 eligible comparisons. The same choice of the cut value and zero penalty works for all 2,806 pairs. Each pair can have its own prices.

## Current branch

| Exhaustive count | Value |
|---|---:|
| Admissible s | 15 |
| Distinct t | 211 |
| Pairs | 769 |
| Eligible comparisons | 202,138,165 |
| Smallest demand | 10,000,003 |
| Largest demand | 10,002,534 |

## Reproduce the check

Run `python -B Price50E.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50E0.xz](Price50E0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 70,604. The verifier checks the lane bound independently. SHA-256 of decoded records is `2ec43b58bf36918fcab1578873c9da2a7242ff906fb8b68d2b9261e95ed0174c`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
