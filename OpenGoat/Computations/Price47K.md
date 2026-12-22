# Gain 47 with row and column quotas

For OpenGoat `df5723ac79a2`, the exhaustive test yields an integer certificate for each of the **4,466** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1 and the same vector on both sides. For every eligible w, choose the false outcome. Its coefficient is 11 − 1 = 10, so the supremum term vanishes. The strict comparison is exactly 10 times the individual load being less than the demand. The [Lean reduction](../Research/Price47K.lean) handles the supremum term.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size at least six. Among the nonempty closed rectangles omitting point 1 that gain exactly 47 cells of d, select those for which t omits points 24 and 20 and contains point 9. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 47. No additional restrictions on t are applied to w.

## Residual sizes

An earlier sample suggested that the residual had at most 414 cells. The complete distribution is as follows.

| Cells remaining | Pairs |
|---:|---:|
| 409 | 185 |
| 412 | 794 |
| 414 | 1,873 |
| 419 | 1,614 |

For example, take s = {1, 2, 4, 10, 15, 24} and t = {0, 8, 9, 10, 12}. Both row sets are closed. The clear columns of s are {3, 10, 13, 15, 18, 20, 26}. All 35 cells of its row-1-erased product are in D, leaving 466 of the 501 cells. The second choice gains 47 cells, leaving 419. The verifier checks the distribution directly from the masks.

## Price inequalities

| Exhaustive count | Value |
|---|---:|
| Admissible s | 19 |
| Distinct t | 757 |
| Pairs | 4,466 |
| Eligible comparisons | 1,169,918,529 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,003,253 |

## Reproduce the check

Run `python -B Price47K.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price47K0.xz](Price47K0.xz), [Price47K1.xz](Price47K1.xz), [Price47K2.xz](Price47K2.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 70,217. The verifier checks the lane bound independently. SHA-256 of decoded records is `d8df2d98b8717e93b95864f25bad081306563c74ae15cef31c0f5a1cdf6f7313`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
