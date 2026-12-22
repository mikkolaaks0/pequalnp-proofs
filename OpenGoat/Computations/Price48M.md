# Gain 48 with row and column quotas

For OpenGoat `d1eb37acdc48`, the exhaustive test yields an integer certificate for each of the **2,195** admissible pairs. The smallest demand is 10,000,018, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s is exactly {1, 24}. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has at most six points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

For this fixed s the residual has 434 cells in each case. The 2,195 possible t consist of 910 four-point sets, 418 five-point sets and 867 six-point sets. There are 261,863 permitted w for each t.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 1 |
| Distinct t | 2,195 |
| Pairs | 2,195 |
| Eligible comparisons | 574,789,285 |
| Smallest demand | 10,000,018 |
| Largest demand | 10,003,192 |

## Reproduce the check

Run `python -B Price48M.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48M0.xz](Price48M0.xz), [Price48M1.xz](Price48M1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 52,057. The verifier checks the lane bound independently. SHA-256 of decoded records is `c27974386f885f3e0368163ea89917b2d001ed3a90588a2231a2409284432606`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
