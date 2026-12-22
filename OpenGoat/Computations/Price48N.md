# Gain 48 with row and column quotas

For OpenGoat `62354552057e`, the exhaustive test yields an integer certificate for each of the **1,448** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has three points, contains point 2 and omits points 4 and 10. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has more than six points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

The sets s are {1, 2, i} for i in {11, 15, 22, 24}. In order of increasing mask they allow 376, 307, 380 and 385 choices of t. Every residual e has 423 cells. Among the 1,448 pairs there are 1,041 with seven points in t, 323 with eight and 84 with ten. Removing 48 cells also implies d differs from e.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 4 |
| Distinct t | 672 |
| Pairs | 1,448 |
| Eligible comparisons | 379,688,912 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,002,682 |

## Reproduce the check

Run `python -B Price48N.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48N0.xz](Price48N0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 63,026. The verifier checks the lane bound independently. SHA-256 of decoded records is `54d60d05bc2032e9fc19bcd0053bbfcc18c89ec67d354e2a24f094d1fb581972`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
