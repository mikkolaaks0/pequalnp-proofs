# Gain 48 with row and column quotas

For OpenGoat `6ca3acd28f62`, the exhaustive test yields an integer certificate for each of the **5,744** admissible pairs. The smallest demand is 10,000,014, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s is either {1, 10} or {1, 11}. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 2 |
| Distinct t | 3,839 |
| Pairs | 5,744 |
| Eligible comparisons | 1,504,203,864 |
| Smallest demand | 10,000,014 |
| Largest demand | 10,003,297 |

## Reproduce the check

Run `python -B Price48X.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48X0.xz](Price48X0.xz), [Price48X1.xz](Price48X1.xz), [Price48X2.xz](Price48X2.xz), [Price48X3.xz](Price48X3.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 59,771. The verifier checks the lane bound independently. SHA-256 of decoded records is `614d2441def12cd6c11dc0034bc59cdae1d310b18296f1db4c954b40deaa647c`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
