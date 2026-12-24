# Gain 48 with row and column quotas

For OpenGoat `eb0b34185c1f`, the exhaustive test yields an integer certificate for each of the **14,060** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has five points and omits point 2. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

The [Lean proof](../Research/Price48U.lean) reduces the domain of s to the fifteen choices of four points from {4,10,11,15,22,24} besides 1. It also checks directly that a single price vector with the stated strict demand and load limits provides both witnesses for the Boolean conclusion. The enumerator confirms all fifteen sets are closed.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 15 |
| Distinct t | 3,369 |
| Pairs | 14,060 |
| Eligible comparisons | 3,691,729,586 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,002,787 |

## Reproduce the check

Run `python -B Price48U.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48U0.xz](Price48U0.xz), [Price48U1.xz](Price48U1.xz), [Price48U2.xz](Price48U2.xz), [Price48U3.xz](Price48U3.xz), [Price48U4.xz](Price48U4.xz), [Price48U5.xz](Price48U5.xz), [Price48U6.xz](Price48U6.xz), [Price48U7.xz](Price48U7.xz), [Price48U8.xz](Price48U8.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 80,597. The verifier checks the lane bound independently. SHA-256 of decoded records is `1c444001e3a9701d3f34991c0c2148106c544d2ff15742dfff00661121145922`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
