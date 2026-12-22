# Gain 50 with row and column quotas

For OpenGoat `f76debebc9ab`, the exhaustive test yields an integer certificate for each of the **729** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Set A constantly false, l = 12 and Z = 0 for each Boolean outcome. The same vector works for both. Conversely, when l > 11 the false outcome has 11 − l = 0, so its ordinary demand must already exceed ten times the cap. Dropping the nonnegative penalty from the load bound gives an ordinary certificate. The [Lean equivalence](../Research/Price50F.lean) treats the cut above eleven.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size five and omits point 2. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 10 and contains point 2. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 15 |
| Distinct t | 149 |
| Pairs | 729 |
| Eligible comparisons | 191,623,697 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,002,536 |

## Reproduce the check

Run `python -B Price50G.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50G0.xz](Price50G0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 67,979. The verifier checks the lane bound independently. SHA-256 of decoded records is `1a5fd6c8acd242fc61eceab71592d0734ce42f3d86ac8db5032cd22e8884073a`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
