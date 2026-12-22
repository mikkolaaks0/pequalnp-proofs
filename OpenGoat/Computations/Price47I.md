# Gain 47 with row and column quotas

For OpenGoat `94c136a1aea0`, the exhaustive test yields an integer certificate for each of the **8,478** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1 and the same vector on both sides. For every eligible w, choose the false outcome. Its coefficient is 11 − 1 = 10, so the supremum term vanishes. The strict comparison is exactly 10 times the individual load being less than the demand. The [Lean reduction](../Research/Price47K.lean) handles the supremum term.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size at most two or at least six. Among the nonempty closed rectangles omitting point 1 that gain exactly 47 cells of d, select those for which t omits points 24, 20 and 9. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 47. No additional restrictions on t are applied to w.

## A more general two-price argument

For this instance the same prices work for both outcomes. The [Lean proof](../Research/Price47I.lean) also proves soundness for two unrelated price vectors. Give each of the ten positions an outcome that witnesses its strict inequality. Either at least l positions qualify for true, or at least 11 − l qualify for false. On the side meeting its quota, bound the selected positions by their largest load and the rest by the uniform cap. The sum falls strictly below the required demand for that outcome. Counts are by position even for a repeated block. The lemma works for any positive number of positions and the two corresponding complementary thresholds.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 27 |
| Distinct t | 1,161 |
| Pairs | 8,478 |
| Eligible comparisons | 2,204,061,144 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,004,632 |

## Reproduce the check

Run `python -B Price47I.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price47I0.xz](Price47I0.xz), [Price47I1.xz](Price47I1.xz), [Price47I2.xz](Price47I2.xz), [Price47I3.xz](Price47I3.xz), [Price47I4.xz](Price47I4.xz), [Price47I5.xz](Price47I5.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 69,596. The verifier checks the lane bound independently. SHA-256 of decoded records is `7a94d84be2d7a0d48150823ba3e22c592df327e439201621454f58a383299252`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
