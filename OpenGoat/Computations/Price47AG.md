# Gain 47 with row and column quotas

For OpenGoat `a5b028ab3080`, the exhaustive test yields an integer certificate for each of the **8,451** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1 and the same vector on both sides. For every eligible w, choose the false outcome. Its coefficient is 11 − 1 = 10, so the supremum term vanishes. The strict comparison is exactly 10 times the individual load being less than the demand. The [Lean reduction](../Research/Price47K.lean) handles the supremum term.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size at most two or at least six. Among the nonempty closed rectangles omitting point 1 that gain exactly 47 cells of d, select those for which t omits point 24 and contains point 20. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 47. No additional restrictions on t are applied to w.

## A fractional cover and an integral obstruction

Set s = {1}. Require one of the eleven new blocks to have gain 47, contain point 20 and omit point 24. Allow every block of gain at most 47 in the other ten positions. All new blocks omit point 1.

The verifier gives a **fractional cover of cost 10.9520012** on 454 distinct blocks. Of its mass, 1.0804743 qualifies for the first position. Assign exactly one unit of this to the first position and the remaining 9.9520012 units to the other positions, including any surplus qualifying mass. Every residual cell has coverage at least one, and the total multiplicity at each row and column, including the three fixed rectangles, is at least three. All comparisons use integers with common denominator 10,000,000.

Thus no single vector of nonnegative prices on the original residual requirements can yield a strict bound above A + 10B, even when marked and later blocks have separate price caps A and B. In contrast, the exhaustive conditional prices below exclude **every integral choice** of the marked block followed by ten eligible blocks. The difference is that the prices may depend on the selected first block. The fractional test is only for this marked subproblem. It makes no claim that the fractional weights form an integral cover.

[The Lean lemmas](../Research/Price47AG.lean) prove the two implications from the numerical premises. Use the disjoint union of residual cells, rows and columns as the index set, with needs 1 for cells and truncated deficits for row and column quotas. A block supplies its indicator on each index. Subtracting the marked block gives exactly the new needs after t. Cell prices vanish outside e.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 27 |
| Distinct t | 926 |
| Pairs | 8,451 |
| Eligible comparisons | 2,201,433,640 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,019,474 |

## Reproduce the check

Run `python -B Price47AG.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price47AG0.xz](Price47AG0.xz), [Price47AG1.xz](Price47AG1.xz), [Price47AG2.xz](Price47AG2.xz), [Price47AG3.xz](Price47AG3.xz), [Price47AG4.xz](Price47AG4.xz), [Price47AG5.xz](Price47AG5.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 83,694. The verifier checks the lane bound independently. SHA-256 of decoded records is `7d711f8eee92bc5ea86d12c68db8fd38513caea9ea22348e33321b5c92daeb69`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
