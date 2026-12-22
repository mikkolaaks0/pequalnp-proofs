# Gain 47 with row and column quotas

For OpenGoat `add0fc9a6747`, the exhaustive test yields an integer certificate for each of the **8,145** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1 and the same vector on both sides. For every eligible w, choose the false outcome. Its coefficient is 11 − 1 = 10, so the supremum term vanishes. The strict comparison is exactly 10 times the individual load being less than the demand. The [Lean reduction](../Research/Price47K.lean) handles the supremum term.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size at most two or at least six. Among the nonempty closed rectangles omitting point 1 that gain exactly 47 cells of d, select those for which t contains point 24. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 47. No additional restrictions on t are applied to w.

## Closing all five gain-47 cases

Taken together with [I](Price47I.md), [AG](Price47AG.md), [K](Price47K.md) and [AU](Price47AU.md), this covers **every possible t** of gain 47 for the 27 starters of size at most two or at least six. There are 4,482 distinct choices of t, giving 33,214 pairs. The five partitions assign every pair to exactly one certificate.

| Condition on t, in order | Certificate | Pairs |
|---|---|---:|
| Contains 24 | J | 8,145 |
| Omits 24, contains 20 | AG | 8,451 |
| Omits 24, 20 and 9 | I | 8,478 |
| Omits 24 and 20, contains 9, size of s at least six | K | 4,466 |
| Omits 24 and 20, contains 9, size of s at most two | AU | 3,674 |

Every one of 8,642,075,536 eligible load comparisons passed the integer checks across these files. The smallest demand was 10,000,001. After running all five individual checks, run `python -B Price47JPartition.py` for the [independent partition and count check](Price47JPartition.py).

**Consequence.** In an eleven-position continuation satisfying all remaining demands for such a starter, the maximum gain on d cannot be 47. Choose a position attaining that maximum and call its block t. The other ten positions all have gain at most 47. The prices associated with (s,t) bound their combined contribution by 10,000,000 while the demand after t is strictly larger. Counting positions permits ties and repeated blocks. For the cell coordinates take the initial demands on d, for row and column coordinates the deficits after a,b,s. Truncated subtraction of the contribution of t gives precisely the remaining demands used in the checker. The [Lean reduction](../Research/Price47J.lean) proves both the case assembly and the peak-gain contradiction conditional on the numerical inequalities. It leaves peaks other than 47 and starters of sizes three through five undecided.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 27 |
| Distinct t | 1,395 |
| Pairs | 8,145 |
| Eligible comparisons | 2,116,192,307 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,023,084 |

## Reproduce the check

Run `python -B Price47J.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price47J0.xz](Price47J0.xz), [Price47J1.xz](Price47J1.xz), [Price47J2.xz](Price47J2.xz), [Price47J3.xz](Price47J3.xz), [Price47J4.xz](Price47J4.xz), [Price47J5.xz](Price47J5.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 67,883. The verifier checks the lane bound independently. SHA-256 of decoded records is `3e10fa1b609d6aedfaff728c29c5a9a395caba82157666a36b3d0544996927f9`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
