# Gain 48 using cell prices alone

For OpenGoat `c91acc555b44`, the exhaustive test yields an integer certificate for each of the **17,959** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

The witness is simply p on the remaining cells. Its total exceeds ten times the cap of 1,000,000 on each permitted rectangle. No row or column quota is used.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has three points, its width is 14 or 15 and the block after deleting row 1 is contained in D. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which the height and width of t are (5,10), (6,8) or (6,9). The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

The block of s excludes its row 1, so it removes twice its width from the 501 cells of D. The remaining set e after the gain of 48 therefore has exactly 425 or 423 cells. Because row 1 is absent from t, its area is the product of its dimensions. Exactly 48 cells are in d, so subtracting 48 from that product gives the specified number of cells outside d. The shape and gain filters impose all of these conditions. The [Lean proof](../Research/Price48KE.lean) checks the count of candidate starters, the cardinality calculations and the implication from the verified inequalities to a missed cell in every list of ten permitted rectangles, allowing repetitions.

## Two consequences for the parent statements

For `6ae097aeddb9`, the starter is one of 21 triples. The [partition check](Price48KFUnion.py) first verifies the width, inclusion and residual counts for every such starter. Among the closed t avoiding row 1 and gaining 48 cells, height at most six and different from three is equivalent to membership in the following list.

| Height | Width | Pairs | Certificate |
|---:|---:|---:|---|
| 4 | 12 | 14,349 | [First child](Price48KE.md) |
| 5 | 10 | 6,293 | This file |
| 6 | 8 | 9,984 | This file |
| 6 | 9 | 1,682 | This file |

Run `python -B Price48KFUnion.py` alongside both child checkers. This proves coverage of all 32,308 pairs. For each pair, copy its cell prices to both Boolean outcomes, put f, g and Z equal to zero and take l = 1. Then each H exceeds ten million and each L is at most one million. The [one_vector lemma](../Research/Price48U.lean) proves both strict inequalities from these bounds.

For `681aa12cb774`, the four-element starter contains 1, 2 and 15 and excludes 4, 10 and 11. Its last point is 22 or 24. Split the four-element t avoiding row 1 according to whether it meets s. For point 22 use the [intersecting](Price48KG.md) and [disjoint](Price48KH.md) checks. For point 24 use the [intersecting](Price48KI.md) and [disjoint](Price48KJ.md) checks. These cover 2 × (4,641 + 5,985) = 21,252 pairs. Each check allows every w required by the parent. Copy the full p, f, g vector to both outcomes and use the same lemma with l = 1 and Z = 0. Both parent conclusions therefore follow computationally, with the finite tests outside Lean.

## Counts for this child only

| Exhaustive count | Value |
|---|---:|
| Admissible s | 21 |
| Distinct t | 2,007 |
| Pairs | 17,959 |
| Eligible comparisons | 4,709,202,799 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,004,595 |

## Reproduce the check

Run `python -B Price48KF.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48KF0.xz](Price48KF0.xz), [Price48KF1.xz](Price48KF1.xz), [Price48KF2.xz](Price48KF2.xz), [Price48KF3.xz](Price48KF3.xz), [Price48KF4.xz](Price48KF4.xz), [Price48KF5.xz](Price48KF5.xz), [Price48KF6.xz](Price48KF6.xz), [Price48KF7.xz](Price48KF7.xz), [Price48KF8.xz](Price48KF8.xz), [Price48KF9.xz](Price48KF9.xz), [Price48KF10.xz](Price48KF10.xz), [Price48KF11.xz](Price48KF11.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. The checker also verifies that all 55 row and column coordinates vanish. The largest stored coordinate is 75,698. The verifier checks the lane bound independently. SHA-256 of decoded records is `b455f907a51858ee5a978510d2c48d01aaf6df1501d25d5035bf83526e2dae20`.

The strict cell inequality holds simultaneously for all permitted w. Summing it rules out any ten-block cover of the residual. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
