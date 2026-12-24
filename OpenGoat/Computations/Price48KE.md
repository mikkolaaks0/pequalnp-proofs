# Gain 48 using cell prices alone

For OpenGoat `79f2c203d596`, the exhaustive test yields an integer certificate for each of the **14,349** admissible pairs. The smallest demand is 10,000,004, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

The witness is simply p on the remaining cells. Its total exceeds ten times the cap of 1,000,000 on each permitted rectangle. No row or column quota is used.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has three points, its width is 14 or 15 and the block after deleting row 1 is contained in D. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has four rows and twelve common clear columns. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

The block of s excludes its row 1, so it removes twice its width from the 501 cells of D. The remaining set e after the gain of 48 therefore has exactly 425 or 423 cells. Because row 1 is absent from t, its area is the product of its dimensions. Exactly 48 cells are in d, so subtracting 48 from that product gives the specified number of cells outside d. The shape and gain filters impose all of these conditions. The [Lean proof](../Research/Price48KE.lean) checks the count of candidate starters, the cardinality calculations and the implication from the verified inequalities to a missed cell in every list of ten permitted rectangles, allowing repetitions.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 21 |
| Distinct t | 1,202 |
| Pairs | 14,349 |
| Eligible comparisons | 3,762,593,568 |
| Smallest demand | 10,000,004 |
| Largest demand | 10,003,577 |

## Reproduce the check

Run `python -B Price48KE.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48KE0.xz](Price48KE0.xz), [Price48KE1.xz](Price48KE1.xz), [Price48KE2.xz](Price48KE2.xz), [Price48KE3.xz](Price48KE3.xz), [Price48KE4.xz](Price48KE4.xz), [Price48KE5.xz](Price48KE5.xz), [Price48KE6.xz](Price48KE6.xz), [Price48KE7.xz](Price48KE7.xz), [Price48KE8.xz](Price48KE8.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. The checker also verifies that all 55 row and column coordinates vanish. The largest stored coordinate is 63,041. The verifier checks the lane bound independently. SHA-256 of decoded records is `0ae0558a1e9e10f49136762b861f7fcc842fef0f03e6c169a208e08df5e8e2f5`.

The strict cell inequality holds simultaneously for all permitted w. Summing it rules out any ten-block cover of the residual. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
