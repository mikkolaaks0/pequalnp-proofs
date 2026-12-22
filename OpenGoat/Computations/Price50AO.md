# Gain 50 with row and column quotas

For OpenGoat `bc9e8f1cbb31`, the exhaustive test yields an integer certificate for each of the **1,486** admissible pairs. The smallest demand is 10,000,012, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Each pair admits one price vector with cap M = 1,000,000.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size four and contains points 2 and 4. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 2. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

The size bounds on s force exactly four points. Every such subset is closed by [the small-set lemma](../Research/Price50AL.lean). Point 1 is mandatory. After fixing membership of 2 and 4, the remaining one point is chosen from {10,11,15,22,24}, giving 5 openings. The rectangle t has gain fifty. By [the dimension bounds](Price48Z.md), its shape is five by ten, ten by five or six by nine. The first two shapes fit entirely in d. In the last shape exactly four cells are outside d.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 5 |
| Distinct t | 463 |
| Pairs | 1,486 |
| Eligible comparisons | 390,571,641 |
| Smallest demand | 10,000,012 |
| Largest demand | 10,002,553 |

## Reproduce the check

Run `python -B Price50AO.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50AO0.xz](Price50AO0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 64,647. The verifier checks the lane bound independently. SHA-256 of decoded records is `1c2a71d4a1aef46116d0fe678bdd51efaa5dcba02ade01e7a5d4a0055e441829`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
