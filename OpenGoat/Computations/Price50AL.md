# Gain 50 with row and column quotas

For OpenGoat `7baa622840a9`, the exhaustive test yields an integer certificate for each of the **3,413** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Set A constantly false, l = 12 and Z = 0 for each Boolean outcome. The same vector works for both. Conversely, when l > 11 the false outcome has 11 − l = 0, so its ordinary demand must already exceed ten times the cap. Dropping the nonnegative penalty from the load bound gives an ordinary certificate. The [Lean equivalence](../Research/Price50F.lean) treats the cut above eleven.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has at most two points. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 2. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

## Why no small set is lost

The statement does not assume closure of s. It does assume point 1 belongs to s, its cardinality is at most two and the other point, if present, is in {2,4,10,11,15,22,24}. Hence there are exactly eight candidates. The independent check at the top of [Price50AL.py](Price50AL.py) verifies the incidence parameters and compares these eight candidates directly with the output of the closed-set generator.

There is a general reason for the equality. Each point lies on six lines, and two distinct points share just one line. If i is outside any set of at most five points, at most five lines through i can hit that set. A remaining line through i is a common clear column of the selected points but is not clear at i. Thus i cannot enter the closure. The selected points themselves satisfy every common clear condition by definition. This argument works in any incidence system with k lines through a point, at most one line per pair, and fewer than k selected points. [Price50AL.lean](../Research/Price50AL.lean) proves both the counting lemma and the resulting equivalence for arbitrary such systems.

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 8 |
| Distinct t | 559 |
| Pairs | 3,413 |
| Eligible comparisons | 896,761,855 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,003,512 |

## Reproduce the check

Run `python -B Price50AL.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50AL0.xz](Price50AL0.xz), [Price50AL1.xz](Price50AL1.xz), [Price50AL2.xz](Price50AL2.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 52,543. The verifier checks the lane bound independently. SHA-256 of decoded records is `79508ca4cebf517449ce4b657e7b3b6a4cc48777cf633549e5bd9fca4fc5a1c0`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
