# Four-row choices with a fixed starter

For OpenGoat `00770acc5fef`, the exhaustive test yields an integer certificate for each of the **5,985** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Choose l = 1, set side constantly false and take k = 0 for each Boolean outcome. For both outcomes use a single p, f, g for this t and u = 1,000,000. The minimum weighted demand is greater than 10u while every allowed load is at most u.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Here s is fixed to {1,2,15,22} and t has four rows, omits row 1 and is disjoint from s. The verifier generates the four-element subsets directly and requires equality with the tested set. In particular it adds no closure, maximality or exact gain assumption on t.

For w the hypothesis requires a nonempty closed row set avoiding row 1 and gaining at most 48 cells of d. An empty set of common clear columns would force all rows into w by closure, contradicting the exclusion of row 1. Thus every such w occurs in the enumeration of nonempty maximal rectangles. The test on t never restricts w.

An independent count gives C(24,4) = 10,626 choices avoiding row 1. Of these, C(21,4) = 5,985 avoid s and 4,641 meet it. Every outside point is on six lines, at most four of which meet a given four-set. This proves closure directly. The [Lean lemmas](../Research/Price48KG.lean) check the exact incidence data, closure for sets of at most five points, both counts and the reduction to one price vector.

| Exhaustive count | Value |
|---|---:|
| Admissible s | 1 |
| Distinct t | 5,985 |
| Pairs | 5,985 |
| Eligible comparisons | 1,570,691,430 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,003,229 |

## Reproduce the check

Run `python -B Price48KH.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py) and [Price48KH0.xz](Price48KH0.xz), [Price48KH1.xz](Price48KH1.xz), [Price48KH2.xz](Price48KH2.xz), [Price48KH3.xz](Price48KH3.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 70,503. The verifier checks the lane bound independently. SHA-256 of decoded records is `2f941d75d21da2478cd2a8c0c8d7a3646658f818e04f8a8525ad10c3e2cd07b0`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
