# Gain 48 with row and column quotas

For OpenGoat `866de78bfcb5`, the exhaustive test yields an integer certificate for each of the **2,042** admissible pairs. The smallest demand is 10,000,001, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has four points including 2 and 15 and excluding 11. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has four points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## A smaller census for four rows

The four selected rows correspond to four points. In the 25 by 30 table each point hits six lines and each pair of distinct points hits one common line. The four points therefore hit at least 6 + 5 + 4 + 3 = 18 lines. They leave at most twelve common clear columns. The product of four rows and these columns can gain 48 cells **if and only if** the column count is twelve and the entire product lies in d. These two steps are proved in [Price48AR.lean](../Research/Price48AR.lean).

A geometric description gives the same test. The four points leave exactly twelve columns precisely when no three are collinear. Each pair then accounts for a separate repeated line. If three share a line, place them first in the count above. The third adds at least five lines, so the four points hit at least nineteen in total.

There is also no missing closure condition at equality. A point outside the four lies on six lines, at most four of which can meet the chosen points. At least two of the common clear columns therefore distinguish the outside point from all four rows. This proves closure for any set of four points in this plane.

The following independent count uses only the 10,626 four-subsets of the 24 allowed rows. Exactly 5,460 have twelve clear columns. Filtering their products by containment gives 533, 504, 496 and 509 pairs for the openings {1,2,4,15}, {1,2,10,15}, {1,2,15,22} and {1,2,15,24}. These agree with the counts from closed rectangle enumeration. This shortcut applies only to t. The load test still uses all eligible rectangles.

```python
from RowEight import M, clear, close
from Price49A import area, D, starters
from itertools import combinations
assert len(M) == 25 and all(u.bit_count() == 6 for u in M)
assert all((u & v).bit_count() == 1 for u,v in combinations(M,2))
four = []
for r in combinations([i for i in range(25) if i != 1], 4):
    t = sum(1 << i for i in r)
    c = clear(t)
    assert c.bit_count() <= 12
    if c.bit_count() == 12:
        assert close(c) == t
        four.append(area(t,c))
print(len(four))
for s in sorted(starters()):
    if s.bit_count()==4 and s & (1<<2) and s & (1<<15) and not s & (1<<11):
        d = D & ~area(s,clear(s))
        print(s, sum(b & d == b for b in four))
```

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 4 |
| Distinct t | 686 |
| Pairs | 2,042 |
| Eligible comparisons | 535,847,042 |
| Smallest demand | 10,000,001 |
| Largest demand | 10,002,556 |

## Reproduce the check

Run `python -B Price48AR.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48AR0.xz](Price48AR0.xz), [Price48AR1.xz](Price48AR1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 62,069. The verifier checks the lane bound independently. SHA-256 of decoded records is `fadd1257cf30f665650a0e5d5c863624c1e67f0fca15cbf9802b47c10df8f363`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
