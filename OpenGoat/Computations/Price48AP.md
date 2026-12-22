# Gain 48 with row and column quotas

For OpenGoat `b24fe5e7a9dd`, the exhaustive test yields an integer certificate for each of the **987** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has four points including 2 and 11 and excluding 4, 10, 15. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has four points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## A direct count for the two openings

The size and membership conditions leave exactly two openings, {1,2,11,22} and {1,2,11,24}. Each is closed by the [small-set separation argument](../Research/Price50AL.lean). Earlier work on the task thread identified the two openings and gave sample prices. The certificates here cover **every** admissible pair.

By [the four-point bound](Price48AR.md), a t of height four can reach gain 48 precisely when it has twelve common clear columns and the full four by twelve product is contained in d. Counting only the 5,460 four-point sets with twelve clear columns outside point 1 leaves **483** choices for the first opening and **504** for the second. These counts match the exhaustive enumeration of closed rectangles used for verification.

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
    if s.bit_count()==4 and s & (1<<2) and s & (1<<11) and not s & (1<<4) and not s & (1<<10) and not s & (1<<15):
        d = D & ~area(s,clear(s))
        print(s, sum(b & d == b for b in four))
```

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 2 |
| Distinct t | 643 |
| Pairs | 987 |
| Eligible comparisons | 259,032,732 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,002,539 |

## Reproduce the check

Run `python -B Price48AP.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48AP0.xz](Price48AP0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 66,392. The verifier checks the lane bound independently. SHA-256 of decoded records is `97288369f42ef3d97cfed6c2cb82a53b43522ac1c0d8cb29053fdc271a6c4545`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
