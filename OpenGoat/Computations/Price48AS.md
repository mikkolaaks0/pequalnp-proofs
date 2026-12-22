# Gain 48 with row and column quotas

For OpenGoat `49ffe0323d5a`, the exhaustive test yields an integer certificate for each of the **486** admissible pairs. The smallest demand is 10,000,003, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size three, contains point 4 and omits point 2. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which t has between eight and twelve points inclusive. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## Only two heights survive

The condition d ≠ e is automatic. A gain of 48 removes exactly 48 cells from d. By [the seven dimensions](Price48Z.md), a rectangle of height at least eight and gain 48 has dimensions eight by six or ten by five. The upper bound on the height is therefore redundant. In the first shape every cell must still be in d. In the second, exactly two of the fifty cells have already been removed.

The five possible s are {1,4,i} with i in {10,11,15,22,24}. Each is closed by [the small-set lemma](../Research/Price50AL.lean). A second count without the upper bound on the height finds 386 pairs in the eight by six case and 100 in the ten by five case. This gives the same total as the full price verification.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
from collections import Counter
ss = sorted(s for s in starters() if s.bit_count()==3 and s & (1<<4) and not s & (1<<2))
ds = [D & ~area(s, clear(s)) for s in ss]
counts = Counter()
for t,c in rectangles():
    if t & ROW or t.bit_count() < 8:
        continue
    bt = area(t,c)
    for d in ds:
        if (d & bt).bit_count() == 48:
            assert (t.bit_count(),c.bit_count()) in {(8,6),(10,5)}
            assert d != d & ~bt
            counts[t.bit_count()] += 1
print(len(ss),counts[8],counts[10])
```

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 5 |
| Distinct t | 206 |
| Pairs | 486 |
| Eligible comparisons | 127,441,368 |
| Smallest demand | 10,000,003 |
| Largest demand | 10,002,700 |

## Reproduce the check

Run `python -B Price48AS.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48AS0.xz](Price48AS0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 62,333. The verifier checks the lane bound independently. SHA-256 of decoded records is `a6bf04166c1b88b5714b9b0a91f44ff26b36bcf0cb58bd1866e68787470654a9`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
