# Gain 50 with row and column quotas

For OpenGoat `8a0839a43c70`, the exhaustive test yields an integer certificate for each of the **1,976** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Each pair admits one price vector with cap M = 1,000,000.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size four and contains point 4 and omits point 2. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 2. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

The size bounds on s force exactly four points. Every such subset is closed by [the small-set lemma](../Research/Price50AL.lean). Point 1 is mandatory. After fixing membership of 2 and 4, the remaining two points are chosen from {10,11,15,22,24}, giving 10 openings. The rectangle t has gain fifty. By [the dimension bounds](Price48Z.md), its shape is five by ten, ten by five or six by nine. The first two shapes fit entirely in d. In the last shape exactly four cells are outside d.

## All four-point openings at gain 50 with point 2 absent from t

The four cases below are disjoint by membership in s. Their union has **7,709** pairs and 635 distinct choices of t. The least demand is 10,000,001. The threshold remains 10,000,000 throughout. All 2,026,268,821 eligible comparisons use the full family of w, even when point 2 belongs to w.

| Condition on s | Openings | Pairs | Least demand |
|---|---:|---:|---:|
| [2 and 4 present](Price50AO.md) | 5 | 1486 | 10000012 |
| [2 present and 4 absent](Price50AM.md) | 10 | 2577 | 10000001 |
| 2 absent and 4 present | 10 | 1976 | 10000002 |
| [2 and 4 absent](Price50C.md) | 10 | 1670 | 10000003 |

A direct count without the case split checks both the total and the union of the t masks.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if s.bit_count() == 4]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 50 and (not u & (1<<2))}
    ts.update(current)
    n += len(current)
    tests += len(current) * sum((d & b).bit_count() <= 50 for _,b in r)
print(len(ss), n, len(ts), tests)
# 35 7709 635 2026268821
```

## Current case

| Exhaustive count | Value |
|---|---:|
| Admissible s | 10 |
| Distinct t | 469 |
| Pairs | 1,976 |
| Eligible comparisons | 519,385,253 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,002,624 |

## Reproduce the check

Run `python -B Price50AN.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50AN0.xz](Price50AN0.xz), [Price50AN1.xz](Price50AN1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 68,600. The verifier checks the lane bound independently. SHA-256 of decoded records is `4502b1548a7727b9797547c435dbe808f760285d7e46b92adfeddd224cfbaf87`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
