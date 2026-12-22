# Gain 48 with row and column quotas

For OpenGoat `022513c41fb8`, the exhaustive test yields an integer certificate for each of the **1,682** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has seven points. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## Completion at heights seven and eight

The opening s has to contain point 1 and lie in a fixed eight-point set. At size seven there are seven possible single-point omissions. Exactly three keep s closed, namely omitting 4, 15 or 24. At size eight the unique opening is closed. [The eight-point case](Price48Z.md) and this one therefore give a price certificate for every admissible s of size at least seven at gain 48.

The combined result covers **2,130** pairs from 4 openings with 918 distinct choices of t. The least demand is 10,000,002, greater than ten times the cap. A direct census without the split by size confirms 559,544,656 eligible load comparisons.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if s.bit_count() >= 7]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 48}
    ts.update(current)
    n += len(current)
    tests += len(current) * sum((d & b).bit_count() <= 48 for _,b in r)
print(len(ss), n, len(ts), tests)
# 4 2130 918 559544656
```

## Counts for the seven-point case

| Exhaustive count | Value |
|---|---:|
| Admissible s | 3 |
| Distinct t | 915 |
| Pairs | 1,682 |
| Eligible comparisons | 441,849,680 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,002,568 |

## Reproduce the check

Run `python -B Price48Y.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48Y0.xz](Price48Y0.xz), [Price48Y1.xz](Price48Y1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 75,206. The verifier checks the lane bound independently. SHA-256 of decoded records is `1a88f8c4f9cfa60ff91250d5fde322434bbe0611ee21ff14f964fddfef969b37`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
