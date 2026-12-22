# Gain 48 with row and column quotas

For OpenGoat `95adbe960c74`, the exhaustive test yields an integer certificate for each of the **5,700** admissible pairs. The smallest demand is 10,000,003, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1, the same p,f,g on both sides and Z identically zero. Each side has H greater than 10000000 and every eligible load L is at most 1000000. Thus the strict bound holds on both sides, including the version with Z added to the load.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s is either {1, 2} or {1, 4}. Among the nonempty closed rectangles omitting point 1 that gain exactly 48 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 48. No additional restrictions on t are applied to w.

## What the four tables cover together

The second point of s can be 2, 4, 10, 11, 15, 22 or 24. This table covers the first two. Three earlier tables cover [10 and 11](Price48X.md), [15](Price48AE.md) and [22](Price48W.md). Together they handle every two-point s omitting 24, with **17,056** pairs from 4,251 distinct choices of t. The least demand is 10,000,003 against a cap of 1,000,000. The separate [point 24 table](Price48M.md) handles heights at most six and is excluded from this total.

The following independent census checks the combined domain and number of tested inequalities. Run it in the Computations directory.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if s.bit_count()==2 and not s & (1<<24)]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 48}
    ts.update(current)
    n += len(current)
    tests += len(current) * sum((d & b).bit_count() <= 48 for _,b in r)
print(len(ss), n, len(ts), tests)
# 6 17056 4251 4466451830
```

## Counts for this branch

| Exhaustive count | Value |
|---|---:|
| Admissible s | 2 |
| Distinct t | 3,553 |
| Pairs | 5,700 |
| Eligible comparisons | 1,492,550,570 |
| Smallest demand | 10,000,003 |
| Largest demand | 10,003,543 |

## Reproduce the check

Run `python -B Price48AF.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price48AF0.xz](Price48AF0.xz), [Price48AF1.xz](Price48AF1.xz), [Price48AF2.xz](Price48AF2.xz), [Price48AF3.xz](Price48AF3.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 53,367. The verifier checks the lane bound independently. SHA-256 of decoded records is `8335aa99cf09edf919a2934747c4cb7a8997a020e60341b151bcbd1bed8f982f`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
