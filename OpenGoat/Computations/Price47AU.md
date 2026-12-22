# Gain 47 with row and column quotas

For OpenGoat `c6186db16cdd`, the exhaustive test yields an integer certificate for each of the **3,674** admissible pairs. The smallest demand is 10,000,014, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use l = 1 and the same vector on both sides. For every eligible w, choose the false outcome. Its coefficient is 11 − 1 = 10, so the supremum term vanishes. The strict comparison is exactly 10 times the individual load being less than the demand. The [Lean reduction](../Research/Price47K.lean) handles the supremum term.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has at most two points. Among the nonempty closed rectangles omitting point 1 that gain exactly 47 cells of d, select those for which t omits points 24 and 20 and contains point 9. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 47. No additional restrictions on t are applied to w.

## Both ranges for the size of s

Point 9 is required in t, and points 20 and 24 are excluded. [The large-opening case](Price47K.md) and this one together give exact witnesses whenever s has at most two points or at least six. There are eight small openings and nineteen large ones. The total is **8,140** pairs from 1,000 distinct choices of t. The smallest demand is 10,000,002, greater than ten times the cap. A direct count over both ranges gives 2,120,388,445 eligible comparisons.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if (s.bit_count() <= 2 or s.bit_count() >= 6)]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 47 and (not u & ((1<<24)|(1<<20)) and u & (1<<9))}
    ts.update(current)
    n += len(current)
    tests += len(current) * sum((d & b).bit_count() <= 47 for _,b in r)
print(len(ss), n, len(ts), tests)
# 27 8140 1000 2120388445
```

## Counts for the small openings

| Exhaustive count | Value |
|---|---:|
| Admissible s | 8 |
| Distinct t | 609 |
| Pairs | 3,674 |
| Eligible comparisons | 950,469,916 |
| Smallest demand | 10,000,014 |
| Largest demand | 10,005,950 |

## Reproduce the check

Run `python -B Price47AU.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price47AU0.xz](Price47AU0.xz), [Price47AU1.xz](Price47AU1.xz), [Price47AU2.xz](Price47AU2.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 55,018. The verifier checks the lane bound independently. SHA-256 of decoded records is `7295903f94055bd072e77d293e48fc03f257999b3d006e2cf6838703f1ea61d3`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
