# Gain 50 with row and column quotas

For OpenGoat `0c48fd7e5aac`, the exhaustive test yields an integer certificate for each of the **252** admissible pairs. The smallest demand is 10,000,026, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Set A constantly false, l = 12 and Z = 0 for each Boolean outcome. The same vector works for both. Conversely, when l > 11 the false outcome has 11 − l = 0, so its ordinary demand must already exceed ten times the cap. Dropping the nonnegative penalty from the load bound gives an ordinary certificate. The [Lean equivalence](../Research/Price50F.lean) treats the cut above eleven.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s has size four and its labels sum to more than 25. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t contains both points 22 and 2, and has at most six points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

## Coverage of the original question

There are **1,741** pairs for this question. The sum of the labels in s exceeds 25. Since it must contain 1, any set of at most two labels has sum at most 1 + 24 = 25. The hypothesis excludes size three and the upper bound is four. Thus exactly four labels occur.

The 1,489 pairs with point 2 outside t are already certified by [the four size-four tables](Price50AN.md), which allow arbitrary t of gain 50 omitting point 2. Use their single price vector for each Boolean outcome. The 252 remaining pairs have point 2 in t and are checked here. These cases are disjoint. To reproduce the combined count, run the following in the same folder. It prints the number of openings, ordered pairs, distinct t, and pairs with point 2 in t.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if s.bit_count()==4 and sum(i for i in range(25) if s >> i & 1)>25]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 50 and u & (1<<22) and u.bit_count()<=6}
    ts.update(current)
    n += len(current)
    tests += sum(1 for u in current if u & 4)
print(len(ss), n, len(ts), tests)
# 31 1741 269 252
```

## Counts for the new part

| Exhaustive count | Value |
|---|---:|
| Admissible s | 31 |
| Distinct t | 56 |
| Pairs | 252 |
| Eligible comparisons | 66,235,672 |
| Smallest demand | 10,000,026 |
| Largest demand | 10,002,529 |

## Reproduce the check

Run `python -B Price50AT.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50AT0.xz](Price50AT0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 61,748. The verifier checks the lane bound independently. SHA-256 of decoded records is `71deeeb3a8294485dbafab5825aa121b0241aa88341b8c1fc1f0516b4ef9a7f9`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
