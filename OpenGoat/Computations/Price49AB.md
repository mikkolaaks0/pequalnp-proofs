# Gain 49 with row and column quotas

For OpenGoat `ce59370d0194`, the exhaustive test yields an integer certificate for each of the **1,875** admissible pairs. The smallest demand is 10,000,002, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Use A constantly false, l = 1 and Z = 0 for each Boolean outcome. A common vector for the two outcomes gives the strict demand inequality and the required load bounds.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s contains at least four points and omits points 2 and 22. Among the nonempty closed rectangles omitting point 1 that gain exactly 49 cells of d, select those for which there is no further restriction on t. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 49. No additional restrictions on t are applied to w.

The hypothesis on t does not explicitly require closure. [The large-gain reduction](Price49Q.md#why-the-t-enumeration-is-exhaustive-here) shows that a gain above 45 forces t to equal its row closure and omit point 1. This uses the same masks and the same product with row 1 erased. The proof in [Price49Q.lean](../Research/Price49Q.lean) and the separate finite census in [Price49Q.py](Price49Q.py) apply here as well.

## Gain 49 with point 2 absent from s

Combining all six branches yields the following stronger statement. Take any admissible s omitting point 2 and **any** t of gain 49. Some nonnegative integer prices p, f, g with cap 1,000,000 have demand strictly above 10,000,000 and satisfy every eligible load constraint. In particular, both Boolean outcomes can use the same prices and zero penalty.

Split on point 22 in s. If present, split again on point 4. Otherwise, partition by the size of s, which is positive since s contains point 1. In the size-three case the extra height condition is automatic since the maximum area at height at most four is 48. The closure reduction above applies to all six cases.

| Restriction on s | Choices of s | Pairs | Minimum demand |
|---|---:|---:|---:|
| [22 and 4 present](Price49A.md) | 15 | 1757 | 10000001 |
| [22 present and 4 absent](Price49B.md) | 15 | 2553 | 10000001 |
| [22 absent and size one](Price49AA.md) | 1 | 617 | 10000007 |
| [22 absent and size two](Price49AD.md) | 5 | 1751 | 10000020 |
| [22 absent and size three](Price49Q.md) | 10 | 2147 | 10000003 |
| 22 absent and size at least four | 16 | 1875 | 10000002 |
| All | **62** | **10700** | **10000001** |

The six disjoint sets of pairs require 2,808,227,835 comparisons. A given t can occur in more than one branch, so the union of **885** distinct t is counted directly. To check the combined counts independently of the six filters, run the following in this directory.

```python
from Price49A import starters, rectangles, area, D, clear, ROW
ss = [s for s in starters() if not (s >> 2 & 1)]
ds = [D & ~area(s, clear(s)) for s in ss]
ts, n, tests = set(), 0, 0
r = [(u,area(u,c)) for u,c in rectangles() if not u & ROW]
for d in ds:
    current = {u for u,b in r if (d & b).bit_count() == 49}
    ts.update(current)
    n += len(current)
    tests += len(current) * sum((d & b).bit_count() <= 49 for _,b in r)
print(len(ss), n, len(ts), tests)
# 62 10700 885 2808227835
```

## Counts for the current branch

| Exhaustive count | Value |
|---|---:|
| Admissible s | 16 |
| Distinct t | 564 |
| Pairs | 1,875 |
| Eligible comparisons | 492,385,661 |
| Smallest demand | 10,000,002 |
| Largest demand | 10,002,669 |

## Reproduce the check

Run `python -B Price49AB.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price49AB0.xz](Price49AB0.xz), [Price49AB1.xz](Price49AB1.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 69,459. The verifier checks the lane bound independently. SHA-256 of decoded records is `dd6b492d8e682b3baf58bcb436afb3ac02561b56420ec9c4efff6d304368b6c4`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
