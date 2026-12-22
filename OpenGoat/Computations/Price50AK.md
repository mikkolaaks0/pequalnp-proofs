# Gain 50 with row and column quotas

For OpenGoat `23370055221a`, the exhaustive test yields an integer certificate for each of the **67** admissible pairs. The smallest demand is 10,000,011, greater than 10,000,000. Every permitted rectangle has load at most 1,000,000.

Each pair admits one price vector with cap M = 1,000,000.

## Domain

The fixed sets, point-1 exclusion and 25 by 30 mask matrix are as in [the first gain-49 test](Price49A.md). Enumerate closed subsets s containing point 1 of {1, 2, 4, 10, 11, 15, 22, 24}. Here s is exactly {1, 2, 4, 10, 11, 15, 22}. Among the nonempty closed rectangles omitting point 1 that gain exactly 50 cells of d, select those for which t omits point 2 and has at most five points. The load test applies to **all** nonempty closed w omitting point 1 with gain at most 50. No additional restrictions on t are applied to w.

## Why five rows and ten columns suffice for the census

In the given table, each point hits six lines and each pair of distinct points hits one common line. More generally, if each point hits k lines and each pair shares at most one, the number of lines hit by x points is at least kx − x(x−1)/2. Add points one at a time. A new point shares at most one line with each earlier point. [Price50AK.lean](../Research/Price50AK.lean) proves this counting bound for arbitrary finite sets and its application to the dimensions below.

If c is the number of common clear columns, this gives 13x + 2c ≤ 60 + x². At heights 1, 2, 3, 4 and 5, the corresponding area bounds are 24, 38, 45, 48 and 50. Thus gain 50 with x ≤ 5 forces a five by ten product, all of it still in d. A five-point set has ten clear columns exactly when no three of its points are collinear. Each pair then accounts for a separate collision. Conversely, if three points share one line, count them first and the third hits at least five new lines instead of four.

The [small-set closure lemma](../Research/Price50AL.lean) applies with k = 6. The code below also checks closure directly. It counts 4,180 five-point sets with ten common clear columns outside points 1 and 2. Containment in d leaves **67** in this task and **52** in [the related opening](Price50V.md), in agreement with the two price verifiers. These restrictions on t are not imposed on w.

```python
from RowEight import M, clear, close
from Price49A import area, D
from itertools import combinations
assert all(u.bit_count() == 6 for u in M)
assert all((u & v).bit_count() == 1 for u,v in combinations(M, 2))
products = []
for r in combinations([i for i in range(25) if i not in (1, 2)], 5):
    t = sum(1 << i for i in r)
    c = clear(t)
    assert c.bit_count() <= 10
    if c.bit_count() == 10:
        assert close(c) == t
        products.append(area(t,c))
print(len(products))
for s in (4230166, 20974614):
    d = D & ~area(s, clear(s))
    print(s, sum(b & d == b for b in products))
```

## Verification counts

| Exhaustive count | Value |
|---|---:|
| Admissible s | 1 |
| Distinct t | 67 |
| Pairs | 67 |
| Eligible comparisons | 17,613,630 |
| Smallest demand | 10,000,011 |
| Largest demand | 10,002,521 |

## Reproduce the check

Run `python -B Price50AK.py` in this directory with Python 3.10+ and assertions enabled. Keep [RowEight.py](RowEight.py), [Price49A.py](Price49A.py), [Price50F.py](Price50F.py) and [Price50AK0.xz](Price50AK0.xz) in the same folder. No third-party packages are needed.

The [binary format and integer lane check](Price49A.md#verification) are unchanged. Each p vanishes off the residual set. Deficits for f and g count all four row and clear-column sets, with subtraction truncated at zero. The largest stored coordinate is 60,131. The verifier checks the lane bound independently. SHA-256 of decoded records is `e4c0b41d67077244e1c5fd42599335e7814150ccb05f49b15f0b60e1df28cb3a`.

The [ten-block obstruction](../Research/Price49A.lean) follows by summing loads over the proposed blocks. The data-dependent hypotheses have been verified by the integer program in Python. A full Lean formalization of this enumeration remains open.
