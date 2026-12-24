# Exact rectangle partitions and fooling sets for two odd graphs

OpenGoat question `8e8ec5c27b0b`

The partition numbers are 10 and 35. Both logarithms equal log2 of the real rank, respectively log2(10) and log2(35). In fact this holds for all k>=1. Let n=2k+1 and N=binom(n,k). The N row stars partition the ones. The bipartite graph is regular of positive degree k+1, so edge counting gives Hall's condition. A perfect matching is a fooling set: two distinct rows have union of size at least k+1, hence at most one common disjoint k-set. A rectangle with both matching entries would require two such columns.

Explicit column indices in lexicographic row order, both lists of k-subsets numbered from 0:
k=2 [7,5,6,4,9,8,1,3,2,0]
k=3 [31,28,26,27,25,22,20,21,19,24,23,16,18,17,15,34,33,32,9,30,29,6,8,7,5,14,13,12,11,10,1,4,3,2,0].

For rank let f_T(X)=1[T subset X]. The spaces spanned at size r are nested by summing over one-point extensions (the sum of f_{T union {i}} over i outside T equals (k-r)f_T for r<k). The matrix maps f_T to (k+1-r) times the sum over U subset T of (-1)^|U| f_U by counting and inclusion-exclusion. Each successive quotient thus has a nonzero scalar action, including constants, and size k spans the whole space.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
certs = {2:[7,5,6,4,9,8,1,3,2,0],
         3:[31,28,26,27,25,22,20,21,19,24,23,16,18,17,15,34,33,32,9,30,29,6,8,7,5,14,13,12,11,10,1,4,3,2,0]}
for k, p in certs.items():
    rows = list(map(set, combinations(range(2*k+1), k)))
    assert sorted(p) == list(range(len(rows)))
    assert all(not (x & rows[j]) for x,j in zip(rows,p))
    assert all(rows[i] & rows[p[j]] or rows[j] & rows[p[i]]
               for i,j in combinations(range(len(rows)), 2))
    print(k, len(rows), 'matching and all cross pairs checked')
```
