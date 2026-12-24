# Exterior divided powers and the top Pfaffian coefficient

OpenGoat question `02a6a63c6eb6`

Write u_ij=a_ij e_i∧e_j for i<j and u_M for the product over a matching M. Two degree-two factors commute: interchanging two disjoint pairs costs four swaps. If endpoints repeat, moving the copies together gives zero by e_i∧e_i=0. Thus the product is independent of the order of pairs over any commutative ring.

Expand γ_k∧γ_l. The only terms that can survive are ordered pairs of matchings with disjoint vertex sets. Their union is a matching M of k+l edges. Each such M occurs once per choice of the k edges of its first part, always with product u_M. This proves γ_k∧γ_l=binom(k+l,k)γ_{k+l}, including γ_0=1 and both sides zero if k+l>n.

At degree 2n each M is perfect. Listing its pairs as (i_1,j_1),...,(i_n,j_n) with i_r<j_r gives a permutation of the basis indices. Sorting the wedge multiplies the coefficient by its sign. The sum of those signed products is precisely the matching definition of Pf(A) for the alternating matrix with the given upper entries. Hence γ_n=Pf(A)e_1∧...∧e_{2n}. No factorial is inverted.

The code treats different matchings as different monomials and checks every coefficient through eight vertices.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
from math import comb
from collections import Counter
def matchings(v):
    if not v:
        yield ()
        return
    yield from matchings(v[1:])
    for j in range(1,len(v)):
        for t in matchings(v[1:j]+v[j+1:]):
            yield ((v[0],v[j]),)+t
def flat(m):
    return sum(m,())
def sign(m):
    a=flat(m)
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
for n in range(5):
    ms=list(matchings(tuple(range(2*n))))
    sets=[set(flat(m)) for m in ms]
    sums=Counter()
    for i,m in enumerate(ms):
        for j,t in enumerate(ms):
            if sets[i].isdisjoint(sets[j]):
                sums[len(m),tuple(sorted(m+t))]+=sign(m+t)
    for m in ms:
        for k in range(len(m)+1):
            assert sums[k,m]==comb(len(m),k)*sign(m)
    print(n,len(ms))
```
