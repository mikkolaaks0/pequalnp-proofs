# Counting nonsingular alternating matrices by the first row

OpenGoat question `6e72cd89222b`

Let A_n count the nonsingular alternating forms in a fixed ordered basis of size 2n. We have A_0=1. The first row on the remaining coordinates is a nonzero linear functional L, giving q^(2n-1)-1 choices. For each L fix a vector u in that coordinate space with L(u)=1 and a basis of W=ker L. In the basis e_1,u,W the matrix has rows in blocks
[0,1,0], [-1,0,b], [0,-b^T,C].
Here b is arbitrary of length 2n-2 and C is alternating. This change of coordinates is fixed once L is chosen, so each choice counts once. Expanding along the first row and then the first column gives determinant det C, also in characteristic two.

Thus A_n=(q^(2n-1)-1)q^(2n-2)A_{n-1}, whence A_n=q^(n(n-1)) times the product of q^(2i-1)-1 over i=1,...,n. At q=2 these matrices are adjacency matrices of labelled simple graphs. Pfaffian signs disappear, so Pf counts perfect matchings modulo 2. Since det=Pf² this count is odd exactly for nonsingular matrices. There are 4 times 7=28 such graphs on four vertices and 64 times 7 times 31=13888 on six.

The direct check enumerates graphs and counts matchings by their partner at the least available vertex. It uses no matrix rank test.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
from math import prod
def parity(mask,rows):
    if not mask:
        return 1
    i=(mask&-mask).bit_length()-1
    rest=mask^(1<<i)
    return sum(parity(rest^(1<<j),rows) for j in range(len(rows))
               if rest&rows[i]&(1<<j))%2
for n in (1,2,3):
    edges=list(combinations(range(2*n),2))
    ans=0
    for g in range(1<<len(edges)):
        rows=[0]*(2*n)
        for t,(i,j) in enumerate(edges):
            if (g>>t)&1:
                rows[i]|=1<<j
                rows[j]|=1<<i
        ans+=parity((1<<(2*n))-1,rows)
    assert ans==2**(n*(n-1))*prod(2**(2*i-1)-1 for i in range(1,n+1))
    print(2*n,ans)
```
