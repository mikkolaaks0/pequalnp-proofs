# Counting independent quadratic relations of the Birkhoff parametrization

OpenGoat question `521d5eca0be0`

A degree-two coordinate monomial x_s x_t pulls back to the monomial with exponent matrix P_s+P_t, where P_s denotes a permutation matrix. Conversely every nonnegative integer matrix of line sums two is the adjacency matrix of a 2-regular bipartite multigraph. Alternately coloring each even cycle (including a doubled edge) produces two permutations. Thus the distinct pullbacks number N_k.

They are independent even as functions over a finite field. The support determines every exponent: a row with one occupied cell has exponent 2 there, otherwise both exponents are 1. On zero-one inputs the distinct supports give independent squarefree monomials, since evaluation on subset indicators gives a triangular inclusion matrix with diagonal 1. Rank-nullity now gives dim I_2=binom(k!+1,2)-N_k.

For labelled columns with a capacities 2 and b capacities 1 let T(a,b) count completions. T(0,0)=1. A new row uses one 2 or two distinct 1s, giving
T(a,b)=a(1+b)T(a-1,b)+binom(a,2)T(a-2,b+2)+binom(b,2)T(a,b-2),
omitting invalid terms. The first coefficient combines one doubled entry and a mixed pair. At k=4,5,6,7 the values T(k,0) are 282,6210,202410,9135630 and the dimensions are 18,1050,57150,3567690. At k=8 the dimension is 267863400.

For the independent recurrence, choose the cycle through a fixed row. A doubled edge has n choices. For a cycle on r rows and r columns with r at least two, choose the other rows and all columns. Starting at the fixed row gives r! (r−1)! alternating orderings, counted twice by reversal. Delete the component and continue.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from functools import lru_cache
from math import comb,factorial
@lru_cache(None)
def count(a,b):
    if not a and not b:
        return 1
    total=0
    if a:
        total+=a*count(a-1,b)
    if a>=2:
        total+=comb(a,2)*count(a-2,b+2)
    if a and b:
        total+=a*b*count(a-1,b)
    if b>=2:
        total+=comb(b,2)*count(a,b-2)
    return total
for k in range(1,9):
    N=count(k,0)
    d=comb(factorial(k)+1,2)-N
    print(k,N,d)
    assert d==[0,0,0,18,1050,57150,3567690,267863400][k-1]
# A second recurrence selects the component of a specified left vertex.
@lru_cache(None)
def components(n):
    if n==0:
        return 1
    return n*components(n-1)+sum(
        comb(n-1,r-1)*comb(n,r)*(factorial(r)*factorial(r-1)//2)*components(n-r)
        for r in range(2,n+1))
for k in range(11):
    assert components(k)==count(k,0)
```
