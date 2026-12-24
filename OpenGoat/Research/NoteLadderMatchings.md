# A signed ladder determinant counts Fibonacci matchings

OpenGoat question `6be56646e845`

Index both color classes from left to right, using the black vertex as the row. Its neighbors in columns i-1,i,i+1 have weights -1,1,1 respectively whenever present. Thus K_n has diagonal 1, subdiagonal -1 and superdiagonal 1. Each square has negative sign product.

Set D_0=1 for the empty determinant and D_1=1. Expanding the last row for n>=2 gives D_{n-1} from the diagonal. The entry -1 in column n-1 has cofactor sign -1. In its minor the last column has just a final 1, leaving D_{n-2}. Thus D_n=D_{n-1}+D_{n-2}, including D_2=2.

At the right end a matching uses either the rung or both horizontal edges going left, leaving a ladder of width n-1 or n-2 respectively. The empty ladder and a single rung each have one matching. Hence #PM(L_n)=D_n=F_{n+1} with F_0=0,F_1=1. Equivalently a matching gives adjacent disjoint swaps and fixed points, each swap contributing sign -1 and edge product -1, so every term is positive.

This check compares the signed permutation sum with a direct search on the edges of the ladder.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations
from functools import lru_cache
def count(n):
    @lru_cache(None)
    def visit(free):
        if not free:
            return 1
        i=(free & -free).bit_length()-1
        neighbors=[i^1]+[j for j in (i-2,i+2) if 0<=j<2*n]
        return sum(visit(free^(1<<i)^(1<<j)) for j in neighbors if free>>j&1)
    return visit((1<<(2*n))-1)
a,b=0,1
for n in range(9):
    d=0
    for p in permutations(range(n)):
        if any(abs(i-j)>1 for i,j in enumerate(p)):
            continue
        swaps=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        negatives=sum(i>j for i,j in enumerate(p))
        term=(-1)**(swaps+negatives)
        assert term==1
        d+=term
    assert d==b==count(n)
    print(n,d)
    a,b=b,a+b
```
