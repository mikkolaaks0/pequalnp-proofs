# A division-free minor summation proof for Pfaffians

OpenGoat question `64f20233123d`

Let b_i be the rows of B and write [u,v]=uAv^T. Expand Pf(([b_i,b_j])) by matchings. The resulting function of the 2k rows is multilinear since each row occurs once per matching. It is alternating over any commutative ring: when rows r,s agree, terms pairing them vanish. The other matchings pair off under exchange of r and s. Using the same ordered pair list with just those labels interchanged gives the same product and opposite permutation sign. This works even when 2=0.

Expand each b_i in the standard basis. Repeated basis indices vanish. Group the remaining lists by their increasing index set T of size 2k. On the increasing list the value is Pf(A_T). Reordering by a permutation introduces its sign by alternation, so summing the products of coefficients over the orders gives det(B_{•,T}). Thus Pf(BAB^T)=sum_T det(B_{•,T}) Pf(A_T).

For m=2k only det(B)Pf(A) remains. For k=1 this is the sum over s<t of (B_1s B_2t-B_1t B_2s)A_st. For m<2k the sum is empty. The proof uses integer polynomial operations, so specialization from generic entries also works in every characteristic.

The check evaluates both sides over the integers for rectangular and square matrices. The proof handles arbitrary rings directly.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations, combinations
from math import prod
from random import Random
rng=Random(731)
def det(M):
    return sum((-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
               *prod(M[i][j] for i,j in enumerate(p)) for p in permutations(range(len(M))))
def pf(A,T):
    if not T:
        return 1
    return sum((-1)**(j+1)*A[T[0]][T[j]]*pf(A,T[1:j]+T[j+1:]) for j in range(1,len(T)))
for r in (0,2,4,6):
    for m in range(8):
        A=[[rng.randrange(-3,4) for _ in range(m)] for _ in range(m)]
        A=[[A[i][j]-A[j][i] for j in range(m)] for i in range(m)]
        B=[[rng.randrange(-3,4) for _ in range(m)] for _ in range(r)]
        C=[[sum(x[i]*A[i][j]*y[j] for i in range(m) for j in range(m))
            for y in B] for x in B]
        assert pf(C,tuple(range(r)))==sum(
            det([[row[j] for j in T] for row in B])*pf(A,T)
            for T in combinations(range(m),r))
    print(r,'rows checked')
```
