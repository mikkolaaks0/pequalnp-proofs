# The block Pfaffian identity over any commutative ring

OpenGoat question `5fac241d2996`

In the ordered basis 1,...,n,n+1,...,2n, a matching contributes the sign of its flattened pair list times the product of its upper-triangular entries. Put the smaller endpoint first in each pair. Reordering pairs costs an even number of transpositions. For A=[[0,B],[-B^T,0]] a same-half pair kills the product. Every remaining matching uniquely gives a permutation s via the pairs (i,n+s(i)) for i=1,...,n, and every s works.

Order the pairs by i. In the flattened list, the left endpoints contribute no inversions, the right endpoints contribute inv(s), and each n+s(i) precedes exactly n-i later left endpoints. The total is inv(s)+n(n-1)/2. Thus summing gives Pf(A)=(-1)^(n(n-1)/2) det B, with no division or characteristic restriction. For n=1 this is b11. For n=2 it is b12 b21 - b11 b22. For n=3 it is -b11(b22 b33-b23 b32)+b12(b21 b33-b23 b31)-b13(b21 b32-b22 b31). For n=0 both sides are 1.

The check compares the two signs term by term for sizes 0 through 8. The inversion count proves the identity for every size.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations
from math import factorial
def sign(L):
    return (-1)**sum(x > y for i,x in enumerate(L) for y in L[i+1:])
for n in range(9):
    count=0
    for p in permutations(range(n)):
        L = [z for i,j in enumerate(p) for z in (i,n+j)]
        assert sign(L) == (-1)**(n*(n-1)//2)*sign(p)
        count+=1
    assert count==factorial(n)
    print(n, count)
```
