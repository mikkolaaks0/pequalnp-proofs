# Two cycle types account for all 1050 quadratic relations

OpenGoat question `39d95c455de2`

Restrict M to nonnegative matrices of line sums 2, since negative entries have empty fibre. A doubled edge is forced in both permutations. Each cycle of single edges independently has two alternating assignments to an ordered pair. For c>0 exchange of the permutations acts freely, giving 2^(c-1) unordered pairs. For c=0 there is one pair (P,P), not one half. Thus the corrected sum uses only c>=1, or uses 2^max(c-1,0)-1 for every M.

Each fibre of size h contributes h-1 relations: its coordinate monomials pull back to one exponent monomial. Different matrices are independent even on binary inputs because each row support fixes its exponents and the subset incidence matrix is unit triangular.

At k=5 only two cycles can contribute, and each such fibre contributes one. Type (4,4) leaves one doubled edge, with 25 positions. Partition the remaining rows and columns each into two unordered pairs (3 ways each), then match the pairs in 2 ways. This gives 25*3*3*2=450. Type (4,6) gives binom(5,2)^2=100 choices for the square, then 3!=6 choices for the six-cycle as the complement of a permutation in K_{3,3}. Thus 450+600=1050. At k=4 only two squares contribute, giving 3*3*2=18.

The computation groups actual unordered pairs with repetition, including exactly one square for each permutation. Connected components of the single edges supply the cycle lengths independently.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from collections import Counter
from itertools import permutations, combinations_with_replacement
for n in (4,5):
    fibres=Counter(tuple(tuple(sorted(pair)) for pair in zip(s,t))
                   for s,t in combinations_with_replacement(permutations(range(n)),2))
    types=Counter()
    for M,size in fibres.items():
        edges={(i,j) for i,(a,b) in enumerate(M) if a!=b for j in (a,b)}
        cycles=[]
        while edges:
            current={edges.pop()}
            while True:
                more={(i,j) for i,j in edges if any(i==r or j==s for r,s in current)}
                if not more:
                    break
                current |= more
                edges -= more
            cycles.append(len(current))
        assert size==2**max(len(cycles)-1,0)
        if size>1:
            types[tuple(sorted(cycles))]+=size-1
    assert types==({(4,4):18} if n==4 else {(4,4):450,(4,6):600})
    print(n,len(fibres),types)
```
