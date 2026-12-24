# A two-index induction for the four-term Pfaffian relation

OpenGoat question `0ffa4e8c3138`

Write p(T)=Pf(A_T) in increasing order and p(empty)=1. For empty S, expansion along the first row gives p(abcd)=A_ab A_cd-A_ac A_bd+A_ad A_bc, exactly the proposed signs.

Assume the identity for spectators of size |S|-2 over all commutative rings. Work first with a generic alternating matrix over the rational function field in its strict upper entries. Take r,s the last two spectator indices, S'=S minus {r,s}, t=A_rs and D=[[0,t],[-t,0]]. On abcdS the matrix is [[B,C],[-C^T,D]]. Adding combinations of the last two rows to earlier rows, with the corresponding column operations, preserves the Pfaffian: it is alternating multilinear in the basis vectors by its matching expansion. The block row operation with diagonal I and upper right -C D^(-1) therefore gives by congruence diag(B+C D^(-1) C^T,D).

This works on every principal restriction TS with T even in abcd, using the same reduced matrix H=B+C D^(-1) C^T restricted to TS'. Hence p(TS)=t Pf(H_{TS'}). No index changes position. Each of the four products gains the same factor t² and induction gives zero. The original expression is an integer polynomial zero in the generic field, so its coefficients vanish. Specialize to any ring, including singular pivots and characteristic two.

The numerical check uses only first-row expansion, including examples in which the chosen pivot vanishes.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
from functools import lru_cache
from random import Random
rng=Random(401)
for n in range(4,15,2):
    @lru_cache(None)
    def pf(T):
        if not T:
            return 1
        return sum((-1)**(j+1)*A[T[0],T[j]]*pf(T[1:j]+T[j+1:])
                   for j in range(1,len(T)))
    S=tuple(range(4,n))
    for trial in range(10):
        A={ij:rng.randrange(-4,5) for ij in combinations(range(n),2)}
        if n>4 and trial%2==0:
            A[n-2,n-1]=0
        pf.cache_clear()
        p=lambda *a:pf(tuple(a)+S)
        assert p()*p(0,1,2,3)-p(0,1)*p(2,3)+p(0,2)*p(1,3)-p(0,3)*p(1,2)==0
    print(len(S),'spectators')
```
