# All admissible Pfaffian sign twists on four and six indices

OpenGoat question `479a08bcbc8a`

Assume 1 and -1 are distinct. Put c=χ(empty), s_S=cχ(S). The empty entry forces the scalar c, and pairs force the new matrix entries s_ij a_ij. For every even S we need s_S to equal the product of the pair signs along each perfect matching of S: isolate one matching by taking just its edges nonzero with weight one. This is also sufficient term by term. At n=4 this is exactly χ(empty)χ(1234)=χ(12)χ(34)=χ(13)χ(24)=χ(14)χ(23).

For i,j>1 put b_ij=s_ij s_1i s_1j. The matching equations on {1,i,j,k} make b_ij=b_ik=b_jk. Hence all b_ij equal one sign b, as the edges are connected under sharing a vertex. Put u_1=1 and u_i=b s_1i otherwise. Then s_ij=b u_i u_j for every pair. Every matching on S therefore has product b^(|S|/2) times the product of u_i for i in S. This gives
χ(S)=c b^(|S|/2) product_{i in S} u_i.
The independent parameters c,b,u_2,...,u_n are uniquely recoverable and multiply componentwise. The group is (C2)^(n+1), of order 32 at n=4 and 128 at n=6. In characteristic two numerical signs coincide, so the numerical action is trivial.

The check enumerates arbitrary pair signs. The factor two restores the independent sign of the empty coordinate.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product,combinations
for n in (4,6):
    pairs=list(combinations(range(n),2))
    quads=list(combinations(range(n),4))
    total=0
    for bits in product((-1,1),repeat=len(pairs)):
        s=dict(zip(pairs,bits))
        if not all(s[i,j]*s[k,l]==s[i,k]*s[j,l]==s[i,l]*s[j,k]
                   for i,j,k,l in quads):
            continue
        b=s[1,2]*s[0,1]*s[0,2]
        u=[1]+[b*s[0,i] for i in range(1,n)]
        assert all(s[i,j]==b*u[i]*u[j] for i,j in pairs)
        total+=2
    assert total==2**(n+1)
    print(n,total)
```
