# Exact counts for square and cube face equations over residue rings

OpenGoat question `fe3b72a75b56`

Write q=p^k, U=q-q/p, and call an array primitive if some entry is a unit. For m=4 or 8 entries, nonprimitive arrays contribute p^m F(k-2) for k>=2: divide by p, impose the quadratic equations modulo p^(k-2), and lift by one free digit per entry. F(0)=1 and at k=1 only zero is nonprimitive.

For a primitive square choose the first row with a unit in q^2-(q/p)^2 ways. If it is row one, row two must be one of its q multiples by the determinant equation. If only row two is primitive, row one has q/p possible multiples. Substitution gives N=(p+1)p^(3k-1)-p^(2k-1), hence p^3+p^2-p at k=1 and 88,736,945,26001 for q=4,8,9,27.

For a primitive cube mark a unit vertex, move it to 000 by bit flips and scale it to 1. Its neighbors a,b,c force ab,ac,bc on layer two. The last entry abc+d is allowed exactly if ad=bd=cd=0. Weight each marked cube by the reciprocal of its unit count. At d=0 each unit neighbor doubles that count. At valuation t of nonzero d, each neighbor has p^t choices in its annihilator, all nonunits. The opposite vertex is a unit only for t=0. Including 8U marking and scaling choices gives primitive count U(2q/p+U)^3 + 4U^2 + 8U^2 sum_{t=1}^{k-1} p^(2t). Add the nonprimitive term above.

## Summing the strata

Write P_m(j) for the primitive count at exponent j. The contribution at minimum valuation i with 2i<k is p^(mi) P_m(k−2i). The remaining arrays have every entry divisible by p^ceil(k/2) and contribute p^(m floor(k/2)). These strata are disjoint.

For the cube with d=0, an axis contributes q/p nonunit choices of weight 1 and U unit choices of weight 1/2. For d of order t<k, the number of such d is U/p^t. There are p^(3t) choices for the three neighbors. For t=0 both antipodes are units and the weight is 1/2. For higher t only the marked vertex is a unit.

| Modulus | Square | Cube |
|---:|---:|---:|
| 4 | 88 | 832 |
| 8 | 736 | 17,728 |
| 9 | 945 | 19,665 |
| 27 | 26,001 | 2,025,729 |

The code checks all four square counts by direct enumeration. For moduli up to 9 it also counts cubes independently as pairs of valid layers. The cube count at 27 uses the formula.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
def two(p,k):
    return (p+1)*p**(3*k-1)-p**(2*k-1)
def prim(p,k):
    q=p**k
    u=q-q//p
    return u*(2*(q//p)+u)**3+4*u*u+8*u*u*sum(p**(2*t) for t in range(1,k))
def three(p,k):
    return p**(8*(k//2))+sum(p**(8*i)*prim(p,k-2*i) for i in range((k+1)//2))
for p,k in [(2,1),(3,1),(2,2),(2,3),(3,2),(3,3)]:
    q=p**k
    layers=[(a,b,c,d) for a,b,c,d in product(range(q),repeat=4) if (a*d-b*c)%q==0]
    assert len(layers)==two(p,k)
    if q<=9:
        total=sum(1 for a,b,c,d in layers for A,B,C,D in layers
                  if (a*B-b*A)%q==0 and (a*C-c*A)%q==0 and (c*D-d*C)%q==0 and (b*D-d*B)%q==0)
        assert total==three(p,k),(q,total,three(p,k))
    print(q,len(layers),three(p,k))
```
