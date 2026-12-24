# A rational parametrization for the residual Birkhoff quadratic

OpenGoat question `5fcab21d7fb1`

Let E_j,O_j be elementary symmetric functions of degree j in the three even and the three odd cell-products. E_3=O_3 since both use all nine cells. Expansion gives q_B(λ)=2λ²-(E_1-O_1)λ+E_2+O_2 and Δ=(E_1-O_1)^2-8(E_2+O_2).

Here is a full rational parametrization, including sparse B. Choose any eight entries apart from x=B_11. Write E_1-O_1=d x+g and E_2+O_2=m x+l. These are affine since x occurs in just one product of each parity. Obtain constants at x=0 and slopes by subtracting from values at x=1. Choose any rational t. Solve
(2dt+8m)x=-(t²+2gt+8l).
If the coefficient vanishes take all rational x when the right side is zero, none otherwise. Discard x if dx+g+t=0. This gives exactly the requested matrices: the equation is equivalent to Δ=(dx+g+t)^2, and any nonzero rational square root y recovers t=y-dx-g. The two roots are (dx+g±y)/4.

For B with rows (0,1,1),(1,0,1),(1,u,v), the even triple is (0,1,u) and odd triple a permutation of (0,v,0). Thus (u,v)=(-1,0) gives Δ=8 and (2,1) gives Δ=-12. Scale rows independently by arbitrary nonzero rationals: Δ scales by the square of their product. These families realize Q(√2) and Q(√−3).

In the two examples the discriminants have different nontrivial square classes, so both quadratic fields are genuine extensions.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product,combinations
def coeff(B):
    a,b,c,d,e,f,g,h,i=B
    E=(a*e*i,b*f*g,c*d*h)
    O=(c*e*g,b*d*i,a*f*h)
    return sum(E)-sum(O),sum(x*y for L in (E,O) for x,y in combinations(L,2))
for tail in product((-1,0,1),repeat=8):
    g,l=coeff((0,)+tail)
    dg,ml=coeff((1,)+tail)
    d,m=dg-g,ml-l
    for x,t in product(range(-2,3),repeat=2):
        a,b=coeff((x,)+tail)
        assert (a,b)==(d*x+g,m*x+l)
        assert (a*a-8*b==(a+t)**2)==((2*d*t+8*m)*x==-(t*t+2*g*t+8*l))
for u,v,delta in [(-1,0,8),(2,1,-12)]:
    a,b=coeff((0,1,1,1,0,1,1,u,v))
    assert a*a-8*b==delta
    print(u,v,delta)
```
