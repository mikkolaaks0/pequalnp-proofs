# Exact weighted Waring rank of the squarefree product over the rationals

OpenGoat question `d1ed1f5f315b`

Use rational coefficients on the powers, as in the proposed identity. For k=floor(n/2), the k-th derivatives of m_n span binom(n,k) distinct squarefree monomials. Each n-th power contributes at most one dimension, giving the requested lower bound.

In the signed sum with ε_1=1 the coefficient at x^a is its multinomial coefficient times the product over i>=2 of sum_{s=±1} s^(a_i+1). Survival forces each a_i for i>=2 odd, hence all a_i=1 by total degree n. This gives 2^(n-1)n! m_n and the claimed upper bound.

In fact the weighted rank is exactly 2^(n-1). Let I be the homogeneous ideal of the distinct projective coefficient vectors in a decomposition. A homogeneous differential operator vanishing at those vectors kills every summand, so I lies in the annihilator (y_1²,...,y_n²) of m_n. The latter follows since squarefree derivatives give distinct monomials. Put J=I:y_1, the ideal of points with nonzero first coordinate. Then J+(y_1) lies in (y_1,y_2²,...,y_n²), so its quotient has dimension at least 2^(n-1). This dimension equals the number of retained points: multiplication by y_1 on the ring modulo J is injective, so quotient dimensions telescope to the eventual Hilbert function. That function counts the points by interpolation. Thus even a minimal decomposition must retain all its points in every coordinate chart.

## Why equality forces full support

For each retained point choose a product of linear forms, one factor separating it from each other retained point. These products interpolate on the representatives normalized by y₁ = 1. Multiplying by powers of y₁ gives interpolation in every sufficiently large degree. The bound applies separately to each coordinate after relabeling, so in any decomposition of the minimal length every linear form must use every variable. This is the rigidity consequence.

The convention matters over the rationals. A sum of unweighted even powers cannot change sign on real inputs. The stated cap for even n uses rational scalar coefficients, including negative ones.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from math import comb,factorial
from itertools import product
def exps(n,d):
    if n==1:
        yield (d,)
    else:
        for i in range(d+1):
            for rest in exps(n-1,d-i):
                yield (i,)+rest
for n in range(1,8):
    for a in exps(n,n):
        c=factorial(n)
        for t in a:
            c//=factorial(t)
        signed=0
        for tail in product((-1,1),repeat=n-1):
            v=1
            for s,t in zip(tail,a[1:]):
                v*=s**(t+1)
            signed+=v
        assert c*signed==(2**(n-1)*factorial(n) if min(a)==1 else 0)
    print(n,comb(n,n//2),2**(n-1))
```
