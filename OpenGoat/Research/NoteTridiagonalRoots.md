# Counting distinct roots of the constant tridiagonal determinant

OpenGoat question `62fa8325abbb`

Expansion gives D_0=1, D_1=a, D_n=a D_{n-1}-D_{n-2}. For any a in F_q the roots of t^2-at+1 lie in F_(q^2) and are z and z^{-1}. Frobenius fixes their sum exactly when z^q=z or z^q=z^{-1}. Thus z lies in one of the cyclic groups of orders q-1 and q+1, whose intersection is {1,-1}.

For z distinct from its inverse the recurrence gives D_n(z+z^{-1})=(z^(n+1)-z^(-n-1))/(z-z^{-1}). Vanishing is equivalent to z^(2n+2)=1. In the two groups there are g1=gcd(2n+2,q-1) and g2=gcd(2n+2,q+1) solutions. Exclude both 1 and -1 from each group. The remaining sets are disjoint, and the quadratic shows that each trace has exactly two representatives related by inversion. This contributes (g1+g2-4)/2 distinct a.

At the two exceptional traces the recurrence gives D_n(2)=n+1 and D_n(-2)=(-1)^n(n+1). The field has odd characteristic q, so these add two distinct roots exactly if q divides n+1. The count is (g1+g2)/2 - 2 + 2[q divides n+1].

The direct recurrence tests every possible diagonal value for the listed dimensions and all odd primes through 101.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from math import gcd
for q in range(3,102,2):
    if any(q%d==0 for d in range(2,int(q**0.5)+1)):
        continue
    a=list(range(q))
    last=[0]*q
    now=[1]*q
    for n in range(4*q+1):
        g1=gcd(2*n+2,q-1)
        g2=gcd(2*n+2,q+1)
        assert now.count(0)==(g1+g2)//2-2+2*((n+1)%q==0)
        last,now=now,[(t*x-y)%q for t,x,y in zip(a,now,last)]
    print(q,4*q+1)
```
