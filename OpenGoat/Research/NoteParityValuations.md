# The same parity obstruction in two truncated rings

OpenGoat question `2e8dd901cf95`

Neither ring admits such a map for n>=2 and k>=1. In Z/p^kZ let v be the p-adic order truncated at k, with v(0)=k. Then xy=0 exactly when v(x)+v(y)>=k. Hamming distance is odd precisely across the two Hamming-weight parity classes. Each class contains at least two points. Let a,b be the minimum orders in the even and odd classes respectively. Take a minimizing even point and any different even point. Their product must be nonzero, so 2a<=the sum of their orders<k. Similarly 2b<k. But then a+b<k, making the two minimizing points have nonzero product despite opposite parity.

In F_p[s,t]/(s,t)^k take instead the least total degree of a nonzero homogeneous part of the representative of degree below k, again assigning k to zero. If the two orders sum to less than k, their lowest parts multiply to a nonzero polynomial since F_p[s,t] is a domain, and this homogeneous term survives the truncation. Otherwise all product terms vanish. The same threshold argument applies verbatim. For n=1 the values 0 and 1 work, since no distinct same-parity pair exists.

Only the criterion for a zero product is needed. The two-variable ring need not have linearly ordered ideals.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
for k in range(1,101):
    assert not any(2*a<k and 2*b<k and a+b>=k
                   for a,b in product(range(k+1),repeat=2))
for p,k in ((2,1),(2,2),(2,3),(3,2),(5,2)):
    def val(x):
        if not x:
            return k
        return sum(x%(p**i)==0 for i in range(1,k+1))
    assert all((x*y%(p**k)==0)==(val(x)+val(y)>=k)
               for x,y in product(range(p**k),repeat=2))
    print(p,k)
```
