# Counting zeros of a binary hyperbolic form including odd dimension

OpenGoat question `c89e758d14be`

For k>=1 set m=floor(k/2) and Q=sum of x_(2i-1) x_(2i) for i=1,...,m over F_2. On the first 2m coordinates let Z and O count inputs of values zero and one. They sum to 4^m. Their difference is the sum of (-1)^Q, which factors into m copies of 1+1+1-1=2 because each pair uses independent coordinates. Thus Z=(4^m+2^m)/2, giving 2^(2m-1)+2^(m-1) for m>=1. The empty product at m=0 gives Z=1.

For k=2m+1 the last coordinate is free so the count is 2Z=4^m+2^m, including k=1. In both parities this is 2^(k-1)+2^floor((k-1)/2) in dimension k. Hence the given expression for q_max(k)-1 counts exactly these zeros. At k=1,...,6 the counts are 2,3,6,10,20,36.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
counts=[]
for k in range(1,17):
    zero=sum(sum(x[i]*x[i+1] for i in range(0,k-1,2))%2==0
             for x in product((0,1),repeat=k))
    assert zero==2**(k-1)+2**((k-1)//2)
    counts.append(zero)
assert counts[:6]==[2,3,6,10,20,36]
print(counts)
```
