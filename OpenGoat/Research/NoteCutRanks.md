# Product ranks and the interleaved four-wire exception

OpenGoat question `18c1443cdfba`

Over a field, arrange rows by (x,y) on X,Y and columns by (u,v) on their complements. Each entry is F[x,u]G[y,v], so up to row and column permutations the matrix is the Kronecker product. Reducing F,G separately to identity blocks with zero padding by invertible operations reduces the product to rank rk(F)rk(G). The block diagonal alternating matrix realizes the tensor product with the f wires first.

For ordinary unsigned flattenings and arbitrary cuts, the answer depends on characteristic. Binary ranks are 1,2 (pair entry 0 or 1). Four wires admit 1,2,4 using zero, one or two disjoint unit pairs across a 12|34 cut. There the odd block is [[a13,a14],[a23,a24]] and the even block is [[1,a34],[a12,Pf A]]. Their determinants are opposite. Thus they are both invertible or both singular. Singleton cuts have rank at most two.

For the interleaved cut 13|24 take a12=a34=a14=a23=1 and a13=a24=0. The odd block is all ones and the even block diag(1,2), giving rank 3 if 2 is nonzero. In characteristic two permutations preserve principal Pfaffians without signs, so every balanced cut reduces to 12|34. Products in 1..8 are therefore 1,2,3,4,6,8 in odd or zero characteristic and 1,2,4,8 in characteristic two. For interval cuts in cyclic order only 1,2,4,8 occur: 14|23 also has block determinants equal up to sign.

The two factors use ordinary tensor order. A convention that changes the signature by signed interchanges before making a cut can change the answer for interleaved indices.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
def rk(a,b,c,d,p):
    return int(any(x%p for x in (a,b,c,d)))+int((a*d-b*c)%p!=0)
for p in (2,3,5):
    sets=[set(),set(),set()]
    for a,b,c,d,e,f in product((0,1),repeat=6):
        w=a*f-b*e+c*d
        for R,(u,v,x,y,z,t) in zip(sets,[(a,f,b,c,d,e),(b,e,a,c,d,f),(c,d,a,b,e,f)]):
            R.add(rk(1,v,u,w,p)+rk(x,y,z,t,p))
    assert sets[0]==sets[2]=={1,2,4}
    assert sets[1]==({1,2,4} if p==2 else {1,2,3,4})
    print(p,sets)
```
