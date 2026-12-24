# Exact small symmetric zero-diagonal ranks via two quadratic forms

OpenGoat question `4bca1d31f9aa`

Over F_2 the only matrix is J-I. A kernel vector must be constant with value its coordinate sum. This allows all constants for odd n and only zero for even n. Thus the ranks are n-1 and n respectively. The requested lower bound 3 needs odd characteristic: n=3 over F_2 gives 2.

For odd p, any principal triple has determinant 2abc for its three nonzero entries, proving rank at least 3. If rank is 3, quotient F_p^n by the radical of the matrix form. The coordinate images are isotropic and pairwise nonorthogonal. The first two span a hyperbolic plane, so choose coordinates with form 2xy+c z^2, c nonzero, and the first two points the x,y axes. Each further point normalizes to y=1, x=-c z^2/2 with z nonzero. Equal z would give equal points and zero pairing. Thus n<=p+1.

This bound is attained: index by t in F_p and infinity with entries (t-s)^2 between finite points and 1 from infinity to finite points. The rank is at most 3 by expanding in 1,t,t^2 (extend these at infinity by 0,0,1). Likewise index by u in F_p^2 with entries N(u-v) where N(x,y)=x^2-d y^2 for a nonsquare d. Nonzero differences give nonzero norms. Expansion in 1,x,y,N gives rank at most 4. Take principal subsets.

For n=1 through 7 the minima over F_3 are 0,2,3,3,4,4,4 and over F_5 are 0,2,3,3,3,3,4. The first two cases are immediate.

The quotient used above is the vector space modulo the radical of the symmetric bilinear form. Two proportional isotropic vectors have zero pairing, so all projective points in the argument are distinct.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
def rank(A,p):
    A=[row[:] for row in A]
    r=0
    for j in range(len(A)):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:
            continue
        A[k],A[r]=A[r],A[k]
        inv=pow(A[r][j],-1,p)
        for i in range(r+1,len(A)):
            c=inv*A[i][j]
            A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r
for p in (3,5):
    d=next(i for i in range(1,p) if pow(i,(p-1)//2,p)==p-1)
    U=list(product(range(p),repeat=2))
    t=list(range(p))+[None]
    S=[[0 if x==y else 1 if None in (x,y) else (x-y)**2%p for x in t] for y in t]
    T=[[((x-a)**2-d*(y-b)**2)%p for x,y in U] for a,b in U]
    for A,r in [(S,3),(T,4)]:
        assert rank(A,p)==r
        assert all((u==0)==(i==j) for i,row in enumerate(A) for j,u in enumerate(row))
    values=[]
    for n in range(1,8):
        A=S if n<=p+1 else T
        values.append(rank([a[:n] for a in A[:n]],p))
    assert values==[0,2]+[3]*(p-1)+[4]*(6-p)
    print(p,values)
```
