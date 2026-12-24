# Matchings and adjacency determinants in characteristic two

OpenGoat question `e51b2f8ad676`

Let A be alternating over a commutative ring with 2=0. It is symmetric with zero diagonal. Each sign in the perfect-matching expansion of Pf(A) equals 1, giving exactly the hafnian. The polynomial identity det(A)=Pf(A)^2 then yields the square of this unsigned sum. Alternatively pair every determinant permutation with its inverse: symmetry makes their monomials equal and the two cancel unless the permutation is an involution. Fixed points contribute zero. Each remaining involution is a perfect matching contributing the square of its edge product. These squares sum to the square of the sum in characteristic two.

For any finite loopless undirected graph use its adjacency matrix over F_2. The hafnian counts perfect matchings modulo 2, and x^2=x in this field, so det Adj(G) is their parity. For odd order there is no fixed-point-free involution, so both sides are zero. The empty graph has value one. Edge multiplicities can also be reduced modulo two. For K_4 the three pairings are 12|34, 13|24, 14|23. Over the integers J-I has eigenvalues 3,-1,-1,-1 and determinant -3, giving parity one.

The check compares an independent recursive matching count with binary elimination for every labelled simple graph of order at most six.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
def pm(v, rows):
    if not v:
        return 1
    i=v[0]
    return sum(pm(v[1:j]+v[j+1:],rows) for j in range(1,len(v))
               if (rows[i]>>v[j])&1)
def nonsingular(rows):
    piv={}
    for x in rows:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if not x:
            return False
        piv[x.bit_length()] = x
    return True
for n in range(7):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        rows=[0]*n
        for bit,(i,j) in enumerate(edges):
            if (mask>>bit)&1:
                rows[i] |= 1<<j
                rows[j] |= 1<<i
        count=pm(tuple(range(n)),rows)
        assert count%2==nonsingular(rows)
    if n==4:
        assert count==3
    print(n,1<<len(edges))
```
