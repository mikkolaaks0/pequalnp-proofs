# Square identities on small cubes over the dual numbers

OpenGoat question `0770cbf2e6a5`

The counts are 88 for n=2 and 832 for n=3. In the order 0,1,2,4,8 unit entries the counts are (16,32,32,8,0) and (256,256,208,96,16). For one square the 16 ordered pairs have product multiplicities 8,4,2,2 at 0,t,1,1+t respectively. Equating opposite products gives 8^2+4^2+2^2+2^2=88.

For a reproducible finite count in dimension three write a+bt as a+2b in binary. Visit all 4^8 vertex lists h in lexicographic order. For each pair of bits i<j and each base u with these bits zero, put v=u+2^i, w=u+2^j. Keep the list iff h(u)h(v+2^j)=h(v)h(w) for all six tests, using (a,b)(c,d)=(ac,ad+bc) over F_2. Each other base of a face only exchanges products or their factors. The linked code also counts by pairs of valid layers.

For unit values the ratio along the positive i-edge is unchanged by moving across any other coordinate, by division in a square. The cube on the other coordinates is connected, so that ratio is a constant a_i. Following a path from 0 gives h(u)=c times the product of a_i over set bits, c=h(0). Conversely these products work. The units c,a_i are unique, giving 2^(n+1) choices.

In the second count the two horizontal faces are valid by construction. Each of four edges between corresponding positions in the layers supplies the condition on a vertical face.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from collections import Counter
from itertools import product,combinations
def mul(x,y):
    return (x & y & 1) | (((x & 1)*(y & 2)) ^ ((x & 2)*(y & 1)))
for n in (2,3):
    N=1<<n
    faces=[(u,u^a^b,u^a,u^b) for i,j in combinations(range(n),2)
           for a,b in [(1<<i,1<<j)] for u in range(N) if not u&(a|b)]
    assert len(faces)==(1 if n==2 else 6)
    hist=Counter()
    for h in product(range(4),repeat=N):
        if all(mul(h[p],h[q])==mul(h[r],h[s]) for p,q,r,s in faces):
            hist[sum(x&1 for x in h)] += 1
    print(n, sorted(hist.items()),sum(hist.values()))
    assert sum(hist.values()) == (88 if n==2 else 832)
layers=[h for h in product(range(4),repeat=4) if mul(h[0],h[3])==mul(h[1],h[2])]
edges=[(0,1),(0,2),(1,3),(2,3)]
second=Counter(sum(x&1 for x in a+b) for a,b in product(layers,repeat=2)
               if all(mul(a[i],b[j])==mul(a[j],b[i]) for i,j in edges))
assert len(layers)==88 and second==hist
assert hist=={0:256,1:256,2:208,4:96,8:16}
```
