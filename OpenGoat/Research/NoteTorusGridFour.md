# The four Pfaffians of the four by four torus

OpenGoat question `365b20b24b2d`

Order vertices 4r+c with r,c=0,...,3. Set skew entries to +1 from each vertex to its right neighbor and (-1)^c to its downward neighbor, including wraps, and use the negatives in reverse. Each square has an odd clockwise count because its vertical signs differ and its horizontal signs agree. Twist the horizontal and vertical wraps respectively by (-1)^α and (-1)^β.

For a reproducible finite proof group matchings by (h,v), the parities of their horizontal and vertical wrap counts. Recursively pair the first remaining vertex with each neighboring vertex at zero-based position j in the sorted remaining list. Remove the pair, update the two parities and multiply the running sign by (-1)^(j+1) times that skew entry. This is first-row Pfaffian expansion and visits each matching once. Starting with +1, the (positive,negative) counts at 00,10,01,11 are (136,0),(0,64),(0,64),(0,8).

Thus Pf(A_αβ)=136-64(-1)^α-64(-1)^β-8(-1)^(α+β), giving 0,144,144,256 in the same order. The coefficient pattern (-,+,+,+) has half character sum +1 at parity 00 and -1 elsewhere. It cancels the base sign of every matching. Therefore #PM=(-Pf00+Pf10+Pf01+Pf11)/2=272. The minus belongs to 00 by the sign calculation even though that Pfaffian is zero.

The first computation retains unsigned counts and matching signs separately across the four parity classes. The second evaluates each twisted Pfaffian without storing the parity classes.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from collections import Counter
edges={}
for i in range(16):
    r,c=divmod(i,4)
    for j,w,x,y in [(4*r+(c+1)%4,1,int(c==3),0),
                    (((r+1)%4)*4+c,(-1)**c,0,int(r==3))]:
        assert (i,j) not in edges
        edges[i,j]=(w,x,y)
        edges[j,i]=(-w,x,y)
terms=Counter()
def visit(T,h=0,v=0,s=1):
    if not T:
        terms[h,v,s]+=1
        return
    for j in range(1,len(T)):
        if (T[0],T[j]) in edges:
            w,a,b=edges[T[0],T[j]]
            visit(T[1:j]+T[j+1:],h^a,v^b,s*w*(-1)**(j+1))
visit(tuple(range(16)))
print(terms)
pf=[sum(n*s*(-1)**(a*h+b*v) for (h,v,s),n in terms.items()) for a,b in [(0,0),(1,0),(0,1),(1,1)]]
print(pf,sum(terms.values()))
assert terms=={(0,0,1):136,(1,0,-1):64,(0,1,-1):64,(1,1,-1):8}
assert pf==[0,144,144,256]
assert -pf[0]+sum(pf[1:])==2*sum(terms.values())==544
# Expand each twisted skew matrix separately.
from functools import lru_cache
for (a,b),expected in zip([(0,0),(1,0),(0,1),(1,1)],pf):
    @lru_cache(None)
    def expand(T):
        if not T:
            return 1
        total=0
        for j in range(1,len(T)):
            w,x,y=edges.get((T[0],T[j]),(0,0,0))
            if w:
                total+=w*(-1)**(j+1+a*x+b*y)*expand(T[1:j]+T[j+1:])
        return total
    assert expand(tuple(range(16)))==expected
```
