# Preserving matching signs under bicontraction

OpenGoat question `f257e378afae`

Keep parallel edges distinct on contraction and discard loops. The edge uw, if present, cannot occur because v must match u or w. Every perfect matching uses either uv and wx, or vw and ux. Replace these by zx at the contracted vertex z, remembering the original endpoint of that edge. The inverse choice is forced and the remaining matching is unchanged.

Order the vertices as u,v,w,R and after contraction as z,R. A switch at a vertex reverses every incident direction and multiplies every matching term by -1, so switches at u and w normalize u->v->w. Give zx the sign of its original edge from u or w toward x, leaving outside signs unchanged. Write the contracted pair list as (z,x),M. Its lift has list (u,v),(w,x),M or (v,w),(u,x),M. The first inserts two initial indices. The second also cycles the first three indices, an even permutation. Thus both permutation signs agree with the contracted one, and so do the edge products. This proves descent. Conversely copy the contracted signs back, add u->v->w, and orient unused edges arbitrarily. The same calculation proves ascent.

If parallels are merged, replicate the sign on lifting. In descent usable parallels must agree by swapping just that edge. A simple-graph contraction therefore preserves existence, though its matching map can lose injectivity. Subdividing an edge by two vertices is reversed by one bicontraction, so iteration preserves Pfaffian orientability under even subdivision.

The integer labels of u,v,w are 0,1,2. Contracted z is placed before every remaining label. The check covers all external lists up to seven further vertices.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations
def sign(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
for m in (1,3,5,7):
    n=0
    for p in permutations(range(3,3+m)):
        assert sign((0,)+p)==sign((0,1,2)+p)==sign((1,2,0)+p)
        n+=1
    print(m,n)
```
