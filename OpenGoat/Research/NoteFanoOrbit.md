# A cyclic count of Heawood matchings and their common sign

OpenGoat question `84f8829269a0`

Use lines as rows. The six ordered nonzero differences of D={0,1,3} run once through the nonzero residues mod 7. Distinct lines therefore intersect once, and FF^T=2I+J (also for the transpose convention). The all-ones vector gives eigenvalue 9, its complement eigenvalue 2 six times. Hence det(F)^2=9 times 2^6=576.

A matching picks j+d_j for every line j, with d_j in D. The counts (a,b,c) of 0,1,3 sum to 7, with b+3c divisible by 7 since the selected points permute all residues. Besides the three constant cases the only triples are (2,4,1),(4,1,2),(1,2,4). The relabeling j -> 2j on lines and x -> 2x+1 on points cycles the displacements by d -> 2d+1, so it suffices to handle (2,4,1). Translate the sole 3 to index 0. Then d_2=0 to avoid point 3, and d_1=0 to avoid point 2. The forced word 3001111 works. It has seven translates, so per(F)=3+3 times 7=24.

All 24 determinant terms must have the same sign since |det F|=24. Orienting all edges from lines to points is Pfaffian by the bipartite block identity. The connected simple graph has girth at least six by unique intersections, yet 21 edges exceed the planar bound 3(14-2)/2=18.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
from collections import Counter
D=(0,1,3)
F=[[int((x-j)%7 in D) for x in range(7)] for j in range(7)]
assert all(sum(a*b for a,b in zip(F[i],F[j]))==1+2*(i==j)
           for i in range(7) for j in range(7))
orbits=Counter()
signs=Counter()
for word in product(D,repeat=7):
    points=[(i+d)%7 for i,d in enumerate(word)]
    if len(set(points))!=7:
        continue
    orbits[min(word[i:]+word[:i] for i in range(7))]+=1
    signs[(-1)**sum(x>y for i,x in enumerate(points) for y in points[i+1:])]+=1
assert sorted(orbits.values())==[1,1,1,7,7,7]
assert signs=={1:24}
print(sorted(orbits.values()),signs)
```
