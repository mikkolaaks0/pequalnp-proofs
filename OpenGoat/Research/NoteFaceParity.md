# Cycle parity with the correction for disconnected interiors

OpenGoat question `c3b6b2843e07`

For a connected plane graph the formula holds. For an arbitrary plane graph it needs a correction. Count clockwise edge occurrences along face boundaries with the face on the right, including both traversals of a bridge. For a simple cycle C let H contain C and everything in its closed disk. Write v for the number of strictly interior vertices, e for edges of H outside C, f for faces inside C, and h for components of H disjoint from C. Euler gives (|C|+v)-(|C|+e)+(f+1)=1+(1+h), so f=1+h-v+e. Summing the odd clockwise counts over these f faces counts each interior edge exactly once and each clockwise C edge once. Hence cw(C)+e ≡ f, or cw(C) ≡ 1+v+h mod 2.

For connected G, each interior vertex has a path to C inside the disk, so h=0. If deleting C leaves a perfect matching, planar separation pairs the interior vertices internally, hence v is even and C is oddly oriented.

Without connectedness take an outer square with two clockwise edges and a disjoint single edge drawn inside it. The bounded face has clockwise count 2+1=3. Removing the square leaves a perfect matching, yet v=2 and cw(C)=2. This also explains why the connectedness condition matters for the corollary.

The four tests use a square, a square split by a diagonal, a pendant edge in a square, and a detached edge in a square. The last example uses two boundary walks of one face.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product
def inspect(boundaries, v, h):
    edges=sorted({tuple(sorted(e)) for f in boundaries for e in f})
    valid=0
    square=[(0,1),(1,2),(2,3),(3,0)]
    for bits in product((False,True),repeat=len(edges)):
        oriented={e if bit else e[::-1] for bit,e in zip(bits,edges)}
        if not all(sum(e in oriented for e in face)%2 for face in boundaries):
            continue
        cw=sum(e in oriented for e in square)
        assert cw%2==(1+v+h)%2
        valid+=1
    assert valid
    return valid
C=[(0,1),(1,2),(2,3),(3,0)]
print(inspect([C],0,0))
print(inspect([[(0,1),(1,2),(2,0)],[(0,2),(2,3),(3,0)]],0,0))
print(inspect([C+[(0,4),(4,0)]],1,0))
print(inspect([C+[(4,5),(5,4)]],2,1))
```
