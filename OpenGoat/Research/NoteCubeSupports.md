# Classification of square-admissible supports through dimension four

OpenGoat question `21e0c05615bc`

Over a field, a diagonal product is nonzero exactly when both endpoints are in S. Thus neither diagonal is full or both are full, giving precisely the stated face types. Conversely the indicator of S works.

In any dimension, two vertices at distance two in S force their whole square. Within an edge-connected component every edge direction propagates across any adjacent edge by this rule. Hence every used direction is available at every vertex, so the component is a subcube. Different components have distance at least three. Conversely such unions obey the rule.

For n=3 there are 32 labelled sets in 6 orbits. For n=4 there are 202 in 10 orbits. Representatives in hex with orbit size after / (vertex i is the n-bit vector for i, mask bit i records membership):
n=3 00/1 01/8 03/12 0f/6 18/4 ff/1
n=4 0000/1 0001/16 0003/32 000f/24 0018/32 00ff/8 0180/8 0181/64 03c0/16 ffff/1.

Besides single subcubes and the empty set, dimension 3 permits only an antipodal pair. In dimension 4 three components are impossible: translate a representative to zero, then any two others have weight at least three and differ in at most two places. Two components must be points at distance 3 or 4, a point opposite an edge on its three fixed bits, or two parallel edges opposite on all three fixed bits.

The orbit calculation uses all coordinate permutations and translations. These give 48 and 384 transformations, respectively. All labelled supports are checked before quotienting.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations, combinations
from collections import Counter
def census(n):
    N=1<<n
    faces=[]
    for i,j in combinations(range(n),2):
        a,b=1<<i,1<<j
        for u in range(N):
            if not u&(a|b):
                faces.append(((1<<u)|(1<<(u+a+b)),(1<<(u+a))|(1<<(u+b))))
    def ok(s):
        return all(((s&a)==a)==((s&b)==b) for a,b in faces)
    eligible={s for s in range(1<<N) if ok(s)}
    print('labelled',len(eligible),sorted(Counter(s.bit_count() for s in eligible).items()))
    transforms=[]
    for perm in permutations(range(n)):
        base=[sum(((x>>i)&1)<<p for i,p in enumerate(perm)) for x in range(N)]
        for t in range(N):
            transforms.append([1<<(y^t) for y in base])
    census=[]
    while eligible:
        a=min(eligible)
        support=[i for i in range(N) if a>>i&1]
        images={sum(f[i] for i in support) for f in transforms}
        assert images<=eligible and min(images)==a
        eligible-=images
        census.append((format(a,'0%dx'%(N//4)),len(images)))
    return census
for n in (3,4):
    reps=census(n)
    assert (len(reps),sum(y for x,y in reps))==((6,32) if n==3 else (10,202))
    print(n,reps)
```
