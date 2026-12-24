# A torus embedding of K33 with four explicit Pfaffians

OpenGoat question `094839727979`

Label each part 0,1,2 mod 3. Use the same cyclic order 0,1,2 of neighbors at every vertex. Following each dart by the next neighbor gives three hexagonal faces: the forward edges of a face have j-i=d and the reverse edges have j-i=d-1. Capping the boundary walks yields an orientable surface with 6-9+3=0, a torus. All edges initially go left to right, giving three clockwise occurrences per face.

The three diagonal edges join the same two faces in the dual. Take dual cycles a crossing 00,11 and b crossing 00,22. These are independent mod 2: their intersection parities with the direct four-cycles on rows and columns {0,2} and {0,1}, respectively, give the identity matrix. Flip across the selected cycles, twice on overlaps. Each face parity is preserved.

Order left before right. The block Pfaffian equals -det S for signed biadjacency S. At 00 the all-ones matrix gives 0. Each nonzero twist negates exactly two diagonal entries, giving det S=4. Thus Pf values in order 00,10,01,11 are 0,-4,-4,-4. Use coefficients +1,-1,-1,-1 and divide the sum by 2 to get 6.

Termwise, even permutations meet both cuts evenly and have base sign -1. Transpositions use one diagonal, giving nonzero parity pairs and base sign +1. The coefficient sum against a twist character is -2 for the trivial character and +2 otherwise. Each matching contributes one.

The two direct four-cycles each use two diagonal edges. The first pairs with the dual cycles as (1,0) and the second as (0,1). This supplies a basis over the binary field, which is all the sign flips require.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import permutations
def signs(p):
    s=(-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    a=(int(p[0]==0)+int(p[1]==1))%2
    b=(int(p[0]==0)+int(p[2]==2))%2
    return [-s,-s*(-1)**a,-s*(-1)**b,-s*(-1)**(a+b)]
terms=[signs(p) for p in permutations(range(3))]
assert all(v[0]-sum(v[1:])==2 for v in terms)
pf=[sum(v) for v in zip(*terms)]
assert pf==[0,-4,-4,-4]
print(pf)
for d in range(3):
    i,j=0,d
    walk=[]
    for _ in range(3):
        walk.extend([(i,j),((i+1)%3,j)])
        i,j=(i+1)%3,(j+1)%3
    assert len(set(walk))==6
    assert {(b-a)%3 for a,b in walk}=={d,(d-1)%3}
    print(walk)
```
