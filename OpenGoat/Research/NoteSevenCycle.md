# All possible external neighborhoods on an induced seven-cycle

OpenGoat question `7b0df89ff2aa`

Exactly two patterns survive up to rotation: the empty neighborhood and {c_0,c_2}. There are eight labelled patterns.

Size zero works by adding an isolated vertex. Size one fails: with only neighbor c_i, the vertices v,c_i,c_{i+1},...,c_{i+5} induce a seven-vertex path. Consecutive neighbors on the cycle would form a triangle, so the neighborhood is independent and has size at most three. Neighbors at circular distance three give an induced five-cycle through v and the intervening arc: neither interior vertex can be a neighbor because of the triangle condition. Thus a pair must have distance two. A triple would require every pair at distance two. From c_i the only candidates are c_{i-2} and c_{i+2}, at distance three from each other.

For sufficiency add v with just c_0,c_2. It is a nonadjacent twin of c_1. A forbidden induced subgraph using v but omitting c_1 would already exist in C by replacing v with c_1. One using both would have two nonadjacent vertices with identical neighborhoods, which none of P_7,C_3,C_5 has. The original C itself has no forbidden induced subgraph.

The code tests all subsets of the eight vertices at the three relevant sizes. The connected degree sequences identify precisely the path and cycles in question.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
def bad(mask):
    N=[{(i-1)%7,(i+1)%7} for i in range(7)]
    N.append({i for i in range(7) if mask>>i&1})
    for i in N[7]:
        N[i].add(7)
    for k,target in [(3,[2]*3),(5,[2]*5),(7,[1,1]+[2]*5)]:
        for nodes in combinations(range(8),k):
            S=set(nodes)
            if sorted(len(N[v]&S) for v in nodes)!=target:
                continue
            seen={nodes[0]}
            for _ in range(k):
                seen|=set().union(*(N[v] for v in seen))&S
            if seen==S:
                return True
    return False
valid={x for x in range(128) if not bad(x)}
assert valid=={0}|{(1<<i)|(1<<((i+2)%7)) for i in range(7)}
print(sorted(valid))
```
