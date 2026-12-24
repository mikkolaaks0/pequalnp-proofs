# The four-wire crossing sign and its disappearance modulo two

OpenGoat question `bdc63b91828d`

For any scalar multiple f of the principal Pfaffians of an alternating matrix, the four-index expansion gives f_empty f_1234=f_12 f_34-f_13 f_24+f_14 f_23. Indeed the three matchings have signs +,-,+ and both sides scale quadratically. For X this says 1=-1, impossible if 2 is nonzero.

If 2=0 take the alternating matrix with a_13=a_24=1, all other strict upper entries zero and a_ji=-a_ij. Its empty Pfaffian is 1, its two-element Pfaffians are the specified entries, its full Pfaffian is -1=1, and its odd coordinates vanish. This realizes X.

In cyclic boundary order the nonzero states independently transmit bits between 1 and 3 and between 2 and 4. In general the simultaneous state has a minus sign. Modulo two it has the same weight as the other three. In a tensor contraction each consistent pair of passing bits therefore has exactly its original weight, with inconsistent states zero. Replacing crossings one at a time leaves the contraction unchanged.

The check compares all sixteen boundary states to the alternating matrix with just the two required pairs.

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import combinations
for p in (2,3,5,7):
    vals={():1,(1,3):1,(2,4):1,(1,2,3,4):(-1)%p}
    ok=True
    for m in range(5):
        for S in combinations(range(1,5),m):
            target=int(((1 in S)==(3 in S)) and ((2 in S)==(4 in S)))
            ok &= (vals.get(S,0)==target)
    assert ok==(p==2)
    print(p,ok)
```
