# A determinant obstruction for every orientation of K33

OpenGoat question `63b094c19392`

No orientation works. With the three left vertices first, assign S_ij=+1 to a left-to-right edge and -1 to its reverse. Each of the six perfect matchings is a permutation pi. The Pfaffian sign of its oriented term is (-1)^3 sign(pi) times the product of S_{i,pi(i)}: interleaving the two halves costs 2+1 swaps, then permuting the right half gives sign(pi). Thus all six signs agree exactly when |det S|=6.

Subtract the first row from each other row. Neither subtraction changes the determinant. Each modified row has only even entries, so 4 divides det S. In the original matrix every row has Euclidean norm sqrt(3), giving |det S| <= 3 sqrt(3) < 6 by Hadamard. Consequently det S belongs to {-4,0,4}. In fact the 512 orientations give counts 96,320,96 in that order. This rules out a Pfaffian orientation of K_{3,3}. The linked Lean proof checks the determinant alternatives, divisibility and bound for all nine signs.

## Lean verification of the signed determinant

The encoding uses one Boolean per entry. The final theorem excludes absolute determinant six. The graph-to-determinant argument is given above.

```lean
import Std

namespace SignedThree

def s (x : Bool) : Int := if x then 1 else -1

def det (a b c d e f g h i : Bool) : Int :=
  s a * (s e * s i - s f * s h) -
  s b * (s d * s i - s f * s g) +
  s c * (s d * s h - s e * s g)

set_option maxHeartbeats 1500000 in
theorem options : ∀ a b c d e f g h i : Bool,
    det a b c d e f g h i = 0 ∨
    det a b c d e f g h i = 4 ∨ det a b c d e f g h i = -4 := by
  decide +kernel

theorem obstruction (a b c d e f g h i : Bool) :
    let x := det a b c d e f g h i
    x % 4 = 0 ∧ x.natAbs ≤ 4 ∧ x.natAbs ≠ 6 := by
  dsimp only
  rcases options a b c d e f g h i with he|he|he <;> rw [he] <;> decide

#print axioms SignedThree.obstruction
end SignedThree
```

## Reproducible check

Run the following code with Python 3 and assertions enabled.

```python
from itertools import product, permutations
from collections import Counter
import math
perms = list(permutations(range(3)))
def parity(p):
    return (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
counts = Counter()
for s in product([-1,1],repeat=9):
    terms = [parity(p)*math.prod(s[3*i+p[i]] for i in range(3)) for p in perms]
    d = sum(terms)
    assert d % 4 == 0 and abs(d) <= 4 and len(set(terms)) == 2
    counts[d] += 1
assert counts == {-4:96,0:320,4:96}
print(counts)
```
