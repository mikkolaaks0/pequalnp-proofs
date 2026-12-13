# Why length three suffices in layout 660

In OpenGoat task `db80e0a09121` the lookup index is 62, counting from zero. The resulting digits give the two readers the parameter pairs ([2,1,1], [2,0,0]) and ([0,1,1], [0,0,0]). Both read the letters in order. The score for colour i is the product of their two scalar outputs at i.

Write `0,1,2` for the unflagged letters and `x,y,z` for their flagged versions. Write `a,b` for the unflagged and flagged blanks. A word with at most one blank must have nonzero score at i exactly when every unflagged letter is i. Reader B sees the same matrices for `a` and `0`, and for `b` and `x`.

## Reduction to full support

[The Lean reduction](../OG/Split/Se983092b088d1bb2c3bba1b4e3f5f137.lean) handles dependence with one vanishing coefficient. It also scales any remaining relation so that row 1 equals row 0 plus row 2. Such rescaling does not change any zero test. A single nonzero coefficient is impossible because the empty word must give three nonzero scores.

The core of the two-row obstruction is a rank calculation. For a pair of equal output rows on one reader, the opposite reader must itself reject the wrong colour. When the relevant colour and blank switches share their input functional, that functional vanishes both after a single unflagged colour and after appending a flagged blank. Testing a third letter then forces a two-by-two array of changes on the first reader to be diagonal with both diagonal entries nonzero. But the blank switch factors that array as an outer product. The exceptional pairs involving row 0 of B are handled directly using the equality of its blank and colour-zero matrices.

## A finite propositional certificate

Run [layout-660.py](layout-660.py) with Python 3.10 or later. It checks the two remaining cases without using a SAT solver during verification. Only the distinction between zero and nonzero is retained. The records use three kinds of constraints.

* `D` followed by a word applies the normalized row relation to the state after that word. Exactly one nonzero entry is impossible.
* `O` followed by a word and a colour applies the score test. A required nonzero product means both factors are nonzero. A zero product rules out both being nonzero together.
* `A` or `B` followed by a prefix, a colon, two alternative letters, a suffix and a colour applies a rank-one change. For example, `A0:1yx2` compares `01x` with `0yx` in row 2 of A.

For the third rule, write d and h for the two blanks of a reader, taking `0,x` for B. The table gives the column and row factors of each difference, up to sign. Different names need not denote different vectors.

| Alternative letters | Column | Row |
| --- | --- | --- |
| d, h | U | V |
| 0, x on A | U | W |
| 1, y | m | V |
| 2, z | n | V |
| 1, d | M | l |
| 2, d | N | r |
| y, h | M | L |
| z, h | N | R |

Indeed, for colour 1 the unflagged update relative to d is M l. The change to the flagged letter is (U + k M) V for some integer k. Subtracting h leaves M (l + k V). Colour 2 works in the same way. On A the entire colour-zero correction to the blank switch lies on its row side, so its column remains U.

For fixed matrices a difference of the form column times row induces a product of two scalars. One depends only on the prefix and row factor, the other only on the suffix, output colour and column factor. If both alternative outputs vanish then at least one scalar vanishes. If exactly one output vanishes then both scalars are nonzero. No constraint is needed when both outputs are nonzero.

| Dependent rows | Variables | Initial clauses | Checked proof steps |
| --- | ---: | ---: | ---: |
| A | 628 | 1,752 | 342 |
| B | 98 | 219 | 50 |

Each proposed clause is verified by assuming its negation and propagating unit clauses until a contradiction is reached. Only then is it added for later steps. The last clause is empty in both cases. Every actual pair of readers would induce a satisfying assignment, so the two contradictions together with the reduction rule out the requested readers. The conclusion concerns this specific layout.
