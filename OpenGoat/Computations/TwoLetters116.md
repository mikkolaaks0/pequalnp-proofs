# Why two letters suffice

[The checked theorem](TwoLetters116.lean) is `ShortWords.optimal_uniform`. It applies to the 116 entries of `ShortWords.layouts`. Each entry specifies how two forward readers may change their integer transition matrices. Each reader has two state coordinates. There is a bilinear score for each of three target colours.

A word may contain at most one blank. A target should score nonzero exactly when every letter is deleted or bears that target colour. Thus a kept blank makes all scores zero. The empty word makes all three scores nonzero.

## What the bound says

Fix a length bound $n$. Ask whether **every** listed layout fails to admit readers that are correct on **all** permitted words of length at most $n$. The answer is yes exactly when $n\ge 2$.

The failing word can depend on the layout, the two readers, their initial states and the scores. The result gives no single word that defeats all choices. The words of length at most two form a small test set. There are eight letters, including the two forms of the blank. Of the 64 pairs, four contain two blanks. Counting the empty word as well gives $1+8+60=69$ permitted words.

## How to pass every shorter test

Take any of the thirteen layouts in `ShortWords.remaining`. Both readers start at $(1,1)$. Write $e_0,e_1$ for the standard basis vectors. Assign the three colours to the following coordinate pairs.

| Colour | Left index | Right index |
| --- | --- | --- |
| 0 | 0 | 0 |
| 1 | 0 | 1 |
| 2 | 1 | 0 |

For a kept colour each reader sends $v$ to $v_0 e_i$ using its own index $i$. The kept blank sends every vector to zero. Deletion adds $v_0(1,1)$ to the output of the kept transition. Each change uses a single outer product, and the extra scalar coefficients in the layout rules can all be zero.

The score for a colour is the product of the two indicated coordinates. A kept colour therefore lights up just its own score. A kept blank lights up none, and a deleted letter or the empty word lights up all three. This proves `first_level` and supplies the lower bound. On this example, keeping colour 0 and then colour 1 incorrectly gives a nonzero score for colour 1.

## How the proof rules out the next level

A colour with zero update terms on one side acts like the kept blank on that side. The digits of a code specify the numbers of terms on both sides, beginning at the units digit for colour 0.

| Layouts | Configuration | Main Lean argument |
| ---: | --- | --- |
| 52 | Two colours agree with the blank on the same side | `Plane.separate` |
| 21 | Two colours agree with the blank on opposite sides, with the third mixed | `opposite` |
| 30 | One colour agrees with the blank on one side, with the other two mixed | `impossible` and `noGap` |
| 13 | Each colour has one update term on each side | `allMixed` and `sharedKernel` |

For example, consider the first row and suppose the two colours agree with the blank on the right. Repeating either colour gives the same right state. The two scores at this state distinguish the two left states, so their common kernel on the left is zero. Appending a kept blank to either colour must give two zero scores with that same right state. This forces the resulting left state to be zero in both cases. Changing that final blank to a deleted blank adds a matrix of rank at most one, so both new left states lie on a common line. The right states still agree. Bilinear scores cannot now distinguish the two colours as required.

The other rows use the same short test set. The file verifies the whole catalogue and also gives the unrestricted-length conclusion, `layout_case`, at every valid index.
