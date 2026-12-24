# An eleven-block obstruction for 451 weighted cells

For OpenGoat `5498734833e4`, the support of the given weights **cannot be covered by eleven clear rectangles**. The first entry need not contain point 3. This also proves the computational claim for parent `04fdade6a4f7`. The two stages below are necessary for the supplied certificate. Four cases in the second stage use the exclusions proved in the first.

## Geometry

The [integer checker](PricePivotHQ.py) decodes the four-bit weights in row-major order. It verifies that the positive cells are exactly the 451 clear cells outside row 0 and outside the three blocks with row masks corresponding to {0,1,5,6,13,23}, {0,4,14,15,17,18} and {0,2,7,16,19,21}. Each block takes all columns clear on its rows. In particular this rules out the mask pair **(442385, 2687109)** in the seven-pair question `2c96979caf42`. The other six pairs are outside this calculation.

A rectangle can be restricted to rows 1 through 24 because none of the required cells lies on row 0. Enlarge it to all common clear columns and then to all nonzero rows clear on those columns. No column is lost and the resulting set is closed relative to the nonzero rows. Replace an empty rectangle with any nonempty one if needed. Overlap and repetition are allowed.

## Two stages

The 451 weights sum to 3,070. Overlaps can only increase the sum of the weights of covering blocks. Since 11 × 279 = 3,069, some block in any cover has score at least 280. Intersecting the clear-column sets of rows 1 through 24 yields 283,654 nonempty relative closures with nonempty column sets. Exactly 2,032 have score at least 280. The maximum is 313.

1. For 2,028 of these pivots, take the indicated prices on the positive cells outside that pivot. Their sum exceeds 10,000,000. Every one of the 360,905 full maximal rectangles has load at most 1,000,000. Every clear rectangle is contained in a full maximal one. Thus removing an occurrence of any of these pivots leaves a set which the remaining ten positions cannot cover. This excludes all 2,028 pivots from **every** position, even when a different block has maximum score.
2. The remaining four pivots have row masks 2434, 304134, 1081920 and 12683268. For each of them we verify the same price inequality against all 281,626 relative closures left after step 1. This still includes the four pivots themselves, so the reasoning is independent of their order and allows repeated blocks. None of the four can occur in a cover.

The averaging argument requires at least one of the 2,032 pivots. Both stages together rule out all of them.

| Exact integer verification | Count |
|---|---:|
| Comparisons in step 1 | 731,915,340 |
| Comparisons in step 2 | 1,126,504 |
| Total comparisons | 733,041,844 |
| Minimum sum over residual cells | 10,000,003 |
| Maximum coordinate | 91,740 |

## Reproduce

Run `python -B PricePivotHQ.py` under Python 3.10+ with assertions enabled. Keep [RowEight.py](RowEight.py) and [PricePivotHQ0.xz](PricePivotHQ0.xz), [PricePivotHQ1.xz](PricePivotHQ1.xz) in the same folder. No numerical solver is required.

Records are ordered by increasing pivot row mask. Each contains 655 little-endian 32-bit words. The first 600 are the clear cells in row-major order, the last 55 are zeros. Each XZ part stores the four byte planes in increasing significance. SHA-256 of decoded records is `667c20f872b67cdce4ae5ca9c653570f6f249840705412b31da258c1407bb60e`. The second-stage records have zero-based indices 5, 300, 543 and 1386. Both stages pack their own subsets of records separately.

The [Lean comparison proof](../Research/PriceColumnLanes.lean) checks the general arithmetic of the packed comparison, including the bias and high-bit masks. The [cover lemmas](../Research/PriceResidualEL.lean) handle averaging, closure and removal. The finite enumeration, decoding and data-dependent tests here are in Python and remain to be formalized.
