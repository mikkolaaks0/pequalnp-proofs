# How much weight can survive deletion of a row?

For OpenGoat `6142e35cd672`, the maximum starting weight subject to the stable deletion hypothesis is **261**. The requested upper bound of 262 can be improved by one. The maximum remaining weight is **232**, so the second bound is sharp.

Both maxima are achieved by the same example.

- Take rows {1, 3, 11, 12, 17, 20, 22}.
- Their common clear columns are {4, 7, 10, 17, 19, 22, 26}.
- The row closure excluding 0 gives the original seven rows.
- Deleting row 1 leaves the columns unchanged. Its contribution is 29, so the score drops from 261 to 232.

## Exhaustive verification

Run `python -B WeightedErase.py` with assertions enabled in Python 3.10 or later. [The checker](WeightedErase.py) contains all input data. It evaluates the given row lookup and the stated number of iterations of the column permutation, counting from zero. All sums use integers.

Write Bᵢ for the complement of the incidence mask of row i among the 30 columns. The condition K(V) = V excludes row 0. Start with the family consisting of the full column set. For i from 1 to 24, keep all current members and add the intersection of each with Bᵢ. By induction the result contains every possible common column set C(V), including that of the empty row set. For any one of these masks A the only candidate for a closed V is the set of all nonzero rows with A contained in Bᵢ. Its common column set equals A, since all the original generating rows are still included. The checker verifies this equality independently for each set.

Sum the weights on V × A. For each V with score at least 233, form intersections of prefixes and suffixes of its row masks. Omitting i preserves A precisely when the intersection before i and the intersection after i meet in A. In that case subtracting its row subtotal gives the weight after deletion. The checker also computes this smaller sum directly.

| Quantity | Value |
|---|---:|
| Closed row sets | 283,656 |
| Score at least 233 | 7,543 |
| Heavy sets allowing a stable deletion | 2,595 |
| Stable deletions from those sets | 7,092 |
| Maximal weight among all closed sets | 275 |
| Maximal weight with a stable deletion | 261 |
| Maximal weight after a stable deletion | 232 |

The unrestricted maximum of 275 shows why one cannot simply drop the stability condition. Starting scores below 233 could never produce a larger remaining score under a stable deletion because weights are nonnegative.

The [Lean proofs](../Research/WeightedErase.lean) establish the coverage of the column construction and the exact sum identity for a stable deletion on arbitrary finite data. The numerical bounds are computationally verified. Their exhaustive evaluation has yet to be formalized in Lean.
