# Eleven rectangles cannot finish the reflected 474-cell residual

For OpenGoat `0df3ab930b5b`, integer witnesses exist for all 167 specified row sets. The same calculation gives the 97 witnesses for the complementary branch `21ab570604a2` and also removes the restrictions on the height and rows 10, 11, 20 and 21.

## Reduction

In the given 25 by 30 table fix {0,1,5,6,13,23}, {3,13,18} and {8,18,23} with all of their common clear columns. The remaining set E has 474 cells. Legal additional row sets are nonempty, closed, and avoid row 18. Hence they have a common clear column, since with no common column closure would force row 18 into the set.

The reflected prices w in the question sum to 2,938 on E. If eleven legal blocks covered E, counting their weights with repetitions would give a sum at least 2,938. Since 11 × 267 = 2,937, one of these blocks s has weight at least 268. Among 262,930 legal blocks, exactly 2,640 reach the threshold. Of these, 784 have height six. Excluding rows 10, 11 and 20 leaves 264, of which 167 omit row 21 and 97 include it.

For each of the 2,640 choices of s, take the indicated nonnegative integer vector v, extended by zero to the whole grid, and k = 1,000,000. Positive entries lie only in E outside s. Thus f v s = 0 and the right side of the strict inequality is at least 10,000,004. Every legal t satisfies f v t ≤ k. Removing one occurrence of s leaves ten positions whose total price is too small to cover E. In particular repetitions cannot help. This also excludes covers with fewer than eleven nonempty legal blocks by padding.

[Lean checks the weight sum, the nonempty column implication, and the reduction to the conditional prices](../Research/PriceReflectedSW.lean). The finite witness checks use [integer verification](PriceReflectedSW.py) outside Lean and still require formalization.

## Reproduction

Run `python -B PriceReflectedSW.py` with assertions enabled in Python 3.10 or later. Include [RowEight.py](RowEight.py) and [PriceReflectedSW0.xz](PriceReflectedSW0.xz), [PriceReflectedSW1.xz](PriceReflectedSW1.xz), [PriceReflectedSW2.xz](PriceReflectedSW2.xz). Each XZ part stores four byte planes, low byte first. After interleaving and concatenation there are 2,640 records, each with a row mask and the 600 clear cell prices in row-major order as little-endian unsigned 32-bit words. Masks are in increasing order. The decoded SHA-256 is `975ddad590a5a253304f4bdb50f69a5e5b3fdcbfa61cce9c76c4b0eb1f99817c`.

The verifier regenerates the reflected weight table, the full closed family by intersection, and the threshold list. It tests support, total and all 694,135,200 conditional loads exactly. The largest price is 104,632. Even 600 copies fit below 2^31, so independent packed 32-bit sums cannot carry across records, including after addition of the comparison offset.
