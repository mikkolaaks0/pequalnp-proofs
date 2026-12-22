# The full point-three disjunction

OpenGoat a25d9d7549ed asks about the weighted affine plane of order five, allowing arbitrary symmetries and arbitrary fractional completions. The disjunction holds by an exact computer-assisted argument. This includes bb2fd0d6e21a. No upper bound on the sizes of U or V is needed.

**An example from the earlier task discussion.** Take U = {1,3,7,9,11,14,17,21} and V = {0,3,10,13,19,24}. The best score is 173011729/51936600, below 29561/8580. The vector at zero-based index 46 in [the new data](PricePointAll0.xz) has maximum entry 59115 and net 10014643, both expressed in thousandths. It proves the second alternative even for this example.

## Reduce to closed sets

Pull every row and column back by the inverse of the two permutations in the hypothesis. They preserve the weight table, so clear columns, membership, cardinalities, charges, coverage conditions and finite sums transport bijectively. Transfer costs unchanged and pull back the deficits too. We can work with point 3, fixed set {0,1,5,6,13,23} and base {2,3,5,6}.

Replace U and V by all rows clear on their respective clear columns. These closures contain the old sets, have exactly the same clear columns and retain point 3. This leaves the charge unchanged and can only decrease the reciprocal part of the score. It can only increase the coverage supplied by the initial blocks at nonnegative scale. A certificate for the closures therefore works on the original pair. There is no need to enlarge fixed or base.

For the charge q let D = ∑ q(r)². We have q(3) > 0 from the clear columns of the base, so D > 0. Completing the square gives the maximum q(3)²/D at the rational coefficient t = q(3)/D. The verifier cross-multiplies the score inequality as integers. It retains a pair only when

    5(1/4 + 1/|U| + 1/|V|) + q(3)²/D < 29561/8580.

The [projection and monotonicity lemmas](../Research/PricePointA.lean) justify substitution and comparison of bills under closure.

## The remaining 352 ordered pairs

The [verifier](PricePointAll.py) enumerates closures, including the two endpoints, and groups V by coverage of the twelve outstanding columns. Every permissible partner of U must cover the outstanding columns missed by U. Exactly 352 ordered pairs survive both coverage and the strict test. Of these 350 have |U| ≤ 9. Swapping the two sets preserves the hypotheses, the score and the required cost inequality. There are exactly 176 unordered pairs.

Four earlier tables [A](PricePointA.md), [B](PricePointB.md), [C](PricePointC.md) and [E](PricePointE.md) supply 72 distinct keys. The new data supply precisely the 104 missing keys. The program reruns all four checks and verifies disjointness and inclusion before indexing the complement. [An independent Gram calculation](PointGram.md) gives a sharp result in a smaller branch.

## Why the prices suffice

Use 600 clear cells and 25 row constraints as indices. Let d be 1 for cells and 3 for rows. For a block Y write F(Y) for its rows and the clear cells in its rectangle. Let B(Y) be the sum of prices on F(Y). Divide the stored integers by 1000. All prices are nonnegative and at most 79. Every closed block has bill at most 1000. Every other block has a bill at most that of its closure. The four initial blocks satisfy

    ∑ d(x)p(x) − ∑initial B(Y) ≥ 10012.

Multiply each coverage inequality by its price and sum. The left side after moving initial costs is at least 10012 times the scale. The right side is bounded by 1000 times the sum of completion costs plus 79 times the sum of deficits. Nonclear cells can be added to the deficit sum by nonnegativity. This applies to every length, including zero. [PricePointAll.lean](../Research/PricePointAll.lean) proves the weighted summation step in an ordered commutative ring.

## Reproduction and limits

Run `python -B PricePointAll.py` here with Python 3.10 or later and assertions enabled. Keep RowEight.py, the four earlier scripts and their compressed tables in the same directory. The new 104 vectors are in increasing order of the two sorted integer masks after removing earlier keys. Each vector stores 600 clear cells in row-major order followed by 25 row prices. Decode the XZ file as four byte planes of little-endian unsigned words.

All 176 × 360907 = **63,519,632** bill comparisons pass. The minimum net over the combined data is **10012060** in thousandths. Integer packing is exact because even 625 × 79000 is below 2³¹. The checker uses no numerical optimizer. Lean checks the linked algebraic lemmas. The enumeration, transport and full task have not been kernel-checked together.
