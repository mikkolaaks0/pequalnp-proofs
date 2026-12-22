# The sharp width threshold for six local charge vectors

This strengthens the [six-box reduction](AffinePrice.md) for OpenGoat a3e9959eb240. The sufficient threshold for the local test drops from **38 to 34**. An example at 33 shows that no smaller threshold works if only these six charge vectors are available. The original task also allows eight more vectors and imposes global coverage, so its lower-width cases remain open.

## Statement

Take any six nonempty closed rectangles in the nonincidence table of the affine plane of order five, all containing the distinguished row i. Assume their columns cover the 24 clear cells of that row. Write xₖ for the height, Cₖ for the columns, cₖ for the width, S for the sum of widths and b for the sum of 2250/xₖ. Let qₖ be the sum of the columns in Cₖ with entries 14 on clear cells and −51 on incidences. If **S ≥ 34** there are integers tₖ and a positive integer d such that, for v = ∑ tₖqₖ,

    1820 d² ≤ b d² + 1000 (2 d vᵢ − ‖v‖²).

Extra coefficients in a larger family can simply be zero. There is no assumption of independence, disjointness, fixed boxes or marker cells in this local assertion.

## A homogeneous test

Put Gₖₗ = qₖ · qₗ and let c denote the vector of widths. The entry qₖ(i) is 14cₖ. If a direction t gives Y = ∑ tₖqₖ with U = ‖Y‖² > 0 and

    (1820 − b) U ≤ 1000 Yᵢ²,

scale a rational direction to an integral one, then use v = YᵢY and d = U for that integral direction. This gives the required witness. In particular failure of the local test requires the rational matrix

    (1820 − b) G − 196000 c cᵀ

to be positive semidefinite. A negative real direction would also give a negative rational one by continuity. The converse is unnecessary. [WidthReduction.lean](WidthReduction.lean) checks the scaling argument, the Gram expansion and the large-width inequality.

## Bounds used in the search

The [verifier](../Computations/WidthReduction.py) first checks the incidence formula, all 900 column inner products and the 33 possible height-width pairs by intersection closure. Each box costs at least 75(cₖ+1)/2. For 34 ≤ S ≤ 37 the base cost is at least 1500, so a single excess of 320 or more suffices. For S ≥ 38 take all coefficients 1 and d = 3600, as in the [earlier calculation](AffinePrice.md).

For Q = ∑qₖ let nⱼ be the multiplicity on a clear column and uᵣ its total in direction r. Write mₖᵣ for the number of columns in Cₖ of that direction. There are four clear columns per direction. The identities used throughout are

    ‖Q‖² = 25 S² + 21125 ∑ nⱼ² − 4225 ∑ uᵣ²
    Gₖₗ = 25 cₖ cₗ + 21125 |Cₖ ∩ Cₗ| − 4225 ∑ᵣ mₖᵣ mₗᵣ.

The search sorts the six directional excesses eᵣ = uᵣ − 4, whose sum is S − 24. Within each direction nⱼ − 1 lies between 0 and 5. Its sum of squares is largest when all but at most one entry are at an endpoint, by moving units from smaller positive entries to larger nonfull ones. Also, the sum on any k directions cannot exceed the sum of the six individual maxima over k directions, tabulated from closed boxes. Sorting here is a relabeling of abstract coordinates. Actual directions are restored in the final check.

## Elimination and exact geometric check

1. Test the direction Q using the preceding bounds, then the actual partitions of the four excesses in each direction. For each box test the span of Q and qₖ. With U = ‖Q‖², V = Q · qₖ, W = ‖qₖ‖² and UW > V², the projection gain is 196(S²W − 2ScₖV + Ucₖ²)/(UW − V²). Keep singular pairs and check that the six V values can sum to U. This leaves 24 profiles at S = 34, one at 35 and none at 36 or 37.
2. There is at most one repeated column per direction in these profiles, checked explicitly. Enumerate each box's directional multiplicities and its membership of the repeated columns. The intersections of distinct boxes consist exactly of the shared repeated columns. Check the marginal sums, ordering boxes only within equal shapes. Apply integer Schur complements to Q and every successive subset of the six vectors. A negative pivot, or a zero diagonal with a nonzero off-diagonal entry in its row, excludes the profile. Exactly **3,646** ordered records survive, in four shape multisets at S = 34.
3. Translate the distinguished point to the origin. Two repeated lines in different directions have equations ℓ₀ = 1 and ℓ₁ = 1 with independent linear forms. Use X = ℓ₀ − ℓ₁ and Y = ℓ₀ as coordinates. The two lines become Y = 1 and Y = X + 1, indices 1 and 6. Try every permutation of the other directions and, when needed, all four nonzero offsets for the third repeated column. Within each profile take actual closed rectangles of the required height, directional counts and repeated-line membership. After deleting repeated lines the remaining sets must partition the other clear columns. **No record admits this partition.** The checker includes realizable positive controls with two and three repeated directions.

## Sharpness

At row zero take the following six decimal column masks, with column j at bit j. Use all rows clear on each mask.

    8405330   75571202   151519298   281282762   539103234   518

The widths are 6, 5, 5, 9, 5, 3 and the heights are 8, 10, 10, 6, 10, 12. The boxes cover the distinguished row, and S = 33. Project its coordinate vector onto the span of the six charges. An integer numerator in that basis is

    (5406856, 3663324, 4376456, 8685824, 7186494, 6643322)

with denominator 9789092725. The program checks the six normal equations and the norm. Completing the square now bounds the best possible price even over real coefficients by **2841701281295/1566254836 ≈ 1814.329**, below 1820. This example concerns only the local test.

Run `python -B WidthReduction.py` from the Computations directory with assertions enabled and Python 3.10 or later. The program uses only the standard library, RowEight.py and AffinePrice.py. The finite enumeration is computer-assisted and has not been formalized in Lean.
