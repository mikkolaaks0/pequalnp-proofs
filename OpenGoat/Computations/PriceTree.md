# Two positions suffice and one is impossible

Computational solution of OpenGoat 7796c4b83fae. After the given A, B and x with rows {1,4,11,15}, the strict inequality alone always holds at one of the first **two** positions. Set g identically zero. This uses all 360,905 maximal nonempty rectangles without any further exclusion.

## Strategy

Use the allowed tests in this fixed order. The first 600 are the clear cells in row-major order with quota one. Next come 25 row tests and 30 column tests with quota three. Let D be the vector of deficits after the current prefix, truncated below at zero. For nonnegative integer prices p use the list with these 655 entries, attaching price pⱼ to test j. At the prefix its value is F = D · p. Appending a rectangle r reduces it by the sum L(r) of its prices on tests still deficient. The strict alternative of the task is equivalent to n L(r) < F. This follows by adding n times the new value to both sides.

At the empty prefix use the stored root vector, with value **11020564827**. In the first position n = 11. Exactly 3,847 rectangles fail the strict test. If the prefix consists of one of these rectangles, use its corresponding vector from the table. Set every unused price list to empty. At this second position n = 10. Every one of these vectors has value at least **10000001** and loss at most 1,000,000 on any possible next rectangle. This includes repetitions of the first rectangle. No ordering of the suffix is assumed.

[PriceTree.lean](../Research/PriceTree.lean) checks the identity for truncated deficits and the two-position strategy given the bounds. Use the first alternative of the requested disjunction, with the six or seven remaining elements as the suffix.

## Why depth one cannot work

A fractional cover of the initial deficits has total weight at most **10.389473700**. The upper witness is a list of 435 maximal rectangles, each assigned an integer weight in billionths. For any proposed first list, multiply the covering inequalities by its nonnegative prices on deficient tests and sum. Repeated entries in a list simply add their prices. If F > 0 some rectangle r has L(r) ≥ F/10.389473700 > F/11. When F = 0 the strict alternative fails automatically.

For eight copies of such an r no later rectangle improves on the first, even with an arbitrary tie breaker. This rules out a strategy that always chooses the empty prefix. As a cross-check a separate dual price vector has value 10.389473259 and bills at most one. These two witnesses bracket the fractional optimum within 0.000000441. Neither vector needs to be optimal for the proof.

## Reproduce

Run `python -B PriceTree.py` in this directory with assertions enabled in Python 3.10 or later. [The verifier](PriceTree.py) reconstructs the maximal rectangles from [the incidence table](RowEight.py) and checks **1388401535** second-level comparisons with integer arithmetic. It also checks the 435-term fractional cover, the dual vector and the root split. The optimizer is unnecessary for verification.

Each XZ part stores four byte planes of little-endian unsigned words. Restore the planes before concatenating parts. The first 655 words are the dual vector in billionths. The next 655 are the root strategy. The following 1,310 words hold the 435 row-mask and weight pairs followed by zero padding. Remaining rows have width 655 and are indexed by increasing exceptional row mask. Each second-stage price is zero on satisfied tests, so adding prices over the whole rectangle gives its exact loss. All lane sums are below 2³¹ before adding the bias. The finite bounds are independently reproducible in Python. A full Lean formalization remains open.
