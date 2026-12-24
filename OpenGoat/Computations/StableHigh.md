# A gap after a weight-253 pivot

Every one of the **39** possible pivots P leaves positive cells that cannot be covered by ten additional sets of weight at most 262. Repeated sets are allowed, and the extra lower bound on the number of sets of weight at least 234 is unnecessary. Thus this implies the statement in OpenGoat `1ebe6732b855`.

All numerical tests are reproducible by running `python -B StableHigh.py` under Python 3.10 or later with assertions enabled. Use [the checker](StableHigh.py), [integer data](StableHigh.json) and [the input table](WeightedErase.py). The checker uses only the standard library. No optimizer or floating point calculation is needed to verify the result.

Together with [the 37 pivots of weight 252](StableCover.md), these 39 cases prove the computational claim for parent `6e952da3f05f`. The hypotheses there say the integer weight is at most 253 and is not at most 251, leaving exactly these two possible values. The weights, cap and ten-set bound agree in both checks. The two sets of pivots are disjoint.

## Why non-closed sets are covered

For V omitting row 0, let K(V) consist of all nonzero rows clear on C(V). Then V is contained in K(V) and C(K(V)) = C(V). Nonnegative weights give g(V) ≤ g(K(V)). If V is a proper subset, choose a row i in K(V) outside V. Removing i from K(V) leaves all common columns unchanged, by containment between V and K(V).

Apply the [stable deletion result](WeightedErase.md) whenever g(K(V)) ≥ 233. In the proper subset case it gives g(K(V)) ≤ 262 and g(V) ≤ g(K(V) without i) ≤ 232. The statements also follow if g(K(V)) is smaller. Consequently every V of weight at least 233 is closed. Every V of weight at most 262 has a closed extension of weight at most 262. The checker verifies the deletion estimates again on the input table, independently of the earlier run.

In particular P is closed. Extending each candidate rectangle separately cannot lose covered cells and respects the cap. If several extensions coincide, counting them separately remains safe.

## Integer proof of a missed cell

Let E be the positive cells outside the box P × C(P). For each pivot the integer data specify a nonnegative function p supported on E. Its sum on E is at least **10,000,036**. For every closed set W omitting 0 with g(W) ≤ 262, the sum on W × C(W) is at most **999,987**. Ten such rectangles, even counting overlaps, cannot cover E since ten times one million is smaller than the minimum price. Only the existence of these price functions matters. They can differ from the original table defining g.

| Verification | Count |
|---|---:|
| Closed row sets omitting 0 | 283,656 |
| Stable deletions with starting weight at least 233 | 7,092 |
| Closed sets of weight above 262 | 54 |
| Closed sets to test per pivot | 283,602 |
| Pivots of exact weight 253 | 39 |
| Individual price comparisons | 11,060,478 |

Each record in the JSON file is a triple of the row mask, the column mask and the list of 441 integer prices. Bits are numbered starting at 0. Prices follow the lexicographic order of positive cells. The checker compares the pivot list with the full sorted enumeration, including the masks. Each packed sum has one unsigned 32-bit lane per pivot. The coordinate bound times the number of positive cells is strictly below 2³², so no sum can carry across lanes. Every lane is then extracted and tested.

The [Lean proofs](../Research/StableCover.lean) check the closure reduction from the stable deletion bound and the final implication from an integer price certificate to a missed cell. The numerical enumeration and price comparisons are verified computationally and have yet to be formalized.
