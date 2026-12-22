# Residual plane with 474 cells

For OpenGoat `bdf50eda505d`, all 57 listed masks admit natural-valued prices. Use the same cap **d = 1,000,000** throughout. The smallest demand is **10,001,120** and the largest is 10,002,693. Each weight vector is zero on the removed cells and outside E, so its full sum equals its demand on E minus f(S). In every case that demand strictly exceeds ten times d.

## From closed rectangles to arbitrary row sets

The question quantifies over **all** row sets A. Let C be the common clear columns of A and T all rows clear on C. Then A is a subset of T. Every common clear column of T is clear on A, and the definition of T gives the reverse inclusion, so the common clear columns of T are precisely C. Thus T is closed. Intersecting both products with E preserves inclusion, and the weights are nonnegative. It follows that the load of A is at most that of T. An empty product has zero load.

[PriceResidualA.lean](../Research/PriceResidualA.lean) proves this implication for any finite Boolean incidence relation and any residual set E. The finite integer check below supplies the remaining hypotheses. The resulting bound also rules out covering the residual by ten products, since their summed load would be at most ten times d.


## Combining the two lists

This list and [the other 57 masks](PriceResidualA.md) use the same E and the same incidence matrix. The lists are disjoint, giving 114 masks and 41,143,170 load comparisons. The two verifiers use the masks in their respective original orders. The minimum over all 114 demands is 10,000,247.

## Independent integer verification

Run `python -B PriceResidualB.py` using Python 3.10+ and assertions enabled with [RowEight.py](RowEight.py) and [PriceResidualB0.xz](PriceResidualB0.xz) in the same folder. The [verifier](PriceResidualB.py) needs no solver. R is the 25-row mask of E from the statement, and N is the shared incidence matrix. The verifier keeps the 57 masks in the supplied order, and lists the 474 cells of E in row-major order.

The compressed file stores four successive byte planes, least significant first, of the 57 by 474 matrix of unsigned 32-bit prices. The SHA-256 digest of the decoded little-endian records is `b0b896a7c42de42a201af7e3f730f2e6e4c0f8a39e64ca8b7ac0522e6b36defb`. The largest price is 60,658. The verifier explicitly checks that 474 times the largest price is below 2³¹, so there is no carry between 32-bit lanes. Adding 2³¹ − 1 − d to a lane sets its high bit exactly when that load exceeds d. The check covers all 360,905 nonempty closed products, for **20,571,585** comparisons. A complete Lean formalization of this enumeration remains open.
