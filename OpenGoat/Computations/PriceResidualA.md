# Residual plane with 474 cells

For OpenGoat `28708cfa136a`, all 57 listed masks admit natural-valued prices. Use the same cap **d = 1,000,000** throughout. The smallest demand is **10,000,247** and the largest is 10,002,616. Each weight vector is zero on the removed cells and outside E, so its full sum equals its demand on E minus f(S). In every case that demand strictly exceeds ten times d.

## From closed rectangles to arbitrary row sets

The question quantifies over **all** row sets A. Let C be the common clear columns of A and T all rows clear on C. Then A is a subset of T. Every common clear column of T is clear on A, and the definition of T gives the reverse inclusion, so the common clear columns of T are precisely C. Thus T is closed. Intersecting both products with E preserves inclusion, and the weights are nonnegative. It follows that the load of A is at most that of T. An empty product has zero load.

[PriceResidualA.lean](../Research/PriceResidualA.lean) proves this implication for any finite Boolean incidence relation and any residual set E. The finite integer check below supplies the remaining hypotheses. The resulting bound also rules out covering the residual by ten products, since their summed load would be at most ten times d.


## Independent integer verification

Run `python -B PriceResidualA.py` using Python 3.10+ and assertions enabled with [RowEight.py](RowEight.py) and [PriceResidualA0.xz](PriceResidualA0.xz) in the same folder. The [verifier](PriceResidualA.py) needs no solver. R is the 25-row mask of E from the statement, and N is the shared incidence matrix. The verifier keeps the 57 masks in the supplied order, and lists the 474 cells of E in row-major order.

The compressed file stores four successive byte planes, least significant first, of the 57 by 474 matrix of unsigned 32-bit prices. The SHA-256 digest of the decoded little-endian records is `ab5604cc326d1d2fefca3bb934e5edf530891044c72ad06dd0f6b682d91cc3de`. The largest price is 59,598. The verifier explicitly checks that 474 times the largest price is below 2³¹, so there is no carry between 32-bit lanes. Adding 2³¹ − 1 − d to a lane sets its high bit exactly when that load exceeds d. The check covers all 360,905 nonempty closed products, for **20,571,585** comparisons. A complete Lean formalization of this enumeration remains open.
