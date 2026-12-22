# A 478-cell residual requires at least twelve rectangles

For OpenGoat `5071e0557f2a` the residual E cannot be covered by **any eleven compatible rectangles**. The test works without slot marks, size restrictions, extra area estimates or quotas. The [Lean lemmas](../Research/PriceResidualEL.lean) prove the closing, averaging, deletion and six-plus-five arguments. The numerical hypotheses use a separate [integer verification](PriceResidualEL.py) that remains to be formalized in Lean.

## From the plan to a cover

Use the 25 by 30 mask matrix from the task. Fix the two blocks on rows {0,1,5,6,13,23} and {5,8,9,10}. Delete their cells, all cells in column 23 and those in column 26 whose row is also clear at column 23. This leaves 478 cells. The checker reconstructs that set a second way by deleting the two blocks and the maximal block with columns {23,26}. The five row quotas play no role.

The six entries of V contribute at most six compatible blocks. Within each of the five color classes of the leftover G the plan guarantees that the row of any member is clear at the column of any other member. Thus each class lies in a rectangle of clear cells. Take all columns clear on its rows, then all rows clear on those columns. This yields a closed rectangle containing the class. An empty class can be padded using any clear cell first. The same extension works for the six original entries. The plan would therefore supply an eleven-rectangle cover.

## Why this also excludes the parent case

In `a5e95885ea71`, a single occurrence among the twelve additional boxes has columns {23,26}. Its cells are disjoint from E. Together with the two fixed blocks it can be removed, leaving at most eleven boxes that must cover E. This is impossible by the same certificate. The argument does not use any of the restrictions on Q, H, excess, the number of large boxes or the size of the first box. In particular, the same computation applies to the wider cases `c4662a3bd791` and `dcb7eba84f29` and to the complementary condition on t in `dceba379b8a1`. It also works if a putative box on columns {23,26} is not maximal, since its cells are still outside E.

## The certificate

The first price vector has total value **10,501,478,413** on E and load at most one billion on every one of the 360,905 maximal nonempty rectangles. In any cover by eleven rectangles, some position must have load at least one eleventh of the total. There are exactly **3,221** qualifying rectangles. After removing the cells covered by one such rectangle, the checker finds a conditional price vector of value at least 10,000,004. Its load is at most 1,000,000 on each of the 360,905 rectangles. Hence ten further rectangles cannot cover the remaining cells. Repetitions are allowed.

In contrast the fractional optimum is in **[10.501478413, 10.501478866]**. The lower bound is the first price vector divided by one billion. The upper bound uses a mixture of 428 rectangles whose multiplicities, in billionths, sum to 10,501,478,866 and cover every cell of E to weight at least one. Thus one price vector alone cannot rule out eleven slots.

## Reproduction

Run `python -B PriceResidualEL.py` in this directory with Python 3.10 or later, keeping assertions enabled and [RowEight.py](RowEight.py) and [PriceResidualEL0.xz](PriceResidualEL0.xz), [PriceResidualEL1.xz](PriceResidualEL1.xz), [PriceResidualEL2.xz](PriceResidualEL2.xz) alongside the verifier. All 1,162,475,005 second-stage comparisons are integer checks. The price bound prevents carries between the packed 32-bit lanes.

The decoded records consist of 655 little-endian unsigned words each. The 600 clear cells come first in row-major order. The remaining 55 row and column coordinates are set to zero throughout the price vectors. The first two records store the same initial prices, used for both the lower bound and branch selection. Two more store 428 pairs of row masks and scaled multiplicities, with zero padding. The remaining records give conditional prices in increasing order of the qualifying row mask. Each XZ part stores four byte planes from low to high. SHA-256 of all decoded records is `2e1a161f66f6de8064ec3a4847bcd340124ed8a1206bf5e4684e1dcc92099294`.
