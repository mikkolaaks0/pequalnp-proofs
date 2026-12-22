# Direct prices for all 7,200 choices of height six

OpenGoat `a33a76b1e6ea` allows a list of nonlinear filters before the price test. In every case here the empty list works. Its associated function is identically zero, so both filter bounds hold and the price cap must hold for every nonempty closed rectangle.

The [Lean proof](../Research/PriceHeightQH.lean) checks this reduction and the obstruction to a rational fractional cover. The [finite computation](PriceHeightQH.py) supplies the prices and checks every inequality with integers. The finite computation has yet to be verified in Lean.

## Construction

Use the fixed row sets {0,1,5,6,13,23}, {3,8,13,18}, {2,5,13,16,24} with their common clear columns. In row-major order use the 600 clear cells, then the 25 row quotas and 30 column quotas. Give the 150 blocked cells price zero when extending to the full sum type. Demands are one per clear cell and three per row and column. Subtracting the three fixed supplies with truncation leaves 495 cells and 128 units of quota.

Intersecting subsets of the 25 clear-column masks and taking all compatible rows gives every closed nonempty rectangle. Indeed the column set of each closed rectangle is the intersection indexed by its own rows. There are 360,905 rectangles, of which exactly 7,200 contain (11,7) and have six rows. For each such t subtract its contribution as well. Choose the corresponding table row as w and put k = 1,000,000. The least value of the remaining demand is 10,000,001. No rectangle contributes more than k, including any rectangle already used. Thus the strict inequality holds for each t. Even a rational fractional combination of total mass at most ten cannot meet the demand, by clearing denominators and applying the second Lean lemma.

The [companion computation](PriceTripleQG.md) also excludes an eleven-block integral completion immediately after A, B and C, with no restriction at all on the fourth block. It uses a different, two-stage price argument.

## Verification

Run `python -B PriceHeightQH.py` with assertions enabled in Python 3.10 or later. Keep [RowEight.py](RowEight.py) and [PriceHeightQH0.xz](PriceHeightQH0.xz), [PriceHeightQH1.xz](PriceHeightQH1.xz), [PriceHeightQH2.xz](PriceHeightQH2.xz), [PriceHeightQH3.xz](PriceHeightQH3.xz), [PriceHeightQH4.xz](PriceHeightQH4.xz), [PriceHeightQH5.xz](PriceHeightQH5.xz) alongside. The checker verifies all 2,598,516,000 comparisons in parallel lanes of 32 bits. The maximum individual price times 655 is less than 2^31, so each load and the subsequent biased threshold comparison stay in their own lane.

The four header rows of 655 little-endian unsigned words contain the two identical root price vectors and 468 pairs of row masks and scaled multiplicities with zero padding. They certify the fractional interval [10.718167550, 10.718168056] before t. The other 7,200 rows are the prices in increasing order of the row mask of t. Each XZ part stores four byte planes, least significant first. SHA-256 of all decoded records is `644bb6010c8d915cb4a0d7ccac4389f2d475429fa82f58aa150e0cea58e56c1c`.
