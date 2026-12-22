# Integer prices for both sizes of the pinned fourth block

For OpenGoat `6d353db9cdf4`, one family of witnesses covers `6d353db9cdf4` (height at most 6) and `998b7429be80` (height above 6). No row or column multiplicities are needed.

Start with the three row sets {0,1,5,6,13,23}, {3,5,10,19} and {5,9,15,16,21}, each paired with all columns clear on that set. From 600 clear cells in the 25 by 30 matrix, 458 remain. A legal block has nonempty rows, avoids row 5 and is closed under taking all common clear columns and then all common clear rows. If its column set were empty, row closure would force row 5 back in. Thus the enumeration of nonempty closed products in [RowEight.py](RowEight.py) covers every legal block. There are 262,930.

The pin asks for rows 0 and 2, and column 18. Exactly 2,303 legal blocks of height at most six and 3,133 taller blocks meet it. For each such fourth block S, delete the cells of S from the 458 and use its own vector. Extend prices by zero off the clear cells. The largest entry is 89,299, so each price belongs to Fin 200001. All positive prices are on the remaining cells. Their sum lies between 10,000,011 and 10,003,127. Every legal block has load at most 1,000,000. Hence ten more legal blocks cannot cover those cells.

The [Lean lemmas](../Research/PricePinnedFP.lean) check the closure implication, the translation of the pin, conversion to finite-valued prices, and the impossibility of a cover by ten legal blocks given the prices. The exhaustive integer checks are external to Lean.

## Reproduction

Run `python -B PricePinnedFP.py` with assertions enabled in Python 3.10 or later. Keep the [verifier](PricePinnedFP.py), [RowEight.py](RowEight.py) and [PricePinnedFP0.xz](PricePinnedFP0.xz), [PricePinnedFP1.xz](PricePinnedFP1.xz), [PricePinnedFP2.xz](PricePinnedFP2.xz), [PricePinnedFP3.xz](PricePinnedFP3.xz), [PricePinnedFP4.xz](PricePinnedFP4.xz) together. Each XZ part has four byte planes, low byte first. After interleaving and concatenation there are 5,436 records in ascending numeric row-mask order. Each record contains the mask and 600 clear-cell prices in row-major order, all little-endian unsigned 32-bit integers. The decoded SHA-256 is `b2218823ef7c20dca7dc2b86bd045dfab91ebea4d763916f0b6521074e8d2b23`.

The verifier regenerates the pinned masks, checks the support, the bounds and the total of every vector, and checks all 1,429,287,480 loads in parallel integer lanes. Even the sum of all 600 possible entries is below 2^31. Adding 2^31 − 1 − 1,000,000 therefore sets the top bit exactly for an excess, without carrying into a neighboring lane.
