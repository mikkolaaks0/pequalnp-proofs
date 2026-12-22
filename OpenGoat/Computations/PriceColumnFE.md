# An eleven-rectangle exclusion for the 477-cell residual

For OpenGoat `d9fa99fc7bb6`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {5,9,10,15}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,24}. The 477 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The third row set is {1,2,3,6,7,9,11,13,14,17,18,19,21,22,23,24}. These are exactly the rows clear in both columns 0 and 24. Each of the eleven color classes has all cross entries clear, so is contained in the product of its row and column projections. The eleven products would cover E. This contradiction needs no additional ordering, pivot, area or color assumptions. In particular the value of the coloring at (0,0) never enters the argument. The same exclusion applies to the alternative value branch in `1430291ca85c`.

## Sharing the calculation across the affine plane

Write each point as the pair of its base-five digits. Every invertible affine map gives a permutation of the 25 points. The [orbit checker](PriceColumnFEOrbits.py) verifies from the masks that it maps each of the 30 sets of incident points onto another such set, bijectively. This preserves clear entries in both directions. Pulling a hypothetical cover back along the map would give a cover of the seed residual, which is impossible. The [Lean proof](../Research/PriceColumnFE.lean) proves this transport argument even for maps that merely reflect clear entries and send the old residual into the new one.

Run `python -B PriceColumnFEOrbits.py` after the six individual certificate checks for [EL](PriceResidualEL.md), [FA](PriceColumnFA.md), [FB](PriceColumnFB.md), [FC](PriceColumnFC.md), [FD](PriceColumnFD.md), and the present calculation. The checker matches each of the six residuals against the demand function in its own verifier. All 12,000 point permutations give distinct ordered triples of opening blocks for each seed and none coincide across seeds. This gives **72,000 ordered triples**, including **72** with the first block fixed as above. These counts describe the extent of the six exclusions under relabeling. They do not count independent computations or distinct residual sets.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,499,529,928 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 954,502,720. There are exactly **3,038** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,002, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.499529928, 10.499530365]**. The first header vector has total value 10,499,529,928 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 425 rectangles with integer multiplicities summing to 10,499,530,365 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnFE.py](PriceColumnFE.py) with `python -B PriceColumnFE.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnFE0.xz](PriceColumnFE0.xz), [PriceColumnFE1.xz](PriceColumnFE1.xz), [PriceColumnFE2.xz](PriceColumnFE2.xz) in the same folder. The checker uses only integers, including in its 1,096,429,390 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 425 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `84f9df3d078e0bd02bc78119cea3f594c21721040085f8e3eb03e5b978205f72`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
