# An eleven-rectangle exclusion for the 495-cell residual

For OpenGoat `0103e553267a`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,15,19}, taking all their common clear columns. Delete their cells and those of the maximal block on column 24. The 495 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The sum of distinct powers of two encoding b uniquely forces the row set {3,5,15,19} because its value is 557096. The hypothesis `fit` requires all common clear columns and no other columns. The singleton column of t must be j. Thus after deleting j and the openings, T has to cover the displayed residual with eleven clear rectangles. Here j = 24. The certificate rules out this case without restrictions on ordering, quotas or multiplicities.

## All cases of the task

The only common columns of the two openings are {2, 12, 19, 24}. Each is excluded below, since the third rectangle occupies only the shared column j. The stated contradiction therefore holds without the additional arithmetic filters.

| Row mask | Deleted columns | Residual size | Root threshold d | Conditional vectors | Minimum demand | Proof |
|---:|:---|---:|---:|---:|---:|:---|
| 557096 | 2 | 495 | 959871847 | 2303 | 10000028 | [GC](PriceColumnGC.md) |
| 557096 | 12 | 495 | 960373696 | 2385 | 10000003 | [GD](PriceColumnGD.md) |
| 557096 | 19 | 495 | 960930641 | 2592 | 10000003 | [GE](PriceColumnGE.md) |
| 557096 | 24 | 495 | 960009337 | 2400 | 10000003 | Here |

The listed checks cover 9,680 conditional vectors and 3,493,560,400 exact comparisons. None of the conditional demands is less than 10,000,003.

[Lean verification](../Research/PriceColumnGF.lean) checks the finite geometric reduction described here. The listed integer arrays are verified separately in Python.

## Why a shared column must occur at least four times

Use a cover of the 600 nonincident pairs by fourteen clear rectangles. Count slots, so repeated rectangles are allowed. Fix the two maximal opening rectangles with row masks corresponding to A = {0,1,5,6,13,23} and to any B listed below. **Every column shared by the two openings occurs in at least four slots.** This stronger conclusion needs no area bound or prescribed shape of a third rectangle.

Fix one shared column j. Exactly eleven rows clear on j lie outside A and B. Let W be their common clear columns. In all 10 cases W contains j and has size one or two. Suppose just one more rectangle uses j. At least one more is necessary, and it must contain all eleven rows. Its columns are a subset of W containing j. If it uses all of W, it is contained in the maximal rectangle on W. If it uses only j, its newly covered cells all lie in those eleven rows and hence in that same maximal rectangle. Thus replacing it by the maximal rectangle on W preserves coverage. In every case the residual cannot be covered by the eleven remaining slots.

[The Lean argument](../Research/PriceShared.lean) proves this implication conditional on the outside-row, common-column and no-eleven hypotheses. The [Lean geometry check 1](../Research/PriceSharedGeometryFirst.lean) verifies each shared-column set, all eleven outside rows and their exact common columns. [The finite audit](PriceSharedThree.py) checks the geometry, independently reconstructs the residual presented to each certificate, and verifies the counts under affine transformations. Each linked certificate separately checks its integer inequalities. The large arrays have not been formally checked by Lean.

| B mask | Shared j | Maximal columns W | Residual size | Conditional vectors | Certificate |
|---:|---:|:---|---:|---:|:---|
| 263328 | 4 | {4} | 494 | 2307 | [FA](PriceColumnFA.md) |
| 263328 | 7 | {7} | 494 | 2524 | [GA](PriceColumnGA.md) |
| 263328 | 24 | {24} | 494 | 2457 | [GB](PriceColumnGB.md) |
| 295968 | 2 | {2} | 494 | 2615 | [FG](PriceColumnFG.md) |
| 295968 | 4 | {4} | 494 | 2408 | [GN](PriceColumnGN.md) |
| 295968 | 24 | {0, 24} | 478 | 3240 | [GO](PriceColumnGO.md) |
| 557096 | 2 | {2} | 495 | 2303 | [GC](PriceColumnGC.md) |
| 557096 | 12 | {12} | 495 | 2385 | [GD](PriceColumnGD.md) |
| 557096 | 19 | {19} | 495 | 2592 | [GE](PriceColumnGE.md) |
| 557096 | 24 | {24} | 495 | 2400 | Here |

Together these cases require 25,231 conditional vectors and 9,105,994,055 exact load comparisons. The least conditional demand is 10,000,001 against a bound of 10,000,000.

All 12,000 invertible affine maps of the plane over the five-element field act on row sets and permute the 30 incidence columns. The audit explicitly checks the image of every line under each map. After deduplication there are 36,000 ordered opening pairs, spread over 1,000 distinct first openings, and 120,000 triples with a designated shared column. These consequences follow by symmetry from the listed certificates.

Run `python -B PriceSharedThree.py` in the computations directory to audit the reduction. Add `--full` to rerun all listed integer checks in sequence.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,560,102,715 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,009,337. There are exactly **2,400** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,003, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.560102715, 10.560103161]**. The first header vector has total value 10,560,102,715 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 423 rectangles with integer multiplicities summing to 10,560,103,161 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGF.py](PriceColumnGF.py) with `python -B PriceColumnGF.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGF0.xz](PriceColumnGF0.xz), [PriceColumnGF1.xz](PriceColumnGF1.xz) in the same folder. The checker uses only integers, including in its 866,172,000 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 423 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `6cb7513b2dd738c0e71edcb058ad34ce668860cc76476206829375920b2399bf`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
