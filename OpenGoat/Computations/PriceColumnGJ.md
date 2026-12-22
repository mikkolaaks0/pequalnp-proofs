# An eleven-rectangle exclusion for the 495-cell residual

For OpenGoat `e6bcba524c9f`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,5,16,19}, taking all their common clear columns. Delete their cells and those of the maximal block on column 19. The 495 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

The sum of distinct powers of two encoding b uniquely forces the row set {3,5,16,19} because its value is 589864. The hypothesis `fit` requires all common clear columns and no other columns. The singleton column of t must be j. Thus after deleting j and the openings, T has to cover the displayed residual with eleven clear rectangles. Here j = 19. The certificate rules out this case without restrictions on ordering, quotas or multiplicities.

## All cases of the task

The only common columns of the two openings are {2, 7, 12, 19}. Each is excluded below, since the third rectangle occupies only the shared column j. The stated contradiction therefore holds without the additional arithmetic filters.

| Row mask | Deleted columns | Residual size | Root threshold d | Conditional vectors | Minimum demand | Proof |
|---:|:---|---:|---:|---:|---:|:---|
| 589864 | 2 | 495 | 960066547 | 2293 | 10000004 | [GG](PriceColumnGG.md) |
| 589864 | 7 | 495 | 959532497 | 2410 | 10000005 | [GH](PriceColumnGH.md) |
| 589864 | 12 | 495 | 961171126 | 2415 | 10000039 | [GI](PriceColumnGI.md) |
| 589864 | 19 | 495 | 960546748 | 2539 | 10000039 | Here |

The listed checks cover 9,657 conditional vectors and 3,485,259,585 exact comparisons. None of the conditional demands is less than 10,000,004.

[Lean verification](../Research/PriceColumnGJ.lean) checks the finite geometric reduction described here. The listed integer arrays are verified separately in Python.

## Why a shared column must occur at least four times

Use a cover of the 600 nonincident pairs by fourteen clear rectangles. Count slots, so repeated rectangles are allowed. Fix the two maximal opening rectangles with row masks corresponding to A = {0,1,5,6,13,23} and to any B listed below. **Every column shared by the two openings occurs in at least four slots.** This stronger conclusion needs no area bound or prescribed shape of a third rectangle.

Fix one shared column j. Exactly eleven rows clear on j lie outside A and B. Let W be their common clear columns. In all 21 cases W contains j and has size one or two. Suppose just one more rectangle uses j. At least one more is necessary, and it must contain all eleven rows. Its columns are a subset of W containing j. If it uses all of W, it is contained in the maximal rectangle on W. If it uses only j, its newly covered cells all lie in those eleven rows and hence in that same maximal rectangle. Thus replacing it by the maximal rectangle on W preserves coverage. In every case the residual cannot be covered by the eleven remaining slots.

[The Lean argument](../Research/PriceShared.lean) proves this implication conditional on the outside-row, common-column and no-eleven hypotheses. The [Lean geometry check 1](../Research/PriceSharedGeometryFirst.lean) and [Lean geometry check 2](../Research/PriceSharedGeometrySecond.lean) verify each shared-column set, all eleven outside rows and their exact common columns. [The finite audit](PriceSharedSix.py) checks the geometry, independently reconstructs the residual presented to each certificate, and verifies the counts under affine transformations. Each linked certificate separately checks its integer inequalities. The large arrays have not been formally checked by Lean.

| B mask | Shared j | Maximal columns W | Residual size | Conditional vectors | Certificate |
|---:|---:|:---|---:|---:|:---|
| 263328 | 4 | {4} | 494 | 2307 | [FA](PriceColumnFA.md) |
| 263328 | 7 | {7} | 494 | 2524 | [GA](PriceColumnGA.md) |
| 263328 | 24 | {24} | 494 | 2457 | [GB](PriceColumnGB.md) |
| 295968 | 2 | {2} | 494 | 2615 | [FG](PriceColumnFG.md) |
| 295968 | 4 | {4} | 494 | 2408 | [GN](PriceColumnGN.md) |
| 295968 | 24 | {0, 24} | 478 | 3240 | [GO](PriceColumnGO.md) |
| 525352 | 2 | {2, 22} | 479 | 2933 | [GP](PriceColumnGP.md) |
| 525352 | 7 | {7, 22} | 479 | 2923 | [FF](PriceColumnFF.md) |
| 525352 | 12 | {12, 22} | 479 | 2861 | [FJ](PriceColumnFJ.md) |
| 525352 | 24 | {24} | 495 | 2281 | [GQ](PriceColumnGQ.md) |
| 557096 | 2 | {2} | 495 | 2303 | [GC](PriceColumnGC.md) |
| 557096 | 12 | {12} | 495 | 2385 | [GD](PriceColumnGD.md) |
| 557096 | 19 | {19} | 495 | 2592 | [GE](PriceColumnGE.md) |
| 557096 | 24 | {24} | 495 | 2400 | [GF](PriceColumnGF.md) |
| 589864 | 2 | {2} | 495 | 2293 | [GG](PriceColumnGG.md) |
| 589864 | 7 | {7} | 495 | 2410 | [GH](PriceColumnGH.md) |
| 589864 | 12 | {12} | 495 | 2415 | [GI](PriceColumnGI.md) |
| 589864 | 19 | {19} | 495 | 2539 | Here |
| 1200 | 7 | {7} | 494 | 2347 | [FK](PriceColumnFK.md) |
| 1200 | 12 | {12} | 494 | 2660 | [FH](PriceColumnFH.md) |
| 1200 | 28 | {28} | 494 | 2597 | [FC](PriceColumnFC.md) |

Together these cases require 53,490 conditional vectors and 19,304,808,450 exact load comparisons. The least conditional demand is 10,000,001 against a bound of 10,000,000.

All 12,000 invertible affine maps of the plane over the five-element field act on row sets and permute the 30 incidence columns. The audit explicitly checks the image of every line under each map. After deduplication there are 72,000 ordered opening pairs, spread over 1,000 distinct first openings, and 252,000 triples with a designated shared column. These consequences follow by symmetry from the listed certificates.

Run `python -B PriceSharedSix.py` in the computations directory to audit the reduction. Add `--full` to rerun all listed integer checks in sequence.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,566,014,231 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 960,546,748. There are exactly **2,539** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,039, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.566014231, 10.566014703]**. The first header vector has total value 10,566,014,231 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 443 rectangles with integer multiplicities summing to 10,566,014,703 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnGJ.py](PriceColumnGJ.py) with `python -B PriceColumnGJ.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnGJ0.xz](PriceColumnGJ0.xz), [PriceColumnGJ1.xz](PriceColumnGJ1.xz) in the same folder. The checker uses only integers, including in its 916,337,795 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 443 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `92e2fbc83e70478c93c1995bb63b13222a2757b0ddefee91b5f7be6d2b72d675`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
