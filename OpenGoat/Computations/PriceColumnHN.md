# Three residuals for OpenGoat `922f2c9a48c3`

The requested statement holds for all three choices of X by the same eleven-block obstruction. The three numerical checks are separate.

| Rows X | Cells | Heavy first blocks | Check |
|---|---:|---:|---|
| {1,3,7,13,14,17} | 473 | 3659 | [PriceColumnHN.py](PriceColumnHN.py) |
| {1,3,6,7,14,19} | 473 | 3358 | [PriceColumnHO.py](PriceColumnHO.py) · [Details](PriceColumnHO.md) |
| {3,6,7,13,14,19} | 473 | 3579 | [PriceColumnHP.py](PriceColumnHP.py) · [Details](PriceColumnHP.md) |

## Coverage of the gain-35 parent

This also finishes the computational argument for `756b3f41505c` and the more general `d3f01614ec51`. The latter posits a family V with at most nine blocks and a proper three-coloring of its uncovered cells, among other conditions. Let H be the set of 508 clear cells outside the two fixed blocks. The row-3 pair equality makes X a member of V, containing point 3. Its clear columns meet D = {0,6,12,24,29} in exactly four places. Moreover X is closed and covers exactly 35 cells of H.

* By the [Lean domain reduction](../Research/PriceColumnMenu.lean), each missing column specifies a list of 120 possible X. Each list has a mandatory point, seven optional points and eight forbidden subsets which would clear all of D.
* [The domain checker](PriceColumnMenu.py) visits all 600 distinct candidates. Checking closure and the size of the intersection directly leaves exactly eleven X. For **each** it compares the 473-cell set H outside X, computed with ordinary sets, with the input vector of its price checker.
* Six X have four points. They exhaust the lists in `787177fefef8` ([HA](PriceColumnHA.md), [HC](PriceColumnHC.md)) and `0a05b8562528` ([HE](PriceColumnHE.md), [HB](PriceColumnHB.md), [HD](PriceColumnHD.md), [HF](PriceColumnHF.md)). Five have six points. These are [HL](PriceColumnHL.md), [HM](PriceColumnHM.md) and the three choices above.

Removing X from V leaves at most eight rectangles. In each color take the rows of its cells and all columns common to those rows. This rectangle contains the entire color class, since the coloring condition applies to every ordered pair of cells of that color. Hence the other eight rectangles and three color classes would cover the 473 cells. This contradicts the eleven numerical checks. The [Lean projection argument](../Research/PriceColumnHA.lean) works even with fewer than nine original rectangles.

The contradiction precedes the payment inequality and needs no row-20 pair condition. To reproduce the finite part, run `python -B PriceColumnMenu.py --all` in this directory with all the linked checkers and their data. Without `--all` it checks the lists and residuals alone. The parent conclusions are computational. Their full formalizations would also have to certify the finite tests in Lean.

### All eleven cases

| Rows of X | Missing column | Root lower bound | Root upper bound | First blocks checked |
|---|---:|---:|---:|---:|
| [{3,6,14,18}](PriceColumnHA.md) | 12 | 10.416309989 | 10.416310438 | 3,601 |
| [{3,17,22,23}](PriceColumnHB.md) | 29 | 10.400411132 | 10.400411594 | 3,834 |
| [{3,4,6,17}](PriceColumnHC.md) | 24 | 10.426899134 | 10.426899601 | 3,810 |
| [{3,6,22,24}](PriceColumnHD.md) | 29 | 10.413438469 | 10.413438927 | 4,020 |
| [{3,6,9,11}](PriceColumnHE.md) | 12 | 10.404189481 | 10.404189934 | 4,010 |
| [{3,14,23,24}](PriceColumnHF.md) | 29 | 10.395288548 | 10.395288987 | 4,181 |
| [{0,3,5,10,14,17}](PriceColumnHL.md) | 0 | 10.419742860 | 10.419743301 | 3,568 |
| [{3,6,17,21,23,24}](PriceColumnHM.md) | 29 | 10.426254183 | 10.426254621 | 3,698 |
| [{1,3,7,13,14,17}](#the-first-choice-in-detail) | 6 | 10.423551944 | 10.423552391 | 3,659 |
| [{1,3,6,7,14,19}](PriceColumnHO.md) | 6 | 10.442899623 | 10.442900074 | 3,358 |
| [{3,6,7,13,14,19}](PriceColumnHP.md) | 6 | 10.427955761 | 10.427956219 | 3,579 |

The root bounds enclose the fractional cover optimum in each case. Each upper bound is below 11, so a single price bound on the full residual cannot rule out eleven blocks. Conditioning on the first heavy block gives 41,318 tests of the remaining ten positions, with 14,911,872,790 exact comparisons in total. The counts range over the eleven cases, and a block may occur in multiple cases.

## Why the packed integer comparison is sound

The checkers store one load per 32-bit word, with the first choice in the least significant word. For each tested rectangle they sum the packed prices of its coordinates. The [Lean proof](../Research/PriceColumnLanes.lean) treats an arbitrary finite sum and any number of words. If every coordinate price is at most b, and the number of terms times b is strictly below 2³¹, each load is below 2³¹. Adding 2³¹ − 1 − 1,000,000 to each word cannot cause a carry into its neighbor. If all the high bits of the biased words are zero, every individual load is at most 1,000,000. The theorem `PriceLanes.loads` proves this implication for the packed natural number by induction. The lemma `masks` verifies that the closed formula using shifts and integer division produces precisely the bias and high-bit patterns from the proof. The bound is met here because each rectangle uses at most 655 coordinates. The data decoding and execution of the comparisons remain outside Lean.

## The first choice in detail

For OpenGoat `922f2c9a48c3`, start with the two blocks whose row sets are {0,1,5,6,13,23} and {3,20}, taking all their common clear columns. Delete their cells and those of the maximal block on columns {0,5,12,15,22,24,29}. The 473 remaining clear cells **cannot be covered by eleven rectangles**, even with repetitions and with no size, ordering or quota restrictions.

Consider the alternative X = {1,3,7,13,14,17}. Its row set is exactly the common clear rows on the specified columns. The equality in the row-3 pair condition places X in V, even if the two entries of the displayed pair happen to coincide. Erase X, leaving at most eight rectangles. For each of the three colors of the cells in H left uncovered by V, take the set of its rows and all their common clear columns. Every cell of that color belongs to the resulting rectangle, by applying the condition on ordered pairs of cells to a representative of each row and to the cell itself. These eight plus three rectangles would cover every cell of H outside the rectangle of X. The contradiction is independent of the payment estimate and even the row-20 pair. See [the projection and erasure lemmas](../Research/PriceColumnHA.lean), with m = 8 and k = 3.

## Integer witnesses

Each nonempty rectangle of clear cells extends to a maximal one by taking all common clear columns of its rows, then all rows clear on those columns. An empty rectangle can be padded using any clear cell. The checker generates the 360,905 maximal nonempty rectangles by taking intersections of the per-point clear-column masks. Every maximal rectangle is recovered using its own rows.

The root prices have total value 10,423,551,944 and vanish outside the residual. In any cover by eleven rectangles, some position has load strictly above 947,595,631. There are exactly **3,659** maximal rectangles above this threshold. For each such choice subtract its cells. A separate nonnegative price vector on the cells still required has total value at least 10,000,001, while every maximal rectangle has load at most 1,000,000. Ten remaining slots would contribute at most 10,000,000. This gives a contradiction for every choice, including repeated use of the same rectangle.

The initial fractional optimum is in **[10.423551944, 10.423552391]**. The first header vector has total value 10,423,551,944 and individual loads at most one billion. In the other direction, the certificate gives a mixture on 439 rectangles with integer multiplicities summing to 10,423,552,391 and coverage at least one billion on each required cell. Thus the fractional cover alone cannot exclude eleven positions.

## Verification

Run [PriceColumnHN.py](PriceColumnHN.py) with `python -B PriceColumnHN.py` in this directory using Python 3.10 or later with assertions enabled. Keep [RowEight.py](RowEight.py) and [PriceColumnHN0.xz](PriceColumnHN0.xz), [PriceColumnHN1.xz](PriceColumnHN1.xz), [PriceColumnHN2.xz](PriceColumnHN2.xz) in the same folder. The checker uses only integers, including in its 1,320,551,395 conditional comparisons. A bound on the largest price guards the packed sums against carry between cases.

Records have 655 little-endian 32-bit words. The first 600 coordinates are the clear cells in row-major order. Prices on the 55 unused row and column coordinates are zero. The first two records store the lower bound and branching prices, equal for this certificate. The next two contain 439 pairs of row masks and multiplicities with zero padding. Remaining records are in order of increasing eligible first row masks. Each XZ part stores four byte planes from low to high. SHA-256 of decoded records is `edff7dabbb6cffe621b682de004b456f2958956b53170fad31e35693c9faa0d3`.

[The general Lean lemmas](../Research/PriceResidualEL.lean) prove the averaging, erasure and closure arguments. The numerical premises were verified separately in Python and remain to be formalized in Lean.
