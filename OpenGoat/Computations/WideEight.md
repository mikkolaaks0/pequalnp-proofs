# A price certificate for the full five-row branch with at most seven remaining columns

OpenGoat `7975dd4474a6`, under `e505a86170dc`. The minimum certified total after normalization is $2320\cdot100/255=46400/51>902$. Thus every fractional cover of a residual by closed rectangles omitting row 8 has weight at least $464/51\approx9.09804$. In particular nine such rectangles cannot suffice.

The computation covers all 44,779 admissible choices, including the narrower cases listed below. The integer witness checks use Python. [PackingPrices.lean](../Research/PackingPrices.lean) separately proves the normalization and the obstruction to a fractional cover of weight at most 9.02. The full enumeration has not been replayed in the Lean kernel.

## Reproducing the result

Put the following files together and run `python -B WideEight.py` with Python 3.10 or later and assertions enabled. No solver or third-party package is needed.

* [WideEight.py](WideEight.py) and [RowEight.py](RowEight.py)
* [Original prices](RowEight.xz)
* Additional records in [part 0](WideEight0.xz), [part 1](WideEight1.xz), [part 2](WideEight2.xz) and [part 3](WideEight3.xz)

The same directory also contains [the earlier single-branch description](RowEight.md). The broader checker reads the earlier data and checks all price inequalities again.

## Enumeration

Start from $A$ containing rows 8 and 20 and $B$ containing row 8. Choose three more rows for $A$ and four more for $B$, enforce the three cell conditions and $A\cap B=\{8\}$, and compute $J$ from the uncovered part of row 8. Keep $|J|\le7$, compute its common clear rows $H$, and require $|H|=5$ and the other two pairwise intersections to equal $\{8\}$. This enumeration does not assume closure of $A$ or $B$. The checker confirms that every surviving pair is closed, avoids row 5 in $A$, and has at least four columns on either side. Exactly 851 triples have $|J|=6$ and 43,928 have $|J|=7$. In particular the lower cutoff $|J|>3$ removes nothing.

| Case | Triples | Distinct residuals |
|---|---:|---:|
| Entire family | 44,779 | 44,528 |
| Row 3 in $A$, task `48ddd903a19b` | 9,290 | 9,217 |
| Row 16 in $A$, task `ee86f6dbaee0` | 6,129 | 6,067 |
| Neither 3 nor 16 in $A$, at least one of 6 and 21 in $A$, task `5c4312b7e44c` | 14,108 | 14,063 |

These subfamilies can overlap. Their counts should not be added.

## Exact checks

The union of the residuals contains 480 cells. Each residual is encoded by its membership bytes on these cells in row-major order. Expand the 9,217 earlier vectors by zero in the two new positions. The other 35,311 records, in lexicographic order of their membership bytes, contain 480 unsigned prices each. Concatenate the four decompressed parts in order. The first three parts each store 8,832 records, and the final one stores the remaining 8,815.

The checker confirms that prices vanish outside the corresponding residual. Total prices range from 2,320 to 2,369 and individual prices are at most 18. Every closed rectangle is enumerated by the intersection procedure in [the original note](RowEight.md). There are 262,930 eligible rectangles, giving 11,707,747,040 exact comparisons. Each rectangle total is at most 255. The arithmetic uses independent 16-bit digits, safe because even $480\cdot18<65536$.

For a given residual, take the rational price at a cell to be $100/255$ times the stored integer. Any fractional cover charges each cell at least once. Interchanging the order of summation bounds that charge above by 100 times the total cover weight. This gives the stated obstruction without requiring the weights of the cover to be integral.

The SHA-256 digest of all 44,528 expanded records in lexicographic order of the residuals is `34e0fd9e97c7ed13b3516a0acb32c66eeab111113f9e4da16c5c50852ee62328`.
