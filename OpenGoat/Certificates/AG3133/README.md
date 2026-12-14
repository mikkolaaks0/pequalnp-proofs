# Integral witness tables for 3133b4b4464c

The [Lean reduction](../../OG/Split/Sba7e52be856c1278fd74d8084584b724.lean) proves that the original claim for this fixed nonincidence table follows from four groups of weight statements. It establishes completeness of the case list. The mass and rectangle inequalities in each group have been checked separately in Python by integer arithmetic. A formal Lean proof of the four groups of weight statements remains open.

## Reproducing the calculation

Use Python 3.10 or later with NumPy. Run `python verify.py` from this directory. The script reads only the twelve local data files. It does not need the optimization software used to find the weights.

```text
Verified 571 supports and 360907 closed row sets
Minimum mass 5044 maximum rectangle weight 8191989/16384
```

## Encoding

Each line of `bank01.txt` through `bank12.txt` contains the following integers separated by spaces.

1. The code of the row set U, computed as the sum of 2^i over its zero-based row indices i.
2. A positive common denominator d.
3. Exactly 476 numerators, in lexicographic order on the cells of the fixed residual set H. Each cell outside H, and each cell removed by the rectangle of U, has weight zero.

The first file corresponds to `SixRows.bank0` in the Lean argument. The remaining files follow in order. The four hypotheses use the following files.

| Hypothesis | Bank numbers |
|---|---|
| First | 01, 11, 12 |
| Second | 02, 09, 10 |
| Third | 03, 07, 08 |
| Fourth | 04, 05, 06 |

The table entries were found by solving restricted linear programs and adding violated rectangle inequalities. Feasible weights were rounded down after rescaling. No approximation tolerance is used to accept a witness.

## Why the checks suffice

A closed row set is an intersection of supports of columns, and every such intersection is closed. The verifier starts with all rows and repeatedly adjoins intersections with the next column support. This produces the full family, including the two degenerate rectangles. Separately it visits all 177,100 six-element row sets, selecting those closed sets whose rectangle meets H in at least 48 cells. It requires exactly one record for each selected set.

For a record the verifier checks numerator bounds from 0 to 33d, zero weight on the removed rectangle and total mass at least 5044d. For each of the 360,907 closed row sets it sums the numerators on that rectangle and checks the result is at most 500d. Each eight-cell block uses a lookup table indexed by its exact membership bits. Even the sum of all 476 numerators is at most 476 × 33 × 1,000,000, safely within signed 64-bit arithmetic. Dividing by d gives the required real weights.
