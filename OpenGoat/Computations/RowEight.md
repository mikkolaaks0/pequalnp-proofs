# An integer packing for every residual in the row-eight case

OpenGoat task `48ddd903a19b`. This is an exhaustive computational certificate. The project still requires a Lean proof for formal settlement.

[Download the price table](RowEight.xz) and [the standalone verifier](RowEight.py) into the same directory. With Python 3.10 or later, run `python -I -B RowEight.py` with assertions enabled. Verification uses only Python's standard library, no optimizer or floating point.

| Quantity | Exact result |
|---|---:|
| Admissible ordered triples $(A,B,H)$ | 9,290 |
| Distinct residual regions $E$ | 9,217 |
| Cells belonging to at least one residual | 478 |
| Minimum and maximum price totals on $E$ | 2,323 and 2,368 |
| Largest individual price | 17 |
| Nonempty closed rectangles | 360,905 |
| Closed rectangles avoiding row 8 | 262,930 |
| Largest price on an eligible rectangle | 255 |
| Region–rectangle inequalities verified | 2,423,425,810 |

## What this rules out

A cover using nine more eligible rectangles could have total price at most $9\cdot255=2295$. All cell prices are nonnegative. Covering $E$ would charge each of its cells at least once, for a total of at least $2323$. Thus **every listed residual needs at least ten such rectangles**. For a fourteen-rectangle cover whose first five are fixed as in this case, the remaining nine cannot all avoid row 8. This conclusion requires the stated hypotheses on the first five rectangles.

## How to verify coverage of the cases

1. The cell constraints put rows 8 and 20 in $A$, and row 8 in $B$. The branch fixes row 3 in $A$ and excludes row 5. Choose the two remaining rows of $A$ and four remaining rows of $B$ exhaustively. No closure assumption on these two sets is added. Test the required column memberships, overlap restrictions and the bound on $|J|$. Compute $H$ from $J$ and check its size and overlaps. Remove exactly the five prescribed rectangles.
2. Every eligible closed rectangle has column set equal to an intersection of clear column sets of points. Starting with the full set and adjoining each intersection with the next clear row generates exactly those intersections by induction. Discard the empty and full column sets. Recover the row set by taking all the points clear on these columns. The checker verifies the round trip, and discards a rectangle if its recovered row set includes row 8.
3. The 478 coordinates are in increasing row, then column order. Sort the distinct residuals lexicographically by their 478 zero-one membership bytes. The decompressed table stores 478 unsigned byte prices per residual in this order. The price is zero at all other cells. The checker also requires a zero price off the corresponding residual, so the sum of each record is exactly its price on $E$.
4. To check a rectangle against all regions at once, store the price at each cell as a packed integer with independent 16-bit digits, one per residual. Even adding all 478 prices cannot exceed $478\cdot17=8126$ in any digit, so carries cannot pass between digits. Sum over the rectangle and inspect the upper byte of every digit. Any price exceeding 255 would make the bit test fail. A second check after adding one to each digit detects attainment of 255.

## How the prices were found

The search started with a uniform mass on each region and projected tentative prices away from violated rectangle inequalities while redistributing the mass within that region. After positivity corrections and rescaling, the prices were rounded. The table contains one explicit integer witness per residual. The search method and its numerical precision play no role in the verification.

The unpacked certificate contains 4,405,726 bytes. Its SHA-256 digest is `3bf53f15d568bdae8e4382a0be6923fb6ef55924b36712f3164bf46013f87b13`. The XZ file's SHA-256 digest is `08e3f140e22976d3011cb8c32b94befb59a5f754538b5187854b800808eb623f`.
