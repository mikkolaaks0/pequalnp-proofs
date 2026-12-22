# Point 3 and the weighted plane

For OpenGoat `2744b726cc6a`, **all 13 ordered pairs** have rational prices satisfying the real inequalities. In this branch 0 and 19 are in U, 21 is in V and 8 is in the union. The minimum net value is **10012.366** against the required 10,012. All bills are at most 1,000, and the largest individual price is 65.145 against the limit of 79.

Related branches are covered in [PricePointA](PricePointA.md) and [PricePointC](PricePointC.md) and [PricePointD](PricePointD.md) and [PricePointB](PricePointB.md). The membership conditions differ, so the ordered cases are enumerated again. The 5 branches are disjoint as sets of ordered pairs. They cover 107 ordered pairs in total, with minimum net value 10012.060. The complementary cases for point 19 in U cover all 23 ordered pairs with 0 in U, 21 in V and 8 in the union.

| Branch | Ordered pairs | Price vectors | Minimum net |
|---|---:|---:|---:|
| [0 and 8 outside the union](PricePointA.md) | 70 | 35 | 10012.480 |
| [0 in U, 19 outside U, 21 in V, 8 in the union](PricePointB.md) | 10 | 10 | 10013.910 |
| [0 and 19 in U, 21 outside V, 8 in V only](PricePointC.md) | 14 | 14 | 10012.060 |
| [0, 8 and 19 in U, 21 outside V](PricePointD.md) | 0 | 0 | No eligible pair |
| 0 and 19 in U, 21 in V, 8 in the union | 13 | 13 | 10012.366 |

The last four rows together cover every ordered pair with 0 in U, 8 in the union, and at least one of 19 in U or 21 in V. These branches do not cover the whole unrestricted problem.

## Exact screening

The verifier constructs the incidence table from the affine formula and checks it against the shared masks. It generates the 360,905 closed nonempty products by intersecting the clear column sets, then adds the empty row set and the full row set. These are the two additional closed sets with an empty product.

Both U and V contain point 3. Of the 24 clear columns of that point, the base already covers twelve. Group V by its trace on the twelve outstanding columns. For each U, iterate over every group containing all columns still missing. This is equivalent to the coverage test.

Write D for the sum of the squares of q. The value q(3) is positive since all three row sets contain 3 and the base contributes twelve clear columns. In particular D is positive. Substituting t = q(3)/D changes the projection term to q(3)²/D. The [Lean proof](../Research/PricePointA.lean) checks this identity. The strict rational comparison is then evaluated by cross multiplication using integers, with a = min(9, |U|) and b = |V|. Both denominators are positive. Membership conditions and this comparison are checked **before** any sorting of pairs.

## The witnesses

The final inequality is symmetric in U and V, even though the earlier tests need not be. There are 13 different unordered keys among the 13 survivors. Divide each stored integer by 1,000 to obtain a rational price. For each key, the verifier sums the bills of fixed, base, U and V directly, with multiplicity. Subtracting these four bills from three times the row sum plus the cell sum gives the net value. It also recomputes that value from the coefficient of each cell and each row.

All 4,691,791 comparisons with closed sets pass. For arbitrary S, extend S to every row clear on its common columns. The columns do not change, so both nonnegative parts of the bill can only increase. This proves the bound for all S and also handles statements that only require closed S. See [the column closure argument](../Research/PriceResidualA.lean) and [monotonicity of the two sums](../Research/PricePointA.lean).

## Verification

Run `python -B PricePointE.py` with Python 3.10+ and assertions enabled, alongside [RowEight.py](RowEight.py) and [PricePointE0.xz](PricePointE0.xz). The [verifier](PricePointE.py) uses no solver. Keys are sorted pairs of row masks in lexicographic order. A record first lists the 600 allowed cells in row-major order, then the 25 row prices. All forbidden cell prices are zero. The compressed data contains the four byte planes of these unsigned 32-bit integers, least significant plane first. SHA-256 of the decoded little-endian records is `585912ed9506972d3c195605d38cf79383b92a93f71d0129983f0593f6d5e53e`.

Each price is at most 79,000 before rescaling. Thus 625 times the largest possible price is less than 2³¹. The packed bill check cannot carry between lanes, and the high bit after adding 2³¹ − 1 − 1,000,000 detects precisely a cap violation. The finite enumeration was checked in Python. Its full Lean formalization remains open.
