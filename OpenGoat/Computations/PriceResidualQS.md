# Fourteen capped price witnesses on the 474-cell residual

For OpenGoat `82f1209e4590`, take **b = 40,000** and **d = 1,000,000** for each of the fourteen masks. Thus 25b = d. The table gives the number of cells left after S, the price of this demand, and the largest individual price.

| Row mask | Cells | Total price | Maximum price |
|---:|---:|---:|---:|
| 22140928 | 426 | 10001749 | 39995 |
| 695872 | 426 | 10001745 | 39995 |
| 1711680 | 427 | 10001741 | 39995 |
| 1743424 | 427 | 10001756 | 39844 |
| 2268736 | 426 | 10001749 | 39995 |
| 2788928 | 427 | 10001740 | 39995 |
| 3315264 | 426 | 10001744 | 39995 |
| 3316800 | 427 | 10001763 | 39995 |
| 3706432 | 427 | 10001750 | 39995 |
| 3708480 | 426 | 10001749 | 39995 |
| 3709504 | 426 | 10001431 | 39994 |
| 3806784 | 427 | 10001743 | 39995 |
| 3808768 | 426 | 10001747 | 39838 |
| 3837440 | 426 | 10001748 | 39995 |

The table uses nonnegative prices supported on E minus f(S). Extend by zero on every other coordinate. Even the smallest total exceeds 10d. Each of the 360,905 closed nonempty rectangles has total price at most d, including those meeting cells previously removed. For any row set A the cells of g(A) lie inside its rectangle of common allowed columns. If nonempty, this rectangle extends to a closed one by adding every row compatible with those columns. Thus the cap holds for all A and no closure or size test is needed in the conclusion. Ten row sets cannot cover the remaining cells.

The [Lean proof](../Research/PriceResidualQS.lean) checks the general price bound, the cover contradiction and the row extension lemma. The [integer verifier](PriceResidualQS.py) checks all 5,052,670 price inequalities and the individual caps. The numerical checks have yet to be formalized.

Run `python -B PriceResidualQS.py` with assertions enabled in Python 3.10 or later, keeping [RowEight.py](RowEight.py) and [PriceResidualQS0.xz](PriceResidualQS0.xz) alongside. Each of the fourteen records follows the table order and contains 600 unsigned 16-bit little-endian prices in row-major order of clear cells. The SHA-256 of the decompressed bytes is `681e5272c4b91312f0021fce91fe38ef60ee86d72741663a2e7ff845bdae7aa9`. The 32-bit lanes in the verifier cannot overflow because even 600 times the largest allowed price is less than 2^31.
