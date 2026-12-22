# Ten more row sets never suffice, but sixteen openings defeat the cell cap

For OpenGoat `82f1209e4590`, [the fourteen specified masks](PriceResidualQS.md) all admit the requested capped prices. This extension addresses the larger covering question for the same 474-cell set E. **After any row set of size at least eight that covers at least 44 cells of E, ten more row sets cannot cover the rest.** No restriction on the order or exchange of the additional sets is needed.

## From arbitrary sets to 3,137 cases

For a row set S let f(S) be the cells of E on S in all common clear columns. Add to S every row compatible with those columns. The common columns are unchanged, so both the height and the number of cells already covered can only increase. A cover of the original remainder also covers the smaller remainder after extension. Thus it suffices to consider the closed openings. Enumerating all intersections of the 25 clear-column masks and retaining closed blocks of the stated height and gain gives 3,137 choices. Fourteen were checked in [the first script](PriceResidualQS.py). The [second script](PriceResidualQW.py) checks exactly their complement.

For each choice let D be E minus f(S). Use nonnegative integer prices supported on D and zero outside it. Every nonempty rectangle of clear cells extends to a closed one. All 360,905 such closed rectangles have load at most 1,000,000 in each of the 3,137 tests. The smallest total required price is 10,000,007. Ten further sets contribute at most 10,000,000, even with repetitions. Empty products add zero. These prices also rule out any fractional combination of total mass at most ten.

## Which closed openings admit the stronger price test?

Of the 3,137 closed choices, exactly **3,121** admit the additional constraint 25b ≤ d, where each cell price is at most b and the load limit is d. The two main tables give 3,117 witnesses with b = 40,000 and d = 1,000,000. The [supplementary checker](PriceResidualQWCaps.py) verifies four more with the same caps for masks 224146, 571269, 14188732 and 27460188. Each of those four has demand 10,000,008.

The following sixteen masks still give a covering obstruction, although no prices meeting that stronger constraint can witness it.

`5450880`, `5903888`, `6400160`, `9552914`, `9610900`, `9659414`, `10590213`, `11057173`, `11086484`, `11736068`, `12109840`, `15248032`, `17933888`, `19443200`, `19548292`, `26420928`.

Here is why a fractional partial cover rules out even the conditional test in the task. For any row set A put g(A) = D ∩ f(A). If g(A) has at most 25 cells then its price is at most 25b ≤ d. Otherwise take B to consist of all rows compatible with every column still present in g(A). Each row of A belongs to B and every cell of g(A) lies in g(B). A row compatible with all columns present in g(B) is therefore in B. This is precisely the closure implication required in the task. Its load test bounds the price of g(B), hence that of g(A), by d.

Fix N = 1,000,000,000. For each of the sixteen masks the supplied records give nonnegative integer multiplicities m(r) on closed rectangles. The checker recomputes for each cell i of D its deficit h(i), the positive part of N minus the sum of multiplicities covering i. In all sixteen cases

    25 ∑ m(r) + ∑ h(i) ≤ 249,853,005,254 < 250 N.

For any proposed capped price w, every rectangle has load at most d on D by the extension just proved. Multiplying the partial cover inequalities by 25w(i) and summing gives

    25 N ∑ w(i) ≤ 25 d ∑ m(r) + d ∑ h(i) ≤ 250 N d.

Consequently the price of D is at most 10d. This contradicts the required strict inequality for every possible scale. The sixteen exceptions concern the capped certificate method only. They are outside the fourteen requested masks.

## Reproduction

Run these three scripts in order with assertions enabled in Python 3.10 or later, keeping [RowEight.py](RowEight.py) and the companion data files in the same folder.

1. `python -B PriceResidualQS.py` checks the fourteen initial masks.
2. `python -B PriceResidualQW.py` checks the remaining 3,123 closed openings.
3. `python -B PriceResidualQWCaps.py` accounts for the complete difference between the two price tests.

The [first Lean file](../Research/PriceResidualQS.lean) checks the general loading argument, cover contradiction and extension of the opening. The [second](../Research/PriceResidualQW.lean) checks the residual closure implication and the partial cover inequality. The enumeration and integer comparisons are independently reproducible in Python and have yet to be verified in Lean.

The main data parts [0](PriceResidualQW0.xz), [1](PriceResidualQW1.xz) and [2](PriceResidualQW2.xz) store four byte planes per part from low to high. Each decoded record contains the opening mask followed by 600 clear-cell prices in row-major order, all unsigned 32-bit little-endian words. The checker bounds the largest price times 600 below 2^31 so addition and biased comparison stay within each 32-bit lane. The SHA-256 of all decoded records is `c9e5ec2333adc29282e8b8c1460c5080701a8d687a8acfddac5cec4908db0938`. [Part 3](PriceResidualQW3.xz) contains JSON with the four price vectors and the sixteen lists of pairs of row masks and multiplicities. Its uncompressed SHA-256 is `68fbcccf2add5fecfc9c80f3c03b69a1dbc367058ac80e3c646f0251b1997494`.
