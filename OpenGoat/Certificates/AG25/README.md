# A weighted cover bound for the pinned 25 by 30 table

These files give a finite proof of the inequality in OpenGoat task `d456540d4340`. The bound holds for every admissible incidence symmetry and every allowed set of real cover weights. The argument combines a finite integer calculation with the summation argument below.

The Lean proofs on this branch reduce the weight construction to eleven groups of propositions. Each reduction is conditional. The calculation here supplies the weights and checks their inequalities in Python. Formal proofs of those eleven groups in Lean remain open.

| Rows in the support | Number of supports | Data | Lean reduction |
|---|---:|---|---|
| 4 or 5 | 1,083 | `short01.txt` through `short16.txt` | [Four arc cases](../../OG/Split/Sdeabb6f08adb0fdc012026604afd36a3.lean) |
| 6 | 571 | [Twelve six-row tables](../AG3133) | [Four lists of masks](../../OG/Split/Sba7e52be856c1278fd74d8084584b724.lean) |
| 7, 8 or 10 | 403 | `long01.txt` through `long06.txt` | [Three column counts](../../OG/Split/S0b5f2e041ab123795e14841227338941.lean) |

## Reproduce the result

Run `python verify.py` in this directory with Python 3.10 or later and NumPy installed. Keep the adjacent `AG3133` directory in place. The calculation runs offline without a solver. To check a single group, pass `--branch short`, `--branch six` or `--branch long`.

```text
Verified 2057 supports and 360907 closed row sets
Rectangle inequalities 742385699
Minimum mass 5044 maximum rectangle weight 16383983/32768
```

Each record encodes a row set by a bit mask, a positive denominator and 476 integer numerators in lexicographic order on the fixed residual set H. Indices start at zero. The verifier reconstructs H directly from the 25 masks and the three fixed rectangles. A zero bit in a row mask marks a permitted cell. Prices outside H are zero.

## Completeness of the list

For a row set U write C(U) for all columns permitted on every row in U and R(U) for U × C(U). Its closure consists of all rows permitted on every column of C(U). A closed set is exactly an intersection of column supports. Starting from the full row set and adjoining intersections with each successive support enumerates all 360,907 possibilities.

The gain is the size of H ∩ R(U). Of the closed sets, 2,057 reach gain 48. The counts for 4, 5, 6, 7, 8 and 10 rows are respectively 520, 563, 571, 344, 34 and 25. The verifier checks the small arc cases again by direct enumeration of all row sets of size four or five.

Closure preserves the columns and cannot decrease gain. For each eligible closed set, the verifier removes each single row while holding its column set fixed. The largest remaining gain is 45. A proper subset with that same closure omits at least one row and has exactly those columns, so its gain is at most 45. Thus every set of gain at least 48 is closed. All these supports avoid row 10. Exactly 101 also avoid column 8. This yields the count requested in `0eefd261f035`.

| Gain | 48 | 49 | 50 | 51 |
|---|---:|---:|---:|---:|
| Supports avoiding row 10 and column 8 | 37 | 38 | 13 | 13 |

## Price checks

For each U, the verifier requires exactly one record. After division by the denominator, its prices p lie in [0,33], vanish on R(U), and sum to at least 5044 on H. It checks that every closed rectangle has price at most 500. The sums use membership masks on blocks of eight cells. The largest possible numerator sum is 476 × 33 × 1,000,000, safely within signed 64-bit arithmetic. Floating-point optimization was used only to discover the records.

## From prices to the real inequality

Write E = H ∖ R(U). Let σ and τ be the allowed row and column permutations. Take any permitted cover rectangle A × B. Its inverse image under (σ, τ) is a rectangle, all of whose cells are permitted by the stated implication on incidences. If V is its row set, its columns belong to C(V). Enlarging V to its closure gives a closed rectangle containing the entire inverse image. Its nonnegative price is therefore at most 500.

Multiply the demand inequality at each cell e of E by p(e) and sum. For nonnegative d the left side is at least 5044 d. Interchanging the two finite sums bounds the contribution of the cover rectangles by 500 times the sum of their weights. The price ceiling 33 bounds the loss contribution by 33 times the sum of the losses, since (σ, τ) is injective and all losses are nonnegative. Together these give

```text
5044 d ≤ 500 ∑ₐ wₐ + 33 ∑ₑ loss(e).
```

In particular, at unit demand and zero loss, ten rectangles of unit weight fall short. The estimate applies simultaneously to every symmetry allowed by the hypothesis.
