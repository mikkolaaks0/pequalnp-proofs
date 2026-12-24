# An exact charge list for a pinned opening

The witness for OpenGoat `7019b1d35640` uses only allowed cell predicates of multiplicity one. No row or column charges are needed.

Let A and B be the specified blocks with row sets {0,1,5,6,13,23} and {1,3,7}. Use the prescribed third rectangle r with rows {0,20}. The independent mask test checks all three column sets. Removing these blocks from the 600 allowed cells leaves a set E of 475 cells.

There are 360,905 nonempty maximal clear rectangles. Generate all intersections of the 25 clear column masks and take all rows avoiding each intersection. Every maximal rectangle occurs since both sides are closed. Exclude the blocks with six rows and nine columns. Also exclude a block with row 0 and column 1 if its row mask is less than 1,048,577, the code of r. These conditions are precisely the predicate P on maximal blocks. This leaves 353,493 candidates.

## Constructing w

For every cell x in E in row-major order make an entry of w. Its predicate is membership of x in the box of the argument, its multiplicity is one, and its price is the corresponding coordinate of the second record, called root in the code. Each entry satisfies ok. None of A, B and r contains x, so f w [] equals the sum of the prices, exactly **1,441,858**.

Let H(u) be the root price on the box of u. The definition using truncated subtraction gives f w [u] = 1,441,858 − H(u). Consequently the displayed condition in the question is equivalent to 11 H(u) ≥ 1,441,858, or H(u) ≥ 131,078. The verifier tests the original inequality itself. It finds **1,608** eligible u passing the test.

## Constructing y

For each such u read the next vector in increasing row mask order. Set y to its first 600 coordinates on allowed cells and zero on all other pairs. The checker verifies that it vanishes outside E minus the box of u and that its total is at least 10,000,035, strictly above ten million. Every maximal t satisfying P has cost at most 1,000,000. The 568,416,744 integer comparisons include t equal to u when eligible. Thus the same vector works for all t for each fixed u.

The optional initial fractional cover bounds are 10.799111992 and 10.799112493. They concern only maximal blocks satisfying P. The former follows from the first record with load cap one billion, and the latter from the accompanying mixture of 463 blocks with each required cell covered at least one billion times.

## Verification

Run `python -B PriceColumnHJ.py` with assertions enabled in Python 3.10 or later. Keep [PriceColumnHJ.py](PriceColumnHJ.py), [RowEight.py](RowEight.py) and [PriceColumnHJ0.xz](PriceColumnHJ0.xz), [PriceColumnHJ1.xz](PriceColumnHJ1.xz) in the same folder. The checker uses only the standard library.

After XZ decompression each part consists of four equal byte planes from low to high. Interleave them and concatenate the parts. The SHA-256 digest is `274839b3e372424f7480ed7bc549061cc834bac876d42a70ff6cb0a75a034e07`. Each record contains 655 little-endian 32-bit unsigned integers. Positions 0 through 599 correspond to allowed cells. Positions 600 through 654 are zero for price vectors. The first two records store the fractional lower bound vector and root vector. The next two store pairs of masks and multiplicities with zero padding. The remaining records give the vectors y. A bound on the largest price guarantees carry-free packed addition in the load tests.

The [Lean reduction](../Research/PriceColumnHJ.lean) checks that the price list uses admissible predicates and that the original threshold follows from the integer tests. It applies with P there denoting maximality and the condition P here together. The enumeration and its numerical data have yet to be formalized.
