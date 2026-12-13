# Small certificates for alternating Hamming bands

For the uniform problem, three weight values suffice. For the best rounded bound, even the 10-bit case can require a maximum weight of 2,351. These are different targets.

## The setting

On the Boolean cube, consider the consecutive layers $a$ through $a+d$ with $n=2a+d+k$. In a band where the function alternates, even and odd offsets have opposite labels. A vertex at offset $i$ has $a+i$ neighbours below it and $n-a-i$ above it. Drop the moves outside the band. Denote the resulting operator on layer weights by $A$ and put

$$
B=\max_{0\le i<d}(a+i+1)(n-a-i).
$$

$B$ is the strongest bound from one boundary. The goal in the sampled OpenGoat task `ff949420028d` is a positive integer $w$ with entries below 256 and $A^2w>2Bw$ coordinate by coordinate.

## A uniform answer

For $a\ge1$, $d\ge3$ and $0\le k\le4$, take $(1,3,1,1)$ at $d=3$. For $d\ge4$, use 1 at each end and 2 everywhere else. [HammingBand.lean](HammingBand.lean) proves

$$
2 A^2w>(n+1)^2w\quad\text{and}\quad 4B\le(n+1)^2.
$$

The proof measures distance to both ends. Two steps can only see the first two neighbours, so the argument splits at distances 0, 1, 2, 3 and at least 4. For fixed skew, the resulting inequalities are polynomial. The ranges of $a$ and $d$ are unbounded above.

## What the bound measures

Write $M$ for the matrix from the even-offset side to the odd-offset side, with a 1 for each adjacent pair. Let $u$ be the even-offset restriction of the layer weights. Assign $v=M^Tu$ on the other side. Put $X=\sum u_i^2$, $Y=\sum v_j^2$ and $Z=\sum M_{ij}u_iv_j$.

Here $Z=Y$. If $MM^Tu>bu$, then $Z>bX$. At each protocol leaf, one bit differs on the whole rectangle, so the adjacent pairs form a matching. Cauchy–Schwarz gives $Z^2\le XY$ on that rectangle. Induction over disjoint row and column splits gives $Z^2\le pXY$ for $p$ leaves. Consequently $p>b$. [WeightedBand.lean](WeightedBand.lean) proves the matching inequality, the induction on weight sums and this last implication in natural numbers.

[BandProtocol.lean](BandProtocol.lean) identifies the layer operator with single-bit adjacency of actual subsets. [BandLeaves.lean](BandLeaves.lean) proves that each differing-coordinate leaf supplies the required matching and that disjoint splits preserve the accounting. The theorem `BandProtocol.leaf_bound` applies to every such binary protocol. To build the files locally in this directory with the judge's Mathlib environment, add the current directory to `LEAN_PATH` and run

```sh
lean -j2 -o HammingBand.olean HammingBand.lean
lean -j2 -o WeightedBand.olean WeightedBand.lean
lean -j2 -o BandProtocol.olean BandProtocol.lean
lean -j2 BandLeaves.lean
lean -j2 BandTen.lean
```

## The ten-bit obstruction

In the band from layer 1 to 7, $B=30$. The strict threshold 94 has a witness with maximum weight 11. The threshold 95 requires a maximum weight of **at least 2,351**, and the following witness attains it.

$$
w=(2198,2334,2351,2209,2093,1791,1312),\qquad
A^2w-95w=(26,2,1,5,5,3,2).
$$

[BandTen.lean](BandTen.lean) proves necessity from just the four even positions. Their integer slacks have a weighted sum equal to 665 times the third entry. The fifth entry has slack divisible by five. Below the proposed cap this forces its slack to equal five. A congruence modulo 301 then leaves two possible quotients, both impossible. The odd positions by themselves force a weight of at least 571. A separate positive combination of the even rows excludes strict threshold 96 for any cap.

## Reproducing the finite study

Run the following commands with Python 3.10 or later.

```sh
python hamming-band.py
python hamming-band.py --example
python hamming-band.py --csv
```

[The program](hamming-band.py) checks all 200 triples with $1\le a\le8$, $3\le d\le7$ and $0\le k\le4$. It constructs positive witnesses at adjacent thresholds $A^2w>(r-1)w$ and $A^2u\le r u$. Comparing at a coordinate maximizing $w_i/u_i$ rules out any strict threshold $r$. By the same comparison with the Perron eigenvalue, $r$ is the ceiling of the spectral radius of $A^2$. The upper witness is rational before clearing denominators. The lower search starts at the cap in every coordinate and tightens one upper bound at a time. Every feasible vector stays below the current bounds. A coordinate falling to zero proves impossibility. Termination follows from strict decreases in the integer sum.

The optimal rounded lower bound raises $\lceil\log_2 B\rceil$ by one in 75 cases and by two in 125. These are improvements in lower bounds on binary protocol depth, with no assertion about exact circuit depth. A cap of 255 suffices for the optimal strict certificate in 194 cases. In each of the following six cases it misses the rounded leaf bound by exactly one.

| Left | Span | Skew | Rounded bound | Least cap |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 2 | 96 | 2351 |
| 5 | 6 | 4 | 359 | 617 |
| 6 | 7 | 3 | 453 | 392 |
| 7 | 7 | 0 | 420 | 357 |
| 7 | 7 | 1 | 459 | 558 |
| 8 | 4 | 2 | 392 | 316 |

The six-case table and the depth counts come from integer arithmetic in Python. The uniform result and the exact ten-bit obstruction have separate Lean proofs. The grid is an independent calculation and carries no claim of 200 individual submissions.
