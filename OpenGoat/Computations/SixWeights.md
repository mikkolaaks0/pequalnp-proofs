# Six rectangles through one point

For OpenGoat `4e5541c4b553`, every list satisfying the stated hypotheses has **w = 30**. Exactly two nonparallel columns have multiplicity four. Each other column free at row zero occurs once. The existential conclusion holds with **binary prices**. One can give unit price to every free cell outside the six rectangles except at most three cells. This is a finite computational proof. The classification and the numerical checks have not been formalized in Lean.

| Common cap k | Representatives |
|---|---:|
| 44 | 281 |
| 45 | 414 |
| 46 | 9 |

The same price vector for a representative works for all 8,160 permitted images of the two openings. The smallest value of the residual price minus 6k is 1. In 584 of the 704 cases no deletion is needed. The stored witnesses delete one cell in 100 cases, two in 19 and three in one.

## Reproduce

Run `python -B SixWeights.py` using Python 3.10+ with assertions enabled in this folder. The files are [SixWeights.py](SixWeights.py), [SixWeights.json](SixWeights.json), [SixShape.py](SixShape.py) and [RowEight.py](RowEight.py). They use the standard library. Run `python -B SixShape.py` for intermediate counts by shape. The [Lean lemmas](../Research/SixShapes.lean) check the integer determinant test, the use of an upper bound in that test, relabelling a sum and the passage from cardinalities to bounded prices.

## From the quadratic hypothesis to five patterns

Use the supplied incidence masks. In coordinates (x,y) = (i mod 5, floor(i/5)), column 5a+b has equation x−ay=b if a<5 and y=b otherwise, modulo 5. The script checks this against all masks. A rectangle is determined by its columns, with its rows the points on none of those lines. It must also have all common clear columns of those rows.

Write c for width and h for height. For any block through zero, 1 ≤ c ≤ 24 and 1 ≤ h ≤ 20. The union of c lines covers at least 5c−C(c,2) points, plus one per parallel pair. Dually h points meet at least 6h−C(h,2) lines. Together with hc<54 these integer bounds give hc≤50. Only dimensions (c,h)=(5,10) and (10,5) can attain 50. In particular a (5,10) block has five distinct directions. All the divisions of K=133855722000 by possible heights are exact. Thus f≥Kw/50, where w is the sum of widths.

Let A₀=59491432000, T=107322543328, and let Xⱼ be the column vector with entries 14 on free cells and −51 otherwise. A block vector is the sum of its Xⱼ. Let G sum all six block vectors and write S=‖G‖². The hypothesis applied with all coefficients one gives

    (T−f) S > A₀ (14w)².

In particular f<T and 30≤w≤40. The dot product of columns j,k is 25 + 21125 [j=k] − 4225 [same direction]. The script also checks this directly. For the 24 lines avoiding zero, write eⱼ for their multiplicities less one. These are integers from 0 to 3, with sum w−24, and e₁=3. If P sums eⱼeₖ over unordered distinct parallel pairs, then

    S = 25w² + 101400 + 8450(w−24) + 16900 ∑ eⱼ² − 8450 P.

First drop the nonpositive last term. The strict test leaves just the following (w, positive excesses) possibilities.

    (30,33)  (30,321)  (31,331)  (31,322)  (32,332)

The checker restores P for each distribution among directions, and enumerates shape multisets using at least three area-50 blocks. It rejects a shape if some direction needs more occurrences than the sum of its six direction bounds. This leaves only patterns in which the excess lines have distinct directions.

## Integer tests on the survivors

For a block X of width c put D=⟨G,X⟩ and let E be any upper bound for ‖X‖². If dᵣ counts its lines in direction r and e(r) sums excesses in that direction, then

    D = 25cw + 4225 (c + 5 ∑_{j in X} eⱼ − ∑ᵣ dᵣ e(r)).

Put t=T−f. On vectors xG+yX the quadratic form t‖g‖²−A₀g(0)² is nonnegative for integer x,y, including the zero vector. Repeated blocks cause no problem since arbitrary slot coefficients can be averaged within each equal block and denominators cleared by a common multiple. Testing x equal to the negative middle entry and y equal to the positive first entry of the two by two matrix gives

    (tS−196A₀w²)(tE−196A₀c²) ≥ (tD−196A₀cw)².

For excesses 321 the five (5,10) blocks have D in a short arithmetic progression, with no possible value passing this test. For w above 30 the surviving patterns have two lines of multiplicity four. At least two of the six blocks contain both. Apart from the exceptional shape handled below, a test on 2G−X with one such block of width at most five gives a contradiction. The lower bound for D used here counts each repeated direction at a cost of at most three per parallel pair. These inequalities are evaluated in `reject_small_shape`.

In the exceptional case w=31 there are five (5,10) blocks and one (6,8) block. Each of the two heavy directions occurs seven times. Each pentagon therefore uses both directions and the remaining block uses two lines of each. Two pentagons containing both heavy lines fail the test on 2G−X−Y. They would share at least four directions and either two or three lines. Both possibilities are checked. Consequently the (6,8) block and one pentagon contain both heavy lines. Each of the other four pentagons uses one of the four unused lines in the two heavy directions. Enumerating their remaining lines with exactly one repetition yields 28 cases. Each fails a direct quadratic test with coefficients 4,2 and a permutation of 4,4,5,5.

## Exhausting the six-tuples

The two nonparallel heavy lines can be taken to columns 1 and 6 by a linear map fixing zero. This applies also to the preceding exceptional case. For a second heavy line L(x,y)=b with b nonzero, use (x,y) ↦ (x,x−L(x,y)/b). Every such relabelling and the involution swapping the heavy lines are checked against the incidence masks. Permuting positions does not affect any hypothesis or the conclusion.

In the remaining case w=30, S=478800. For each block let a count its heavy lines and b count all its lines in the two heavy directions. The totals are 8 and 14. Now D=4975c+12675(5a−b). Balancing b across two directions and c−b across four minimizes the sum of squared direction counts and therefore gives an upper bound for E. Also h≤(5−floor(b/2))(5−ceil(b/2)). The profile and determinant tests give 35 profile multisets from 26 shape multisets. All compatible closed blocks are generated by subsets of the heavy lines, the other six lines in their directions, and the remaining sixteen lines. Selection permits repetitions and requires each ordinary line exactly once.

This gives 4,078 tuples. For each rejected tuple the checker constructs an integer coefficient vector, averages any duplicate positions with common scaling, and directly verifies a positive norm and a failure of the strict inequality. There are 1,408 remaining tuples, or 704 after swapping the two distinguished lines. For the desired upper bound it suffices to retain every possible tuple, even if a test were to retain additional ones.

## All images and binary prices

An incidence-preserving pair of injections is bijective. Its point map sends lines to lines, preserving parallelism by disjointness. Compose it with an affine map to fix the origin and the two coordinate unit points. Their images are noncollinear, so this is possible. The coordinate directions then force the map to be (φ(x),ψ(y)). The diagonal fixes φ=ψ. Its parallel through (0,1) forces φ(x+1)=φ(x)+1, and hence the map is the identity over the prime field. The line map is determined by the point map. Thus the 12,000 affine maps suffice. Exactly 8,160 keep zero outside the two opening row sets.

For each sorted tuple of column masks the JSON value stores k and the deleted cells, encoded by 30i+j. Put price one on the remaining free cells outside the tuple and zero elsewhere. All 262,170 eligible closed boxes are accounted for. A box of area at most k needs no test because prices are binary. The verifier checks 37,950,880 larger boxes and 5,744,640 opening images. If Y is the support, the image of the opening union O removes exactly |Y ∩ O| units. The script checks |Y|−|Y ∩ O|>6k simultaneously for every O.

Finally pull the price back through the normalizing incidence bijection. Every test rectangle maps to an eligible rectangle of the same size, and composing an opening map with the normalizing map preserves its admissibility since zero stays fixed. All required sums are unchanged.
