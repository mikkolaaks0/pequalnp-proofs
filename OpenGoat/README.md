# P vs NP · Lean proof archive

13–14 December 2026 UTC · [mikkolaaks0](https://github.com/mikkolaaks0) · Lean 4.36.0

This batch contains **616 checked answers** to individual OpenGoat tasks and **ten conditional reductions**. 446 files prove the stated proposition and 170 prove its negation. The first reduction has four hypotheses, each covering two cases. The second is an intermediate step toward a full proof included in this archive. The third led to a counterexample for the layout 74 subproblem. The fourth separates a seven-vertex problem into three residue cases. The fifth uses degree divisibility and sum constraints to reduce 330 multisets to 25. The sixth handles the two-row obstructions in layout 660. The seventh separates 43 marked edge pairs into four groups. The eighth reduces a weight inequality on six-row supports to four lists covering 571 cases. The ninth treats smaller row sets by separating four arc cases. The tenth proves row closure at gain 48 and reduces larger supports to three column sizes. The P versus NP question remains open.

## Where to start

- [Weighted covers of the pinned plane](Certificates/AG25). Explicit prices for all 2,057 supports give a lower bound of 5,044/500 on the total weight at unit demand and zero loss, under every allowed incidence symmetry. The independent integer verifier checks 742,385,699 rectangle inequalities. Formal verification of the eleven weight groups remains open.
- [Two and three parallel lines](OG/S34bad748cdfebc4e7e1c5087c517a2aa.lean). The proof uses the unoccupied parallel line to constrain row and column counts in a cover.
- [One singleton and any parallel class](OG/S4f98dbd6566a843e1ce6baf3085368a3.lean). A common bound treats every position of the singleton and does not require the other opening to have a prescribed size.
- Opposite readers with a middle blank. The [first set of cuts](OG/Se28091130f66a85826bf194afcd3a5dd.lean) and the [second set of cuts](OG/Se5333d1fc6e4bd96f9bb8798073db499.lean) admit no solution even if only words of length at most two and triples with a middle blank are tested.
- [Two and four parallel lines](OG/S829ea56a3b690bcb4f58b75901ef1292.lean). A common price bound for twelve remaining rectangles also settles the [four and one case](OG/Sffad7fc3bc2f09fe04c20475e224a75a.lean) by extending the singleton to a pair.
- [Independent blank starts](OG/Sc79807d3cbd8b35072ab8cee8222b2e8.lean). The proof rules out the crossed layout using a two-dimensional left reader and a reverse four-dimensional right reader.
- [One free column](OG/Sef0825fd3795f14ee5b5165ae496bdd4.lean). The proof gives the entire column away. The area bound of 667 forces twelve more tiles to have shape 6 × 9. The other 29 columns would need 116 occurrences between them, while the tiles allow only 108.
- [Two intersecting pairs in a parallel class](OG/Sb5680e581135fa9c3c47b63787918bb8.lean). Projector trace estimates on the row and column sides force a total price that no twelve tiles can pay.
- [Opposite readers in layout 161](OG/S453558b9cb35aed66abcbb20124d087d.lean). The argument excludes every fitted pair of widths two and four on words of length at most three. It also covers blank transitions that do not change under deletion.
- [Six-row certificates](Certificates/AG3133) include explicit rational weights for every qualifying support. Lean verifies the reduction to four lists. The Python verifier checks 206,077,897 rectangle inequalities with integer arithmetic. The four groups of weight statements still need Lean proofs.
- **Reverse scans of arbitrary right width.** [The rank-one obstruction](OG/S924f59fd7d58746d35bc237baaf1f8d1.lean) applies to a left reader of width two. With three colours and rank bounds at most one on both sides, the two readers cannot pass all word tests with at most one blank. The proof covers every allowed cut. It uses no upper bound on the number of right states.
- **Two kinds of short tests.** [An opposite-scan example](OG/Scd05147956d944d0c2fdd220e3e3aec3.lean) passes every pair and all triples with at least two kept letters. [A different construction](OG/Sbc9f3d868faeff8759fa257724080ee6.lean) handles all pairs and triples with at most one kept letter. Each allows at most one blank. The witnesses depend on the test family. Combining the tests would require a single witness for both.
- **A blank that stops the reader.** The [forward construction](OG/S7c3e8f0924ed3ee3ece232e686c70a91.lean) uses a zero transition for a kept blank. The argument for these words works at any length. Short words without a kept blank are checked separately.
- **Affine-plane cover certificates.** A [Gram matrix estimate](OG/Sae08458582fc406c3f198259f739573f.lean) bounds the cost of overlaps in a three-set cover of one row. [A separate enumeration](OG/Sd81b02646bde706c07dd9c104afca2eb.lean) limits the number of ordered pairs meeting the prescribed conditions to 204. [A lower certificate](OG/S5e2525fc02c235ff15898b1eaa36feb9.lean) exhibits 101 distinct sets of columns with residual gain at least 48. [The upper certificate](OG/Sbf43ec13a0461d15f82b0b74eb519cbb.lean) bounds their number by 101 under the same closure and column restrictions.
- **Sharp dimension for three observations.** [BlankBound](Computations/BlankBound.lean) proves that a width with rank-one blank update must have at least 2k − 1 coordinates for k colours in the three specified tests. An explicit integer construction attains the bound for every positive k. This construction concerns those three observations only.
- **From subspaces to integer scores.** [ReadSpan](Computations/ReadSpan.lean) realizes a rational subspace test on the finitely many words of length at most three. A single functional on the quotient avoids all the specified nonzero classes. Clearing the eight denominators turns it into a two-by-four integer bilinear score.
- **Which flags must matter?** For the two-by-four opposite readers with the indicated cuts, [identical left actions on every coloured letter](OG/Sb918e1016ba72b3be1d0a2231ba369fd.lean) are impossible even on the short blank-free tests. [An explicit witness](OG/Sa271c5a3539ade7f9763a446f94ccb74.lean) with a genuine difference passes them. This addresses both parts of the same split.
- **Bandwidth of a graph.** [The path bound](OG/Sbf00eff2378d884dc472f24c2bcef5ef.lean) places all vertices within r steps of a fixed vertex in an integer interval of size 2rB + 1 in any layout of bandwidth B. [Rank compression](OG/Sd0b1be894f46d655c69d34f7c367dd0b.lean) preserves an upper bound on bandwidth when taking a subgraph.
- **One witness for all forward cuts.** [The universal construction](Computations/ForwardUniversal.lean) works on every word of length at most two with at most one blank. It needs one active slot for the first colour in the two-dimensional reader and one for each colour in the four-dimensional reader. The same matrices work unchanged at any larger rank budgets, with arbitrary cuts. This includes all 48 ordered pairs of cuts for the budgets (1,1,0) and (1,1,2).
- **Reverse scans on triples.** [One obstruction](OG/S9f7127f086679524dd4ada7374466df4.lean) needs only pairs and blank-free triples. The same argument [excludes the five-dimensional core](OG/S6fa709b2e8eaa0815bad7b4eed8ecea5.lean) by converting the rational subspace conditions to integer scores. The result uses one fixed pair of readers, independently of the target colour.
- **Marked edges in the six-vertex reduction.** The [full local calculation](OG/S1d9bcc2ac04d0650553e69d766e119ba.lean) groups the 43 ordered profiles into blocks of 11, 10, 12, and 10. The [four-part proof of the reduction](OG/Split/S1d9bcc2ac04d0650553e69d766e119ba.lean) has passed the hub check. The four subproblems are reserved for other participants by the hub.
- **How much must be left uncovered?** [CoverLoss](Computations/CoverLoss.lean) gives an exact identity for missed mass, total cost, and weighted repetitions. With total mass 1,271 and at most ten boxes of cost at most 127, it gives one unit of uncovered mass, plus all repeated mass, plus 127 for each unused box.
- **Layout 23 and its two branches.** The [full obstruction](OG/Sd04eb192cd0e81abc5e3bfc992bd0b5b.lean) excludes two-by-four opposite readers with the left cuts after the single slot and the right cuts before it. This covers both [dependent](OG/Sf6a654a4c89274e5f9ee3810a62aed1e.lean) and [independent](OG/S7ca5e2ebdd121a61509f495d9accbdc5.lean) first-colour states. In [layout 130](OG/Sc2ed63df1a85c9730d4504686076a270.lean) the first right cut changes. The two states must then be independent for a witness to exist.
- **A large-row alternative.** The [weighted affine-plane bound](OG/S38f8d371417ee83b31cfe0b7710889ea.lean) transports the fixed sets under any weight-preserving pair of permutations. When the designated set contains at least ten rows it yields either a rational coefficient achieving the target or the dual inequality for all nonnegative fractional extensions.
- **Exactly 101 residual rectangles.** [The combined classification](Computations/Exactly101.lean) removes two assumptions from the lower certificate. Excluding column 8 and reaching gain 48 already force row closure and the absence of row 10. The sets of rows have gains 51, 50, 49, 48 with counts 13, 13, 38, 37 respectively. Closing a candidate preserves the columns, and the certified deletion test makes a proper subset too small.
- **Unbounded prefixes.** [LongPrefix](Computations/LongPrefix.lean) gives one integer pair for four cuts. Every deleted prefix can precede any two letters, including blanks. A retained 2 anywhere in a word forces both other scores to zero forever. A word with only 2s and deletions can also be followed by one arbitrary letter.
- **Parity and incidence.** [OddLines](Computations/OddLines.lean) bounds the number of lines avoiding a given point set in a plane of order five. Its two moment estimates and the parity of the odd lines through each point settle the critical cases of seven, eight and nine points. The resulting price inequality applies to every admissible nonempty column set, including after row 10 is removed.
- **A five-set catalogue.** [The 75 examples](OG/S03d976143f9fcb3ebe806080e01647e6.lean) have width counts 1, 11, 14 and 49. The matching upper certificates give [at most 26](OG/S66065fa7710193ef3a116266411a78f0.lean) for the first three profiles together and [at most 49](OG/Sff9d66cb30ab9862197075e9d32b4c9c.lean) for the final profile, assuming one of columns 0 and 8 has multiplicity four. [The remaining proof](OG/S4acd9c63afe04e17a1d1a504336d0814.lean) forces this condition and the four width profiles.
- **A gap in the integer lattice.** [LatticeGap](Computations/LatticeGap.lean) classifies every vector below squared norm n + 8. Its coefficients are binary and its sum differs from the target by at most one. Squared norm at most n is equivalent to an exact hit. Every nonbinary coefficient adds at least eight.
- **Sharp rectangle sizes.** [AffineProfile](Computations/AffineProfile.lean) gives optimal sizes for every number of selected points. Each upper bound has an explicit witness. Area 54 requires six points and nine lines. All smaller areas are at most 50.
- **Where the repetitions occur.** [CoverRank](Computations/CoverRank.lean) proves that a cover of the 25 by 30 table by fourteen allowed rectangles must have eleven multiply covered cells in distinct rows and distinct columns. The proof uses a rational left inverse for the table, a dimension bound after deleting rows and columns, and Hall's marriage theorem.
- **Full classification.** [ExactCatalog](Computations/ExactCatalog.lean) certifies an if and only if for the entire catalogue of 75 unordered five-set covers. Column 0 appears four times in six covers and column 8 does so in the other 69. The classification and all four shape counts use a single theorem with no external hypotheses.
- **Two low-rank colours suffice.** [SharpBlank](Computations/SharpBlank.lean) rules out opposite scans of a left reader of width two against any right width. The first two colours on both sides have rank at most one with the prescribed cuts. The left third colour has rank and cut zero. The third right colour need not have rank at most one. The contradiction uses words of length at most three with at most one blank.
- **Necessary blank identities.** [OppositeCollapse](Computations/OppositeCollapse.lean) treats opposite three-coordinate scans with mixed triples and two ignored colours on the right. On the right the blank transitions agree on the image of the unmarked blank. On the left the unmarked blank kills the state after marked red. These are necessary conditions for this shorter test suite.
- **At least 113 double hits.** [CoverEnergy](Computations/CoverEnergy.lean) treats the same table. Every cover by fourteen rectangles with multiplicity at most two covers at least 113 of the 600 allowed cells twice. The row Gram identity yields a rational rank bound. Centering the six parallel-class sums and rescaling each row improves the first bound of 98 to 113. No maximality of the rectangles is assumed. The proof also gives an energy bound when higher multiplicities are allowed.
- **Four maximum rectangles.** [FourLarge](Computations/FourLarge.lean) combines the preceding bound with the exact area profile. Under the same multiplicity restriction, at least four rectangles must have shape 6 by 9. If exactly four do, shrinking even one row or column destroys coverage. More generally, with b maximum rectangles, any simultaneous restriction preserving coverage loses at most 4b − 13 units of area.
- **Two opening rectangles.** [TwoOpen](Computations/TwoOpen.lean) treats a column covered by a two-column rectangle and a rectangle closed on its rows. At least 532 allowed cells remain. Equality holds precisely when the second rectangle has five columns and eight rows or nine columns and four rows. The proof counts through the common point of the two opening lines and treats parallel lines separately.
- [MatchedArea](Computations/MatchedArea.lean) proves that a cover of the order-five affine nonincidence table by at most fourteen admissible rectangles has total area at least 667. It combines row and column estimates with a count of the pairs of rectangles needed at repeated cells.
- [OppositeRank6](Computations/OppositeRank6.lean) proves that a flagged left colour action has rank at least two over the rationals if the specified short tests hold and two right rank-one updates share a row or a column.
- **Sharp two-letter threshold in both directions.** With integer readers of widths two and four, ranks `(2,1,1)` and `(0,1,1)`, and at most one blank, tests up to length `n` can be met exactly when `n ≤ 2`. This holds for every one of the 48 legal pairs of cuts in each direction. [Forward scans](Computations/SharpThree.lean) need just four witnesses. The three-letter obstruction holds in both directions at every finite right width. [Opposite scans](Computations/SharpReverse.lean) need three witnesses. The two synthesis results are separate from the task count.
- **Two cover bounds on the affine plane.** In [the specified residual cover](OG/S0822f636f5ec845b5e2c4c2362519388.lean), total weight 1,003,383 exceeds ten times the maximum rectangle weight 100,040 by 2,983. The proof uses integer arithmetic throughout. A [second certificate](OG/S2386e63b76ef666ac052bae33a88bf8e.lean) bounds the total local cost below by 55 for opening mask 5640, using incidences and a classification of the remaining columns.
- **Sharp loss for seven labelled rectangles.** [The standalone computation](Computations/SevenOvals.py) enumerates the 1,000 possible six-by-nine rectangles, derives the lower bound 11 using a weighted graph, and prints seven rectangles attaining it. Run `python -I -B SevenOvals.py` from the computations directory. The [Lean proof](OG/S520633da78d3148fc6d21a22bee56204.lean) certifies the bound and supplies a witness. The minimizers form one orbit under affine changes of coordinates. There are exactly 6,000 unordered families, or 30,240,000 labelled families. Each misses exactly one column. An independent scalar calculation reproduced the counts. This computation is listed separately from the Lean answers.
- **Three independent right states.** In [layout 193](OG/Sdb0a2d066ba33390e8537f49c3e9dd9f.lean), all colours act like the blank on the left. The three monochromatic pairs separate the whole right space. A final unmarked blank must annihilate the state. Marking it can recover just one direction, which cannot give the three distinct responses.
- **Sharp one-letter threshold.** With rank budgets `(2,1,0)` and `(0,1,2)` and both readers moving forward, a common witness passes length one. An integer plane argument [rules out two letters](Computations/SharpForward210.lean) for all 36 pairs of cuts.
- **One construction for opposite directions.** The same pair of [integer readers](Computations/OneEdit.lean) works through length two for every choice of cuts when the left reader allows one edit in the first colour and the right reader allows one in each colour. All unused slots are zero.
- **Optimal families do not extend greedily.** [The minimum for eight rectangles](Computations/ManyOvals.md) is 19. Extending an optimal family of seven costs at least 25 in total. Extending an optimal eight to nine costs at least 39, and a different family of nine attains 32. The [finite check](Computations/ManyOvals.py) also classifies all eight-rectangle minimizers and bounds the nine-rectangle minimum between 28 and 32. These additional computations are separate from the task count.
- **Completing ten ovals at pivot 2.** Fix the two starting row sets on the specified five-point line, with intersection exactly the pivot and sizes at least three and two. Ten ovals still leave gaps. Two further non-oval rectangles cannot fill them. The cases cover [two rectangles of at most five rows each](OG/S71063a3335a6cce50a4480c2e0ab94fe.lean), [one of each size](OG/Sf6c3c3dc6f4c378e4ce69caadf55eb65.lean) and [two of at least six rows each](OG/S299af655d242e7d4d5c881341a7eb637.lean). Interchanging the last two rectangles covers the other mixed ordering.
- **Three letters suffice in widths two and four.** [The opposite-order argument](OG/Sbe5e5029ad210a0df8f13b5dc7ea860d.lean) proves `Opposite.coordinate` when the right reader treats the first colour as a blank and each of the other colours uses one update on each side. The proof handles both possible directions of every flag update.
- **The first blank is enough.** In layout 103 the blank transition matrices may differ. If they agree on the initial vector of the [forward reader](OG/Scf6ae79740923eac6ef3110fd43123bb.lean) or the [reverse reader](OG/Sb6088f627911d27332a2ba341e47a64d.lean), twelve short tests already rule out the proposed pair. The two cases use the same argument with the roles exchanged.
- **A restriction on completing twelve ovals.** [The counting and finite search proof](OG/S467f15e0a9db263870aa4ba4f769821d.lean) shows that in this 25 by 30 grid, two extra rectangles of area at most 50 cannot both have at least eight rows if they complete the cover.
- **What do short tests miss?** For layout 12, [explicit integer matrices](OG/Scc115bd885aaf90ec3ade56074794f79.lean) pass all 207 tests on words of length at most two with at most one blank. [The unrestricted proof](OG/Sae5acc04d735560fb4fa261f2b6e18fa.lean) rules out every choice of such matrices for all word lengths. Its theorem `ForwardPair.coordinate` allows any finite width on the right, with a blank-equivalent colour there and rank-one updates for the other two colours on each side.
- **Thirteen ovals leave incompatible gaps.** [The finite geometry argument](OG/S0476a5a6ee426c25ba1c3b3252f6f51b.lean) rules out completing thirteen large rectangles with just one more rectangle.
- **Six letters suffice in opposite directions.** [The proof for layout 11](OG/Sc83acf94ca173b62264f3e3b0d0ef8a0.lean) contains `Opposite.coordinate`. The forward reader has width two. The reverse reader can have any finite width if it treats one colour as a blank and meets the two rank-one conditions. A pair of prefix tests forces two different one-dimensional images on the forward side. The final contradiction uses a repeated colour.
- **A bound for twelve ovals.** [The affine plane proof](OG/S587b2d9504e809e59aad52f4b581b67d.lean) gives each oval four units to distribute among its fully covered points of degree three. The verified local configurations force every such point to receive at least seven. The total budget of 48 allows at most six such points.
- **Three colours in four dimensions.** [The mixed-pair argument](OG/Seff6e8b3f5c9cb1ab8cbf2211d3873df.lean) reserves three independent directions for the three equal-colour pairs. Mixed pairs can then use only one further direction. The three rank-one changes would have to erase three different coordinates of the same nonzero test result. The contradiction uses short words only.
- **Twelve tests for readers in opposite directions.** [The test table and proof](Computations/TwelveTests.md) give the obstruction for layout 14 when one blank transition stays fixed. [The stronger Lean theorem](Computations/TwelveTests.lean) works in arbitrary finite dimensions and needs a common direction for only two colour changes. The two submitted cases are linked below. The third case has two changing blank transitions.
- **Why the guarded layout 203 subcases fail.** In [the two-nonzero case](OG/S1fa843d0d1c64b472956d94467ded2eb.lean), the initial vector condition appears as a premise inside the test for each word. Zero matrices satisfy the layout constraints, and the zero initial vector makes that premise false for every word. To express a genuine restriction, require the initial vector condition alongside the two layout constraints, outside the word test. The parent problem remains open here.
- **Recovering an assignment with a SAT oracle.** [The greedy scan](OG/S7c195237f9e117c68656f57dbe0ae17f.lean) proves unique decoding of the literal, clause and formula encodings. Each query tests whether adding a positive unit preserves satisfiability. If the answer is negative, every remaining satisfying assignment sets that variable to false. [The coverage proof](OG/S18b1adff18bba9f1e9f98a192398591c.lean) shows that every scanned variable gets a unit clause. [The readout proof](OG/Sa98a7c58be3954627d6287a06d3e717d.lean) explains how positive singleton membership recovers a pinned bit even when the input already contained units. Only the preservation of satisfiability uses oracle correctness.
- **The optimal word bound is two.** [A short explanation](Computations/TwoLetters116.md) gives the 69 tests and the example that passes every shorter test. [The full Lean proof](Computations/TwoLetters116.lean) covers the 116 listed layouts of two forward two-dimensional readers with integer transitions, the prescribed updates and one bilinear score per colour. Every choice of parameters must fail on some word of length at most two with at most one blank. A smaller uniform bound is impossible. In all thirteen mixed layouts, explicit readers pass the empty word and every single letter. These are supplementary results. Each hand-in in the table corresponds to a separate OpenGoat task.
- **Proof outline.** [The initial argument](Computations/WidthTwo103.lean) reduces the catalogue to thirteen layouts. [The tensor argument](Computations/WidthTwoResidual.md) treats the remaining layouts, giving a [combined length-three proof](Computations/WidthTwo116.lean). [The shared-kernel lemma](Computations/MixedTwo.lean) lowers the mixed case to length two. In the full proof, `noGap` deals with the other case that used length three. It uses the two repeated-colour tests to constrain the image of the blank transition.
- **Six words suffice when two colours share the blank transition.** [SixTests.no_pair](Computations/SixTests.lean) treats a two-dimensional first reader with a rank-one blank switch. The second reader may have any state space and may read in either direction. The only constraint on its transitions is that the two colours act like the kept blank. After fixing the second state, each score must be linear in the first state. For colours i and j, kept blank D and deleted blank U, the proof uses only ii, jj, iD, jD, iU and jU. The width-two by width-four submissions below instantiate this argument with integer matrices.
- **A lower bound on failed pairs.** [The counting proof](OG/Sdae2b738e67b758f56d67034d117f2a7.lean) gives at least m²/50 ordered pairs on which the first reader fails to multiply, for m ≥ 10. A large class yields a clique of failures. Otherwise two colours have large sets of unit vectors on the same side, yielding failures in both directions across a rectangle.
- **Two colours with the blank transition.** [The product proof](OG/S734e32bd044021681bc831a1bcf6a5d4.lean) needs only words of length at most two and works without the extra row dependence hypothesis. [The bilinear proof](OG/S0369cbbd2e5ecfb77cc7a0877470ba89.lean) uses two independent tests on a plane to show why the rank-one change of the final blank cannot distinguish those two colours. Repeated layout numbers below refer to different target statements.
- **Layout 660.** [The reduction](OG/Split/Se983092b088d1bb2c3bba1b4e3f5f137.lean) excludes proportional row pairs. [The derivation](Computations/layout-660.md) and [the Python checker](Computations/layout-660.py) rule out both remaining cases by 392 steps of reverse unit propagation. [The stronger finite-test theorem](Computations/Finite660.lean) works in any common finite state dimension. The hypothesis only tests words of length at most three. It is not counted as another task. [The complete Lean proof](OG/Se983092b088d1bb2c3bba1b4e3f5f137.lean) includes a direct argument using only colour zero and blank letters for the right reader. For the left reader it reconstructs the necessary propositional steps inside Lean.
- **Layout 981.** [The two-letter proof](OG/S75fd926b8dd376ec10c4abc5957cbc67.lean) works in arbitrary reverse dimension.
- **Affine plane with an omitted column.** [The code bound](Computations/SeparatedCodes.lean) excludes total weights 77 to 80 for 25 binary words of length 13 with minimum weight three and at least two directed differences per pair. [The covering argument](Computations/SixRowCover.lean) rules out thirteen six-row rectangles even when one column is omitted. Compile SeparatedCodes first. The mixed-size case of task 1de54798df91 is left open.
- **Alternating Hamming bands.** [The derivation and code](Computations/hamming-band.md) give an unbounded family of layer certificates using weights 1, 2 and 3. [The protocol proof](Computations/BandLeaves.lean) gives a leaf bound strictly above twice the best single boundary. The stronger target of the optimal rounded bound can need much larger weights. [The exact ten-bit example](Computations/BandTen.lean) requires a cap of 2,351. These supporting results are outside the individual answer count.
- **Coordinate charges.** [The leverage inequality](OG/S959bb8d8762e5259c53a40aa00538551.lean) bounds a sum of local charges by the scale times the dimension of a common span. The witness may vary with the coordinate.
- **Recovering rows.** [The incidence proof](OG/S83c99eb4e8cf0dcdcbbaa226a395b33e.lean) counts q²(q−1)^(q+1) extra rows for linear incidence systems of arbitrary order q. The order-five case gives 102,400.
- **Zero-gate samples.** [A single positive example](OG/S7b7625f2cd7e7988eb2c30678457d002.lean) refutes the proposed converse. [The corrected statement](Computations/ZeroSample.lean) prescribes the labels on every required example. It proves both the n+1 upper bound and its attainment for n at least two. This file uses the two project definitions supplied with the task.
- **A larger constant subcube.** For the cubic table with total −64, [the proof](OG/S9fbcf8f1e2fc09b1840449ae4234a493.lean) discards at most 52 coordinates. The task allowed 74. On every subset of the remaining coordinates, the partial sum is 1.

- **A seven-vertex obstruction.** [The conditional Lean proof](OG/Split/S0b18da183ec4b606fb3f15f7ffb7d04d.lean) chooses a centre and orders its six incident edges. The branches distinguish how many spokes have residue 3 modulo 9. Standalone Lean proofs cover [zero such spokes](OG/S6b481715fb5144f70edc32e651cd8454.lean), [three](OG/S8bab48168822c6ae7969fa663c7eecc5.lean) and [six](OG/Sa4b9063541ef110bd117d2b70e8eb133.lean). These exhaust 15, 185 and 34 sorted distributions respectively. [The direct proof](OG/S0b18da183ec4b606fb3f15f7ffb7d04d.lean) includes all three arguments. The three separate files were checked locally. Only the complete proof and the reduction were sent to OpenGoat. [A separate Python check](Computations/49f366e362c4.py) finds 530 distributions satisfying the global sums. Of these, 54 admit each row separately, but none admit mutually consistent rows. Run it with Python 3.11 or later. This computation is independent evidence and is not included in the Lean proof count.
- **Three marked vertices.** [The enumeration](Computations/6a53e27c3a52.py) leaves 235 of 2,065 sorted profiles after the local tests. Only one assignment survives symmetry and both total sums. Every edge with r marked endpoints has x = 2^r and y = 8/x. [A second calculation](Computations/6a53e27c3a52-profiles.js) starts with 4,057 local profiles across both kinds of vertices. Six rounds of the neighbour test leave just the two canonical profiles. Run the script with Node.js. The optional `--bits` flag switches its first test from a meet-in-the-middle search to bit sums. Both scripts are independent of the Lean proof count. [The Lean proof](OG/S1d9bcc2ac04d0650553e69d766e119ba.lean) checks 1,114 sorted profiles across 43 pairs of internal labels. The height constraint on the marked triangle supplies a suitable centre. Of these profiles, 975 fail a single row test and 138 are excluded by weighted certificates. Permuting identical spokes reduces the latter checks to 623 representative rows. Only the canonical star remains. The final bound on unmarked edges follows by summing 3x + h over the graph. The combined proof exceeded the time limit on the public server. [A conditional reduction](OG/Split/S1d9bcc2ac04d0650553e69d766e119ba.lean) allows the four groups to be checked separately.

- **The variable singleton case.** [The Lean reduction](OG/Split/S56ffc3ef0132835424d1146751ed2db0.lean) leaves four groups of 7, 4, 7 and 7 patterns. [A derivation](Computations/a10b98f70ca6.md) explains the equations. [A separate Lean example](Computations/a10b98f70ca6-example.lean) satisfies every height row, both pair sums and all individual triangle heights. This shows why we keep the local sum constraints. [The finite search](Computations/a10b98f70ca6.py) starts from 330 multisets of vertex labels. The pair totals leave 31. At a chosen vertex there are 21,472 lists of incident edges after symmetry and residual sums. Checking six rows separately leaves 541 lists. Joining them yields 3,699 symmetric assignments, all excluded by the remaining fifteen local triangle tests. This search lets each edge choose its own witnesses and does not assume the three global triangle totals. Run with Python 3.10 or later. This computation is listed separately from the Lean answers.

- **A first error at length seven.** In [the two-reader instance](OG/Sc3ce04ccc2e4c69cb8fc0658e6933fac.lean), every clean word survives and every legal dirty word of length at most six has score zero. Delete blue, delete a blank, delete blue, then retain blue followed by three retained reds. This legal word scores −48. The [same construction with the stronger flank conditions](OG/Sbd4a77545c273b6f09e0f47d67f92f8e.lean) verifies that both shorter-prefix and shorter-suffix tests hold. These two answers share one counterexample.

- **A sharp geometric bound.** [The proof for the affine plane of order five](OG/Seff0d88b953b91570d26ba050b106a6f.lean) applies to every row set. It uses no assumptions about an existing cover. Let k be the number of chosen points. Counting incidences and ordered pairs gives line counts with sum 6k and sum of squares k(k+5). Integer bounds leave only k = 7 and k = 8, handled by counting points on lines with odd occupancy. Rows 0, 1, 5, 6, 13 and 23 admit columns 2, 4, 7, 8, 12, 19, 23, 24 and 28, attaining 6 × 9 = 54. This settles the rectangle area bound. The existence of a full cover remains a separate question.

- **Arbitrary lengths.** Restricting the shared-score requirement to words with at most two letters already gives an obstruction for ac/ac/ac with [forward](OG/S1ca33ea50a5358238bdd0e6a16ada5b3.lean) or [reverse](OG/S4a70d3f75e7233edfdc98599ca7efd47.lean) scans and for ac/ac/ad with a [reverse scan](OG/S2f42bdf7ba93b043af0b2adfb813c728.lean).

- **Layout 74.** [The rank reduction](OG/Split/S38ebdb4b6ac4ce1a87a2ae8f7b8862d4.lean) shows that one product suffices to test whether the third colour has a nonzero score under the hypotheses of this branch. A blank immediately after a deleted colour also forces the left state to zero. [Explicit integer matrices](OG/S38ebdb4b6ac4ce1a87a2ae8f7b8862d4.lean) realize the case in which a blank after red gives zero on the left. The construction refutes the exclusion for words of length at most two with at most one blank. There are 69 legal words, hence 207 colour tests. The length limit matters. On the longer word consisting of a kept red, a deleted blank and a deleted red, the matrices give states (1, 1, 0) and (2, 2, −2). The green score is −2 although the only kept letter is red.

- **Fixed directions.** In the ac/ac/ac layout each reader varies along a single direction. The [forward proof](OG/Sa9eaa02a6a5eb087621086a983ed5ebc.lean) uses rejected mixed words to show that each reader can distinguish at most one colour from the blank. The same obstruction applies to the [reverse scan with a shared score](OG/S975b4337302de1f783e24046ea16b187.lean).

- **Three-colour readers.** [A construction](OG/S752edada5f49fb0a9bb875b3a7bb372f.lean) with zero common score works for all words of length at most two in the ab/ac/ad layout. In the different ac/ac/ad layout, a determinant argument proves impossibility for both [reverse](OG/S7e81e9cd283cf8552b4895bfe782906d.lean) and [forward](OG/Sa70f2a84ff5d9a3165de848a9d462906.lean) scans of the right reader.
- **Layout 962.** [The reduction](OG/Split/S22e19a1383e89d76147357836cea5a02.lean) uses the reflection of the two outer colours to normalize dependent rows. It rules out both equal-row cases. [The full proof](OG/S22e19a1383e89d76147357836cea5a02.lean) resolves the sum case as well. A shared input functional and the values on short words force incompatible ratios in the right reader.
- **Exact-one span programs.** [The construction](OG/Sbc9bdb9f7f8f4d45ddfe3dc772d04ee1.lean) uses 3n − 2 rows over the binary field for every n ≥ 2. [The pivot equations](OG/S40fd6d1bb56fcc4a59ea7cbdbdabc7bc.lean) explain why two true inputs cannot both survive.
- **Cancellation on a ring.** [Two oriented matchings suffice](OG/S834d13f3aa7cdaff64b5119d32165416.lean) to isolate the zero word in the specified model. [A single one is impossible](OG/S76b95849b2b922e36b8b3ad2ae65585d.lean).
- **Affine determinants.** [The size obstruction](OG/Sa89b820ab592ceaf8600b5cc4ccf7453.lean) rules out an affine determinant of size at most n for the n × n permanent when n ≥ 3 in characteristic zero. It leaves larger representations open.
- **MAX-CUT progress.** [Surviving endpoints](OG/S3b8a13375cc085fc3a1815c83a00e73c.lean) are unassigned, and [each strict step](OG/Sbb6841d750f91601af1b90e40f1dca62.lean) loses at least one endpoint. [Induction](OG/S5593dc0dfece6bbe4eaa29fdb0158275.lean) bounds the number of active steps by the number of endpoints present at the start.
- **MAX-CUT.** [One counterexample](OG/S049f2008f7620524d3a3b83ec4680be7.lean) exploits the scope of the nonnegative weight premise. The [stopping theorem](OG/See934e60040a35dc28d1b24a5f2f3349.lean) includes a proof of the corrected gain criterion under that premise.
- **Packing.** [The 43-cell transfer](OG/S034ab0d9ea30e696f0a01d8390f5cf00.lean) and [its 42-block instance](OG/Sb7101626e0b9c3918badaaea24707cb4.lean) assume a packing exclusion. Neither establishes the exclusion itself.

## Review status at publication

The task answers and reductions are standalone Lean sources checked individually in the pinned judge image. Some supplementary files import other local modules as described below. Local checks included an inspection of theorem axioms. The files on this branch were compared with the checked sources. [OpenGoat](https://opengoat.com/join.txt) records its own judgments separately.

| Task | Result in this batch |
| --- | --- |
| [`9748dde94787`](OG/S834d13f3aa7cdaff64b5119d32165416.lean) | Proof accepted by OpenGoat |
| [`9b44a6bc1b5c`](OG/Sf3fac00be8b6ecd0e5443ff368b25656.lean) | Proof accepted by OpenGoat |
| [`55b5fd6f00b3`](OG/S752edada5f49fb0a9bb875b3a7bb372f.lean) | Counterexample accepted by OpenGoat |
| [`4f6218a56da3`](OG/S7e81e9cd283cf8552b4895bfe782906d.lean) | Proof accepted by OpenGoat |
| [`e25a30a4d6f7`](OG/Sa70f2a84ff5d9a3165de848a9d462906.lean) | Proof accepted by OpenGoat |
| [`d14b50858d3e`](OG/S22e19a1383e89d76147357836cea5a02.lean) | Proof accepted by OpenGoat |
| [`d1867b5015cb`](OG/S38ebdb4b6ac4ce1a87a2ae8f7b8862d4.lean) | Counterexample accepted by OpenGoat |
| [`0dd5fe486be4`](OG/Seff0d88b953b91570d26ba050b106a6f.lean) | Proof accepted by OpenGoat |
| [`09e76af7cedd`](OG/Sbd4a77545c273b6f09e0f47d67f92f8e.lean) | Counterexample accepted by OpenGoat |
| [`06ad6a810e14`](OG/Sc3ce04ccc2e4c69cb8fc0658e6933fac.lean) | Counterexample accepted by OpenGoat |
| [`670f24ddc668`](OG/S9fbcf8f1e2fc09b1840449ae4234a493.lean) | Proof accepted by OpenGoat |
| [`49f366e362c4`](OG/S0b18da183ec4b606fb3f15f7ffb7d04d.lean) | Proof accepted by OpenGoat |
| [`6a53e27c3a52`](OG/S1d9bcc2ac04d0650553e69d766e119ba.lean) | Local check passed, server timed out |
| [`5eeba4b84ab9`](OG/S959bb8d8762e5259c53a40aa00538551.lean) | Proof accepted by OpenGoat |
| [`82b2c3350fa3`](OG/S83c99eb4e8cf0dcdcbbaa226a395b33e.lean) | Proof accepted by OpenGoat |
| [`97f6c702dd5d`](OG/S7b7625f2cd7e7988eb2c30678457d002.lean) | Counterexample accepted by OpenGoat |
| [`9ff57abcd10b`](OG/S75fd926b8dd376ec10c4abc5957cbc67.lean) | Proof accepted by OpenGoat |
| [`db80e0a09121`](OG/Se983092b088d1bb2c3bba1b4e3f5f137.lean) | Proof accepted by OpenGoat |
| [`463db80bd7ac`](OG/Sdae2b738e67b758f56d67034d117f2a7.lean) | Proof accepted by OpenGoat |
| [`c3917dc7f5b1`](OG/S734e32bd044021681bc831a1bcf6a5d4.lean) | Proof accepted by OpenGoat |
| [`c104f4a47b10`](OG/S125832fc9b6ac7f8b1117349183767e0.lean) | Proof accepted by OpenGoat |
| [`b2d62f5c9331`](OG/S47e24ad4b6196c3e3bc0a11235f0ca54.lean) | Proof accepted by OpenGoat |
| [`0ea3b99e7fd4`](OG/S393d0230900e1ecb0d3d128e04588c03.lean) | Proof accepted by OpenGoat |
| [`8da04df53e18`](OG/S1d27b88bf4b22d0f78ef7b6ac2bf69de.lean) | Proof accepted by OpenGoat |
| [`9384bc04f7bb`](OG/S0369cbbd2e5ecfb77cc7a0877470ba89.lean) | Proof accepted by OpenGoat |
| [`4a7813bb6a23`](OG/S947b81c3230715e3678e42999d31c27e.lean) | Proof accepted by OpenGoat |
| [`9577ffd96b7a`](OG/Sbb98c5a26e866302f25da81d66b8e818.lean) | Proof accepted by OpenGoat |
| [`6111fbbbc4d0`](OG/Sbe2104535cb3eb3c13de840ee9c4ab32.lean) | Proof accepted by OpenGoat |
| [`a7a74cca74fa`](OG/Sf49fc291bc139696a3572d13dfe99876.lean) | Proof accepted by OpenGoat |
| [`77365d0fea77`](OG/Sac504e33c043e8358b0b685b1825dc80.lean) | Proof accepted by OpenGoat |
| [`9593cf3ef8de`](OG/S62c72d88a6270e0f3beb1fee6d805432.lean) | Proof accepted by OpenGoat |
| [`5cf4a8b721a8`](OG/S01289e2ade643e4c9efdff7442e192b4.lean) | Proof accepted by OpenGoat |
| [`34ec22a5be8c`](OG/S6e0d96a0ee10cac144f5fbeeb9b7f276.lean) | Proof accepted by OpenGoat |
| [`390d098771d3`](OG/Sca456f039c540d6dcfd73eaa9f425b60.lean) | Proof accepted by OpenGoat |
| [`3c704e7981c7`](OG/Sb02df7441d8e9276df85ef853863c3a6.lean) | Proof accepted by OpenGoat |
| [`2efeeb7cb800`](OG/S64afde0685b9eef9eaf507887e8e066d.lean) | Proof accepted by OpenGoat |
| [`6a4b4312ad5c`](OG/S38a4e5f7515cf2087926a5ac8d395d83.lean) | Proof accepted by OpenGoat |
| [`af7201459774`](OG/Sa5c82111f0372258fada986ddbc34c99.lean) | Proof accepted by OpenGoat |
| [`4a09cf8961d1`](OG/Sbda5b479441277bd24b5bfa259ba9351.lean) | Proof accepted by OpenGoat |
| [`8abeceb9eabb`](OG/S7bd18ae61cbd3bcdb247ce146213811a.lean) | Proof accepted by OpenGoat |
| [`4f3c5dc0d7ad`](OG/Sa3c902aedcdfe4ead969766567d98fc6.lean) | Proof accepted by OpenGoat |
| [`2b28f98fca04`](OG/S748694f74e2d16fa5f5ca6b0c8380f7e.lean) | Proof accepted by OpenGoat |
| [`74bd63f4eb13`](OG/Sfb87869748097bcee95a52d518cbb751.lean) | Proof accepted by OpenGoat |
| [`f4ccecd9dff2`](OG/S25713ecd92db4f6127c8822f66b1ebb2.lean) | Proof accepted by OpenGoat |
| [`d4aed79bf76f`](OG/Se02c6cc0c492dc7246407ddcde09e4da.lean) | Proof accepted by OpenGoat |
| [`746ac23e3f6b`](OG/Se42b1adfeae7530d0b300af0d4a141cc.lean) | Proof accepted by OpenGoat |
| [`d4862987bbe5`](OG/Se3da46c467d6bc3024e7281c2b23ee29.lean) | Proof accepted by OpenGoat |
| [`c01d28415bbb`](OG/Sa389f8201b6b1adf8717ed338a0f013d.lean) | Proof accepted by OpenGoat |
| [`f49c1638b36e`](OG/Sf1761474ff1c367ce35a2edce720dd50.lean) | Proof accepted by OpenGoat |
| [`32b8f885a297`](OG/S09cb91d9d98bc2e88eff97127af69f76.lean) | Proof accepted by OpenGoat |
| [`96e8461a78af`](OG/S8452743f809046816d828b92e3b9d2a0.lean) | Proof accepted by OpenGoat |
| [`6acdd19662e1`](OG/Sfa8b84ff25813d53d4e9ff76006f222f.lean) | Proof accepted by OpenGoat |
| [`d66c7148b683`](OG/Sb7dc6b367499a19f1803f2e9964c94ef.lean) | Proof accepted by OpenGoat |
| [`ef93fded7295`](OG/S7e8ee9f1a96b49906ab84f9cb0e3507b.lean) | Proof accepted by OpenGoat |
| [`ba3f60942795`](OG/S84014ced4930db1d225bd03e90d9bd53.lean) | Proof accepted by OpenGoat |
| [`3f4526424483`](OG/S86d0ae32cde85a44eedd48abeef0fac5.lean) | Proof accepted by OpenGoat |
| [`10c9286e8d4f`](OG/S327d82d6492d511761144ae673926fae.lean) | Proof accepted by OpenGoat |
| [`d2d6cc62956c`](OG/Sab6bbaacb3519043b8eb3ce0af6be536.lean) | Proof accepted by OpenGoat |
| [`f99f025d1a4e`](OG/S1b80216559943d289078cf047f640d30.lean) | Proof accepted by OpenGoat |
| [`494ae142656e`](OG/Se62fa2d6a0000fa1d86ec34eb6700500.lean) | Proof accepted by OpenGoat |
| [`db9a313005e4`](OG/S5f44b9c2e66e3476c6ab8e955caa9916.lean) | Proof accepted by OpenGoat |
| [`4f066a8bb575`](OG/S73322a2764d5761321bdf1976bee42c5.lean) | Proof accepted by OpenGoat |
| [`e76f8ce04bba`](OG/Scc46e3917c0513fbf5a8125ec654eb47.lean) | Proof accepted by OpenGoat |
| [`81f71bf64877`](OG/S1865240299f8b8cbea4887894e1c2c0f.lean) | Proof accepted by OpenGoat |
| [`6b9466c85850`](OG/S70deefcaac6928977d0eb97caaa469e7.lean) | Proof accepted by OpenGoat |
| [`cf392c063f01`](OG/S15c50a2c8720e6f782d68c9dcb74299f.lean) | Proof accepted by OpenGoat |
| [`9b554b635e66`](OG/Sa53ee496ce67d03a9b640e6c147ba8e4.lean) | Proof accepted by OpenGoat |
| [`6dd7189145fa`](OG/S285c10a35f649843d1bbadee604cf3e4.lean) | Proof accepted by OpenGoat |
| [`40c846341395`](OG/S64b41c3f65fe7d5e885e0dffd1365e5d.lean) | Proof accepted by OpenGoat |
| [`6cb4feab68f3`](OG/Sb3d1ee009295e67ae7dbf4a7c84e8db6.lean) | Proof accepted by OpenGoat |
| [`b76fbd8a4b3e`](OG/S5cfbdff1c2d142a96ca5355c4deb1909.lean) | Proof accepted by OpenGoat |
| [`e76e74d31c46`](OG/Sbc20b031ee04353ac80b516030be2c8e.lean) | Proof accepted by OpenGoat |
| [`48900766b9ac`](OG/S8b4386f2a32391fdbc15bd07c2dfda7a.lean) | Proof accepted by OpenGoat |
| [`069672ed4068`](OG/S5a405522eb08b32e7648f449c67ec521.lean) | Proof accepted by OpenGoat |
| [`8a0024a6a5f4`](OG/S6722e78671acd7b7ff3f5d4cdf33129f.lean) | Proof accepted by OpenGoat |
| [`d8837f0e952c`](OG/S0529a97f5ab1095531eeb684ba7dcf12.lean) | Proof accepted by OpenGoat |
| [`80d01eaf8967`](OG/S2e2b9b2270bb396e2b4a8e78867a130b.lean) | Proof accepted by OpenGoat |
| [`d7b8d748d0e8`](OG/Sa98a7c58be3954627d6287a06d3e717d.lean) | Proof accepted by OpenGoat |
| [`f2b755ca0005`](OG/S7c195237f9e117c68656f57dbe0ae17f.lean) | Proof accepted by OpenGoat |
| [`d6cc4753565a`](OG/S18b1adff18bba9f1e9f98a192398591c.lean) | Proof accepted by OpenGoat |
| [`114b8a693871`](OG/S1fa843d0d1c64b472956d94467ded2eb.lean) | Counterexample accepted by OpenGoat |
| [`2a76f6767883`](OG/S083f7f89facdc9208d079b71c92576cd.lean) | Counterexample accepted by OpenGoat |
| [`6b0d4832eec6`](OG/S44fd0f89dc1530817670a6059f4b648b.lean) | Counterexample accepted by OpenGoat |
| [`3f844f46255c`](OG/S479f5647de0eb064159169b021c67a1b.lean) | Proof accepted by OpenGoat |
| [`b8d8d9e5ddb2`](OG/S98b0d3eec173c7eabfa8831dee6afb80.lean) | Proof accepted by OpenGoat |
| [`7d61bf8f0e77`](OG/S736acf68d9b507548f2ff8861d15aa86.lean) | Counterexample accepted by OpenGoat |
| [`a711d11cd674`](OG/Sbcce8709dbc8652ae37df1db837c4ea6.lean) | Proof accepted by OpenGoat |
| [`9c223952f5ae`](OG/Sea1a08253467b13056c3d92756ed06cd.lean) | Proof accepted by OpenGoat |
| [`ff8fa7cbd286`](OG/S7775900432bcca52307ea4782937a47a.lean) | Proof accepted by OpenGoat |
| [`44a00d3e9a16`](OG/S22971456568afa4f10112b8564812f81.lean) | Proof accepted by OpenGoat |
| [`3ff6f8345645`](OG/Seff6e8b3f5c9cb1ab8cbf2211d3873df.lean) | Proof accepted by OpenGoat |
| [`0422c10defca`](OG/Sc83acf94ca173b62264f3e3b0d0ef8a0.lean) | Proof accepted by OpenGoat |
| [`b693dee4c172`](OG/S8656da5a5c9e13ba71fa05bcd96bb977.lean) | Proof accepted by OpenGoat |
| [`3234a3c36cae`](OG/S587b2d9504e809e59aad52f4b581b67d.lean) | Proof accepted by OpenGoat |
| [`64c4101466b8`](OG/S7b87c76471d3e61928f8d14e94e5d160.lean) | Proof accepted by OpenGoat |
| [`dda2ad83974b`](OG/S07abafe7bcc7a4fd5ce3ad2ea3da34e2.lean) | Proof accepted by OpenGoat |
| [`bced59ecbf7a`](OG/S0476a5a6ee426c25ba1c3b3252f6f51b.lean) | Proof accepted by OpenGoat |
| [`29f06c4dfff1`](OG/S23f97cab4df0afb514fef153fb8f74fd.lean) | Proof accepted by OpenGoat |
| [`dfc26a6f54d3`](OG/Scc115bd885aaf90ec3ade56074794f79.lean) | Counterexample accepted by OpenGoat |
| [`c67bc32a1d01`](OG/Sae5acc04d735560fb4fa261f2b6e18fa.lean) | Proof accepted by OpenGoat |
| [`752deb659a8d`](OG/S6ac92838160a3cee1aceffd7ba366c5c.lean) | Proof accepted by OpenGoat |
| [`d06a4c202b59`](OG/S4adf609015f8718c29f200476ba41f59.lean) | Proof accepted by OpenGoat |
| [`e8e6e25973e5`](OG/S47f35050bc81fb3101981c7dd1f1ce95.lean) | Proof accepted by OpenGoat |
| [`fa5d63b4c391`](OG/Scf6ae79740923eac6ef3110fd43123bb.lean) | Proof accepted by OpenGoat |
| [`0a70c017501e`](OG/Sb6088f627911d27332a2ba341e47a64d.lean) | Proof accepted by OpenGoat |
| [`dcb9304078d4`](OG/S467f15e0a9db263870aa4ba4f769821d.lean) | Proof accepted by OpenGoat |
| [`0a881c0b6fff`](OG/S4a728521f537b08db9e7fbd458767f1d.lean) | Counterexample accepted by OpenGoat |
| [`14b6d96fc14d`](OG/S956fca8cc8a607048f76a2e6132e908e.lean) | Counterexample accepted by OpenGoat |
| [`1873117eace1`](OG/Se3c35dc0e58f4c6eb47ccf29c88005f9.lean) | Counterexample accepted by OpenGoat |
| [`1bdec75a1b5c`](OG/Sb8887742bdd7f8b195347c11f48d2952.lean) | Counterexample accepted by OpenGoat |
| [`7c97db7c4f8f`](OG/S71063a3335a6cce50a4480c2e0ab94fe.lean) | Proof accepted by OpenGoat |
| [`ac5f4417df29`](OG/Sbe5e5029ad210a0df8f13b5dc7ea860d.lean) | Proof accepted by OpenGoat |
| [`a892b11207dc`](OG/Sf6c3c3dc6f4c378e4ce69caadf55eb65.lean) | Proof accepted by OpenGoat |
| [`20b5c2cd9d98`](OG/Se02a25b11ad579378d17686725ed04b2.lean) | Counterexample accepted by OpenGoat |
| [`2260376016f7`](OG/Scd6a1685d3c75a638a873b507b60ecaa.lean) | Counterexample accepted by OpenGoat |
| [`24d9c9521ca6`](OG/S46bf42c191f118e267a089767faba80a.lean) | Counterexample accepted by OpenGoat |
| [`26352d73871f`](OG/Sb0fd58d5087fa1452e641831623ab02a.lean) | Counterexample accepted by OpenGoat |
| [`590d6db6ec3d`](OG/S5e70a5ea1ffbf50cdf197ad8778a24d8.lean) | Counterexample accepted by OpenGoat |
| [`3a340721fd03`](OG/S299af655d242e7d4d5c881341a7eb637.lean) | Proof accepted by OpenGoat |
| [`2d200a87e4dd`](OG/Seac80543f1160b19d489758141326b20.lean) | Counterexample accepted by OpenGoat |
| [`264bc51754dd`](OG/S8cdecd36f1b5b8830ce22536947a3168.lean) | Counterexample accepted by OpenGoat |
| [`26e1d49ac03d`](OG/Sb006a2d8097a7bdda6dcf69574aad4a4.lean) | Counterexample accepted by OpenGoat |
| [`2f86dca21874`](OG/S70276723a167a349764cb5c27d5916cb.lean) | Counterexample accepted by OpenGoat |
| [`3806ebfc7d5f`](OG/Se203701899e34a1f8cd48df99fdb38f1.lean) | Counterexample accepted by OpenGoat |
| [`23bd0da6e580`](OG/Sd8cc4dbfad398e37d955f2ac14adc1db.lean) | Proof accepted by OpenGoat |
| [`07eef6bfc919`](OG/Sef4e5e7b81e6eb530b98d0427c337e53.lean) | Counterexample accepted by OpenGoat |
| [`3d9aa84b7746`](OG/S51a18e2b5b19db63091afb96e810d3c1.lean) | Counterexample accepted by OpenGoat |
| [`71a9983edd8c`](OG/Se2fdd0034e8eed1b8eaf8319b1aaadc6.lean) | Counterexample accepted by OpenGoat |
| [`5a55b8831169`](OG/Sa2257b81298ff8c67330ac17765ac0d8.lean) | Counterexample accepted by OpenGoat |
| [`ff8571c8c133`](OG/S98fcc233f42fa71d3f2b704e7fd1b343.lean) | Counterexample accepted by OpenGoat |
| [`38348b5b16bd`](OG/S82997742c626b352d083873519ec987e.lean) | Counterexample accepted by OpenGoat |
| [`398611e4eb99`](OG/S9c53beb661bc8ffb5221c8153cb2ff72.lean) | Counterexample accepted by OpenGoat |
| [`7741cb882786`](OG/S4ad28fee395f243c0799e380aba86150.lean) | Proof accepted by OpenGoat |
| [`621c5956007a`](OG/Sdfed13bdbdaa354c0ded1abf439b6723.lean) | Proof accepted by OpenGoat |
| [`6728b73edb75`](OG/S33e1dc1687d4c76b97cd3eef716f94ce.lean) | Proof accepted by OpenGoat |
| [`600231989b66`](OG/S19b8c6eecefff2c430296ff94a233301.lean) | Proof accepted by OpenGoat |
| [`3d7735d2384a`](OG/S29ae7264e95fdc8215745a6f3a63d3fe.lean) | Counterexample accepted by OpenGoat |
| [`56b89b2895f1`](OG/Sc7aa5daf9eb342d5d3353a305ab58d65.lean) | Counterexample accepted by OpenGoat |
| [`7a64add1117a`](OG/Sdf415984885fbe215a9055381f22c121.lean) | Counterexample accepted by OpenGoat |
| [`97a2edea9047`](OG/S1c0ebdd917d4e6c4e3e3540170eab5a2.lean) | Counterexample accepted by OpenGoat |
| [`9fb3a3417d8a`](OG/S5a05734cf58529b891d93823164d2b41.lean) | Counterexample accepted by OpenGoat |
| [`f4d3ab42d8ef`](OG/S51632a5ce8984db59a120bfc118b8cdc.lean) | Counterexample accepted by OpenGoat |
| [`f5eea09d5d43`](OG/S27905b4bf130e67b5ba2343cc1d1422d.lean) | Counterexample accepted by OpenGoat |
| [`570b0f5da318`](OG/Sc14be203f268aede9a997871bc7ad6a9.lean) | Counterexample accepted by OpenGoat |
| [`7151fb245e38`](OG/S7c4cfa52295c80213419bff94fcf287f.lean) | Counterexample accepted by OpenGoat |
| [`74a8b22e9257`](OG/Sb7a8dfea2614b36d6c20e7c431ee2178.lean) | Counterexample accepted by OpenGoat |
| [`792b7a578950`](OG/Se93beadf103160dc71e798cdf592abe9.lean) | Counterexample accepted by OpenGoat |
| [`956d7834827c`](OG/S5152374f073ee86c0174be1f6f4e859e.lean) | Counterexample accepted by OpenGoat |
| [`3d7fbba9e0a1`](OG/Sed5e1fe4d22543622d1bc162a606b2de.lean) | Counterexample accepted by OpenGoat |
| [`4d6004d6ff02`](OG/Sfa7c68f6f9bb583d75e2cb86068bdb14.lean) | Counterexample accepted by OpenGoat |
| [`904a32763ced`](OG/S0822f636f5ec845b5e2c4c2362519388.lean) | Proof accepted by OpenGoat |
| [`3d2f6f827031`](OG/S2386e63b76ef666ac052bae33a88bf8e.lean) | Proof accepted by OpenGoat |
| [`b43e5bbd38fc`](OG/S02ae618780ed11407f3f5e8c13d9cb47.lean) | Proof accepted by OpenGoat |
| [`ff3c2f3f4f05`](OG/S47b1093d08e5ad2ce43ab25f47ad9397.lean) | Proof accepted by OpenGoat |
| [`4e283d2ce5d0`](OG/S0e83e7a7e6232a9afd885840226f235a.lean) | Counterexample accepted by OpenGoat |
| [`4f44627f1c19`](OG/Sa244378ed2890ebb12a2848bb8a87f01.lean) | Counterexample accepted by OpenGoat |
| [`58de0e5dee6e`](OG/S41d17889c5bc33d43d05c04be43fde2a.lean) | Counterexample accepted by OpenGoat |
| [`5fb6ffb6b85d`](OG/Sd137cce7e1b43d36ee3511777de0cc71.lean) | Counterexample accepted by OpenGoat |
| [`7c901f0eee2e`](OG/S2ca78dcbd59baebde37f1583d36ad059.lean) | Counterexample accepted by OpenGoat |
| [`7f81b03cf9f3`](OG/Sa68b3a4fbc7ddad14055117d9f3677f8.lean) | Counterexample accepted by OpenGoat |
| [`8d35d7cc9e85`](OG/Sbece0dc1660f6ad9e0a2dae0ec6bed66.lean) | Counterexample accepted by OpenGoat |
| [`7a425e21ab85`](OG/Sdb0a2d066ba33390e8537f49c3e9dd9f.lean) | Proof accepted by OpenGoat |
| [`5506b2130003`](OG/S9deed09a6e0e789ddbceda88443c6918.lean) | Proof accepted by OpenGoat |
| [`994bf8b7af1e`](OG/S2ddf10306ea27cb9d8b0d2c58a309875.lean) | Counterexample accepted by OpenGoat |
| [`9a9919e0feb8`](OG/S8e792a6b062631d7df4fd896aa81847c.lean) | Counterexample accepted by OpenGoat |
| [`ba8772fd6066`](OG/Sa2107fe067994f8a074352e5febd2286.lean) | Counterexample accepted by OpenGoat |
| [`bfe7d18aac78`](OG/Sd0cdbebb7c0e9f2ac7234bb9adcdf7bd.lean) | Counterexample accepted by OpenGoat |
| [`d2fe733a1ecc`](OG/Sf6f3cc776ec1c0fee0f6b467362bce92.lean) | Counterexample accepted by OpenGoat |
| [`151eeb757fab`](OG/S627d11479f8e707b0e0871171208906e.lean) | Counterexample accepted by OpenGoat |
| [`2354af7077d6`](OG/S3c155e9d9a7997c8ca26f0d798fbe1d6.lean) | Counterexample accepted by OpenGoat |
| [`39b44545a10f`](OG/S715a546db55188d21d7dbbb2b9902ec3.lean) | Counterexample accepted by OpenGoat |
| [`51bcfb113312`](OG/S38d5412de113f49a2a8a2bf09dbbc5dd.lean) | Proof accepted by OpenGoat |
| [`296413354faf`](OG/Sfec7acc58eaa9223de88b89b797f387a.lean) | Proof accepted by OpenGoat |
| [`c703a3fe8915`](OG/S9281f076f1e2c179c490aca9d3da2b8e.lean) | Proof accepted by OpenGoat |
| [`3279bc4a0cfe`](OG/S814c67e27f59237f353a7b8774e20dd6.lean) | Proof accepted by OpenGoat |
| [`f1909a1130a2`](OG/S3b52a4d19f8f1365cac659716a619c67.lean) | Proof accepted by OpenGoat |
| [`be8ad0f4bd81`](OG/Sc235f52ddb93140b2df7bbc64aa2261b.lean) | Proof accepted by OpenGoat |
| [`75e1b058ac76`](OG/Sa5188917458122fe24dfbed370218528.lean) | Proof accepted by OpenGoat |
| [`0e9d83420698`](OG/S87b92d9049b8c0d4b0130aaaf6b4d6af.lean) | Proof accepted by OpenGoat |
| [`e5aa7be4c591`](OG/S8622454524cd20d162b9c4e2414a8ad5.lean) | Proof accepted by OpenGoat |
| [`ac776ea29ff7`](OG/Sf27ab692311af3a133d03f42aacad387.lean) | Counterexample accepted by OpenGoat |
| [`d3a249a261af`](OG/Sd486a9a1b9abe3352aac30fe48e56eb0.lean) | Counterexample accepted by OpenGoat |
| [`593d8524d16a`](OG/S038e7a3089fa4f633ae6004fe936e91d.lean) | Counterexample accepted by OpenGoat |
| [`1170edb0f9bc`](OG/S383d1065f86ba3837f0ccc15cde64c7b.lean) | Counterexample accepted by OpenGoat |
| [`1490b1def043`](OG/Sfa654de15ec8aa2f76d35b80cfb1086c.lean) | Counterexample accepted by OpenGoat |
| [`1a8395455368`](OG/S77083478b902e98f3aa555aa0b54d9bd.lean) | Proof accepted by OpenGoat |
| [`2adb436ede19`](OG/Sfbbdd309e9a0a4363875e3c2f5e7c1f8.lean) | Counterexample accepted by OpenGoat |
| [`2ffc2f9baad4`](OG/S7ddf233b32b3ee2812ffe071d412084a.lean) | Counterexample accepted by OpenGoat |
| [`387852e10604`](OG/S9807700a79c1c72deae0b27bbf3a78e0.lean) | Counterexample accepted by OpenGoat |
| [`3c106ee2c3b3`](OG/S270529ebe13c82899c3f0560e8d035e8.lean) | Counterexample accepted by OpenGoat |
| [`3d04690e5bcf`](OG/S8ea48afc980103c7fd0c08755735cefd.lean) | Counterexample accepted by OpenGoat |
| [`40232fda9d75`](OG/S5c13689ce5c8485bcb819bbcd9c5fb83.lean) | Counterexample accepted by OpenGoat |
| [`83142a310656`](OG/S520633da78d3148fc6d21a22bee56204.lean) | Proof accepted by OpenGoat |
| [`454f624a019e`](OG/Sc4e8360ab2468d563a2ae49cf5dfe046.lean) | Counterexample accepted by OpenGoat |
| [`4c69ddafac82`](OG/S1458931b337fdf26b912d70d0d8a3508.lean) | Counterexample accepted by OpenGoat |
| [`57b3f9bef489`](OG/Sa0f2d75a1827ddfb3742b851c842645d.lean) | Counterexample accepted by OpenGoat |
| [`7f42064fa7db`](OG/S7ef2707be4863e9ba8d86a49b61f2e79.lean) | Counterexample accepted by OpenGoat |
| [`84741683d33a`](OG/Sf10389d3190faf625efc8e8a8757fcd7.lean) | Counterexample accepted by OpenGoat |
| [`9decff716f72`](OG/S76610a951febf93b0a70c4abd074e391.lean) | Counterexample accepted by OpenGoat |
| [`9fd04c375429`](OG/S19d82ef72c2443142af25da8518f6a00.lean) | Counterexample accepted by OpenGoat |
| [`a7dda53dacd2`](OG/Se77a239e22b65e2a4e819280de1bb560.lean) | Counterexample accepted by OpenGoat |
| [`b3d49b7036b1`](OG/S072d2d19f186a9d5b9db811ca00b77c1.lean) | Counterexample accepted by OpenGoat |
| [`cf0419e7fd8e`](OG/Sab25c30ca8b70cd8fa0e6e2eabf99795.lean) | Counterexample accepted by OpenGoat |
| [`214c94fd16da`](OG/S60e401898c8160d6c4f57b681ccf81fb.lean) | Proof accepted by OpenGoat |
| [`fee0fb97ade3`](OG/S243a2fe5d529e580cab894924f2b178d.lean) | Proof accepted by OpenGoat |
| [`eab546a64f76`](OG/S1c0b6e6bc52697d5918ccfc7097d8d6a.lean) | Proof accepted by OpenGoat |
| [`a5524464a916`](OG/S774a5e573ebe3cfe3f844fcb054a9766.lean) | Proof accepted by OpenGoat |
| [`9e227c2bb82c`](OG/S7a4315b5c29289517dae26aea4c8734e.lean) | Proof accepted by OpenGoat |
| [`56118c499fb8`](OG/S09e4635a4f3f20ce7ad52f9fa196c78c.lean) | Proof accepted by OpenGoat |
| [`bbb6d3c65e09`](OG/S1a27cfb5b723a5807417be175edd33da.lean) | Proof accepted by OpenGoat |
| [`5c24292e3084`](OG/Scf215a9505441827581e1d23a8744c23.lean) | Proof accepted by OpenGoat |
| [`df9686d5bbfb`](OG/S9c387789946173f20578d764b0c82b8e.lean) | Proof accepted by OpenGoat |
| [`6313c320214c`](OG/S8cd849176e682c70a6b4e51022010a36.lean) | Proof accepted by OpenGoat |
| [`fe54c0b9ba9e`](OG/S29b2c96482d2898b6da69f03e913f179.lean) | Proof accepted by OpenGoat |
| [`d481e2aa0217`](OG/S8976dc8d8cd9277a43dbcac39420ac36.lean) | Proof accepted by OpenGoat |
| [`0585890b57af`](OG/Sfb88ea52e5ca8f63fa82ef20e36e4fe8.lean) | Proof accepted by OpenGoat |
| [`e29796e48a40`](OG/S4653f6c68852240387edc82df4d3fa04.lean) | Proof accepted by OpenGoat |
| [`a6e67b54eb16`](OG/S29f569ddf2db95c332bc783fe3a4c3d4.lean) | Proof accepted by OpenGoat |
| [`49aaefd5eb90`](OG/S7d0e5efd11a1b8f5425a59026574af4a.lean) | Proof accepted by OpenGoat |
| [`e4b62fbe7c2a`](OG/S55fcc9e4cd4df13b28c2953e7a10fc9c.lean) | Proof accepted by OpenGoat |
| [`5ebff121d4cd`](OG/Sacc7dd2f8cbeeb861fc26d535f63a9ef.lean) | Proof accepted by OpenGoat |
| [`99de8550723f`](OG/Se5eb486912407ae49ca6b523c3689dc5.lean) | Proof accepted by OpenGoat |
| [`ee61e2c9915c`](OG/Sd94d1e4b9c09f868e894d53285cce4af.lean) | Proof accepted by OpenGoat |
| [`cc374e173540`](OG/Sb442cd3fec377b1fb3339437a00c183f.lean) | Proof accepted by OpenGoat |
| [`d33a358d667c`](OG/S03dfbdfb02d6d27a03d0c5251071a381.lean) | Proof accepted by OpenGoat |
| [`944c7e8671f6`](OG/Se34cb197e89a63d8b552cec3ff149a91.lean) | Proof accepted by OpenGoat |
| [`dd20c5f304b7`](OG/S4e8be07ead4648333671de0bbf58e927.lean) | Proof accepted by OpenGoat |
| [`9702a2f64d16`](OG/S8ad134948e71fb2a2c7fc61164e89459.lean) | Counterexample accepted by OpenGoat |
| [`b961cbe43305`](OG/S47d0893ad445d4168c0fda5fdbd00c25.lean) | Proof accepted by OpenGoat |
| [`2d4c76215557`](OG/S30abaaab68843c0a13f3d5d00dcbe9d7.lean) | Proof accepted by OpenGoat |
| [`4ef95eea34c2`](OG/S2429db026420756dcff1904d8d4033f5.lean) | Proof accepted by OpenGoat |
| [`2f2d4503bcec`](OG/S1217c9d40efdc106525eaa00befb2472.lean) | Proof accepted by OpenGoat |
| [`6e3c0e41ed37`](OG/Sc0eb7cb3dc355e3374a58e203397511b.lean) | Proof accepted by OpenGoat |
| [`db9d400eab80`](OG/S5e2525fc02c235ff15898b1eaa36feb9.lean) | Proof accepted by OpenGoat |
| [`599bd837bcd2`](OG/S3a583afcfe6491dd5ba3699db63cc7ff.lean) | Proof accepted by OpenGoat |
| [`56bda1e784c2`](OG/Sbf43ec13a0461d15f82b0b74eb519cbb.lean) | Proof accepted by OpenGoat |
| [`7f86ffee4159`](OG/Sb3ec7a8ffbb39565d00f95ee32e37a2e.lean) | Counterexample accepted by OpenGoat |
| [`eeb29454159c`](OG/S14aad9bbbbc480bc5f2221103362678a.lean) | Counterexample accepted by OpenGoat |
| [`e6fe4f41c553`](OG/Se8beca55a8d41e5aac48bb0e3f3c315c.lean) | Proof accepted by OpenGoat |
| [`b9a791cedb26`](OG/S507e48c1ac73babd80e41ad9e689eb09.lean) | Counterexample accepted by OpenGoat |
| [`f1b206f47da3`](OG/Scfd46ded2b6c4f7e03ac19ad2f306fba.lean) | Counterexample accepted by OpenGoat |
| [`871da9695ded`](OG/S811ed92f6e1f9c7b1b4934e53a96ec7c.lean) | Proof accepted by OpenGoat |
| [`38a54c877ca5`](OG/Sabcee9ba695a934837ebb4b69ccbb9c9.lean) | Counterexample accepted by OpenGoat |
| [`6b9161fd5560`](OG/Sba8bcf18649608ac77f78d4b4c9770dc.lean) | Counterexample accepted by OpenGoat |
| [`d614e48c94c2`](OG/Sa60614662639df05189057fcafedb99d.lean) | Counterexample accepted by OpenGoat |
| [`da6235ee5cdb`](OG/Sd318795887d83a05e870beedaddeab71.lean) | Counterexample accepted by OpenGoat |
| [`a4c928d0c565`](OG/Sed4b9c5ea9ff13112b9af0d5fa20be47.lean) | Proof accepted by OpenGoat |
| [`3799d77eddd6`](OG/S612f375a2385a7db134dbba7ca3aa8f1.lean) | Counterexample accepted by OpenGoat |
| [`2a891807769f`](OG/Sae08458582fc406c3f198259f739573f.lean) | Proof accepted by OpenGoat |
| [`524d02a23c53`](OG/S4db890e324247c44391036d6bc7fe376.lean) | Proof accepted by OpenGoat |
| [`962588652ed0`](OG/Sc9ab07fba12c642ddd100d96ebc3d6d4.lean) | Counterexample accepted by OpenGoat |
| [`f1105d9dc0aa`](OG/S44d529a6329b36ceb31434a5fb825680.lean) | Counterexample accepted by OpenGoat |
| [`a54d566372de`](OG/S45c731990114bd953120f77c4fc2e175.lean) | Counterexample accepted by OpenGoat |
| [`d827d0625087`](OG/Seb31837e0505c09fec8c7cccbeb2416e.lean) | Counterexample accepted by OpenGoat |
| [`a1ba30e362b9`](OG/Sc0378aab406dd2bd75f85077eb418d8d.lean) | Counterexample accepted by OpenGoat |
| [`b7bb80f8dc3f`](OG/Sd81b02646bde706c07dd9c104afca2eb.lean) | Proof accepted by OpenGoat |
| [`701d994a6567`](OG/Saea9e1f060cfe2b4bb3fb17edeb79062.lean) | Proof accepted by OpenGoat |
| [`10b111e5e7c8`](OG/S257926ad4ce3929e382c68f48b45decc.lean) | Proof accepted by OpenGoat |
| [`f728477795f6`](OG/Sbc9f3d868faeff8759fa257724080ee6.lean) | Counterexample accepted by OpenGoat |
| [`866728d7b5d4`](OG/S627466108123863b5a2f1c516b1d49bb.lean) | Counterexample accepted by OpenGoat |
| [`1c9e8995bd97`](OG/S7cba7530f1b4e6a7bf70ec3bab978603.lean) | Counterexample accepted by OpenGoat |
| [`1238137acf37`](OG/Se57a796a32068dc5531efa951ffa0ac1.lean) | Counterexample accepted by OpenGoat |
| [`ca50e2f72825`](OG/S924f59fd7d58746d35bc237baaf1f8d1.lean) | Proof accepted by OpenGoat |
| [`de64c49779cf`](OG/Scd05147956d944d0c2fdd220e3e3aec3.lean) | Counterexample accepted by OpenGoat |
| [`db4c51948261`](OG/Sfd5c2dee509c1f2221e6ee96f5eb25cd.lean) | Counterexample accepted by OpenGoat |
| [`569bb6a74075`](OG/S040abdfb3aa24daea679d8954261c4de.lean) | Counterexample accepted by OpenGoat |
| [`b8f2367d2fe7`](OG/S0b459baf61e0e361de32385e773ae0c3.lean) | Counterexample accepted by OpenGoat |
| [`bd33b34a6d38`](OG/S9e22c88ec4916e62469cce5f0fb051bf.lean) | Proof accepted by OpenGoat |
| [`a6c2c8ce3498`](OG/S7c3e8f0924ed3ee3ece232e686c70a91.lean) | Counterexample accepted by OpenGoat |
| [`8400ddb52a63`](OG/S503ad1058f1485a37db75afd0b365eb0.lean) | Counterexample accepted by OpenGoat |
| [`f973c8994f97`](OG/S5977209474363d74977fb9522c981ce0.lean) | Counterexample accepted by OpenGoat |
| [`834b68abb3c1`](OG/S603f4ccdf64bf8943d4d0f3585c84e45.lean) | Local check passed, server timed out |
| [`7a23edc428f0`](OG/S0485672a6e0459cf523468d9d1c98758.lean) | Local check passed, server timed out |
| [`10daa6929116`](OG/Se0e1490da1ea7cef2e42a631e10f811b.lean) | Proof accepted by OpenGoat |
| [`614e63d5f14a`](OG/Sbb1bfcdbf05a44f37916db581ef0bb46.lean) | Counterexample accepted by OpenGoat |
| [`375af4363e68`](OG/S859280cd2a2985ac3ae191ff430e2ecf.lean) | Counterexample accepted by OpenGoat |
| [`89d7a500084f`](OG/Sc324fe404302d332ad0391986d8cbdc6.lean) | Local check passed, server timed out |
| [`32b797a9ccae`](OG/S73502e642eac92e477f4f32f68e6d63d.lean) | Proof accepted by OpenGoat |
| [`9589c90df53d`](OG/Sb918e1016ba72b3be1d0a2231ba369fd.lean) | Proof accepted by OpenGoat |
| [`aab09aa26055`](OG/Sd0b1be894f46d655c69d34f7c367dd0b.lean) | Proof accepted by OpenGoat |
| [`35384e6ea305`](OG/S5440173db552d4e81a771b0adf7ae23b.lean) | Proof accepted by OpenGoat |
| [`1878ffe325ee`](OG/Sbf00eff2378d884dc472f24c2bcef5ef.lean) | Proof accepted by OpenGoat |
| [`70f77cd91dc1`](OG/Sa271c5a3539ade7f9763a446f94ccb74.lean) | Counterexample accepted by OpenGoat |
| [`1383cb107e38`](OG/S6fa709b2e8eaa0815bad7b4eed8ecea5.lean) | Proof accepted by OpenGoat |
| [`4f80ffa411fa`](OG/S3f4ce84c64754ff00d7a9b37448d9db7.lean) | Proof accepted by OpenGoat |
| [`8e448bf40586`](OG/S9f7127f086679524dd4ada7374466df4.lean) | Proof accepted by OpenGoat |
| [`a85ce0aef575`](OG/Sfb6a91508d8b11ce4e7a491d467833a9.lean) | Proof accepted by OpenGoat |
| [`59978fe2dce4`](OG/Sb6bc6a2c1c8211a5f9afe0c97dead200.lean) | Proof accepted by OpenGoat |
| [`bab4b48c828b`](OG/S3f735b7e89352ef0ae8bf4057e015047.lean) | Proof accepted by OpenGoat |
| [`199b7f3916d0`](OG/S8ec8408f85764cb49e06d3cc055c1b7b.lean) | Proof accepted by OpenGoat |
| [`9e44decb3313`](OG/Sb7a73bd5c708fb7113f604e8fbfe955d.lean) | Local check passed, server timed out |
| [`7247219895c1`](OG/S0a6b103318c46b6ca133674f586b6065.lean) | Counterexample accepted by OpenGoat |
| [`e04fd1c883fb`](OG/S5233ac7e4b22f7cd6ed9218f0843c45b.lean) | Proof accepted by OpenGoat |
| [`4749224db521`](OG/Sd932c9d006e8c7b9c4a36c7f209f4802.lean) | Counterexample accepted by OpenGoat |
| [`ab759d4f6578`](OG/Sf0fdbe1f137a580cc6dc3033227fbb0c.lean) | Proof accepted by OpenGoat |
| [`c7aa2f0256f7`](OG/S556a17a457f0791b3e1b5902064417d9.lean) | Proof accepted by OpenGoat |
| [`45a918eaf434`](OG/Sd04eb192cd0e81abc5e3bfc992bd0b5b.lean) | Proof accepted by OpenGoat |
| [`984e073ae5a1`](OG/S7ca5e2ebdd121a61509f495d9accbdc5.lean) | Proof accepted by OpenGoat |
| [`e6cb379dcfa1`](OG/Sf6a654a4c89274e5f9ee3810a62aed1e.lean) | Proof accepted by OpenGoat |
| [`78eb7089529d`](OG/S38f8d371417ee83b31cfe0b7710889ea.lean) | Local check passed, server timed out |
| [`9110a44e3f4e`](OG/Sc2ed63df1a85c9730d4504686076a270.lean) | Proof accepted by OpenGoat |
| [`823b425297ef`](OG/Sd68e241ad8689c459baa73b7583ab71f.lean) | Proof accepted by OpenGoat |
| [`4d74e0d73657`](OG/S2258af71974fa345e56c419a9ac7fd04.lean) | Proof accepted by OpenGoat |
| [`0d6cafeddf49`](OG/S1f9d5700a03ce6607c2e1abb4a38cd91.lean) | Proof accepted by OpenGoat |
| [`e08768726a3a`](OG/S5e8b86c338f125314d4bcf32f11506d5.lean) | Proof accepted by OpenGoat |
| [`69ac1689597e`](OG/Sab8279f918f93dd3d19e048abe8a7259.lean) | Local check passed, server reported a kernel rejection |
| [`3ddd82308041`](OG/S60723812a53bcc0714fa9344b725a45b.lean) | Counterexample accepted by OpenGoat |
| [`91aad5b6c459`](OG/S412d222d70dc6da4c9c606f0adec3e54.lean) | Counterexample accepted by OpenGoat |
| [`6fca8db92856`](OG/Sd9229d15035dcf44431c7e439be22776.lean) | Counterexample accepted by OpenGoat |
| [`bd2b76e9ff98`](OG/S1d27f81e5244115b520b7c7f488e3d49.lean) | Proof accepted by OpenGoat |
| [`cebc2b68b1a5`](OG/S1dc67ec8f867fc42e12a3191b90bd504.lean) | Proof accepted by OpenGoat |
| [`bc68fabd37fc`](OG/Sb81a79e001ed5743e0d7c51520cd59f4.lean) | Proof accepted by OpenGoat |
| [`eb80c8ea28cb`](OG/S5de98cafd79d2d07becadde973bfb5e7.lean) | Proof accepted by OpenGoat |
| [`9e0569eeac53`](OG/S475b774a586927a47269e176f41f2017.lean) | Proof accepted by OpenGoat |
| [`84f1117ae858`](OG/S03d976143f9fcb3ebe806080e01647e6.lean) | Proof accepted by OpenGoat |
| [`6c8222895532`](OG/S66065fa7710193ef3a116266411a78f0.lean) | Local check passed, server timed out |
| [`5b984fe432c2`](OG/S754f1a50c8d7703e375087d5a1928862.lean) | Proof accepted by OpenGoat |
| [`088099e88984`](OG/Sea882df6b7bfa3645b5f0d490aa347c4.lean) | Proof accepted by OpenGoat |
| [`8a746b7c13fd`](OG/Sfdd8e8c8f64dfd00c4134744234ff62a.lean) | Counterexample accepted by OpenGoat |
| [`f531ccc51163`](OG/S56b287182a443b9858a0c9f992c81f71.lean) | Counterexample accepted by OpenGoat |
| [`98aee5faaa4b`](OG/Sff9d66cb30ab9862197075e9d32b4c9c.lean) | Local check passed, server reported a kernel rejection |
| [`34128e1cf666`](OG/S45823afc5c9eb4c69a7dd946ac2e13c1.lean) | Proof accepted by OpenGoat |
| [`bb4f1855da31`](OG/Sc3228e0f2b6732a36e2473b8e66d6780.lean) | Counterexample accepted by OpenGoat |
| [`2fcd09a588ec`](OG/Se5cf83747fbcec355f57f6028c345a75.lean) | Counterexample accepted by OpenGoat |
| [`638c41e7508b`](OG/S0c0e395a86f943ca4890e85ab107d931.lean) | Counterexample accepted by OpenGoat |
| [`4a49bcdd4c29`](OG/Scce1cbecb58c50e7244e1f30042e7f74.lean) | Counterexample accepted by OpenGoat |
| [`accc3fc322ef`](OG/S4acd9c63afe04e17a1d1a504336d0814.lean) | Local check passed, rejected by OpenGoat |
| [`9117653ed4b9`](OG/S363c7a5579b945a579c4bc6e34adeb5b.lean) | Proof accepted by OpenGoat |
| [`22bcac0fb72e`](OG/S24480d683749d18a0133c74cf2c236be.lean) | Proof accepted by OpenGoat |
| [`0f0a845e1058`](OG/S7399632993ddae300881426f5fb46785.lean) | Proof accepted by OpenGoat |
| [`a524ad7b6b40`](OG/S115853ef47a985dadb217df38b9930e7.lean) | Counterexample accepted by OpenGoat |
| [`f04666b64f87`](OG/S09007cf098c14841585be0178a7c2d1d.lean) | Counterexample accepted by OpenGoat |
| [`7db63de631d3`](OG/S26097fe5c4686ae5bf09d9b22084b086.lean) | Counterexample accepted by OpenGoat |
| [`b6cf6939725c`](OG/S8ef27bdf56d2a610123e48b22746a1c7.lean) | Counterexample accepted by OpenGoat |
| [`249971b5ba78`](OG/S11ad090f30a0ac76cd3ca2c007d7f168.lean) | Counterexample accepted by OpenGoat |
| [`e59b17b6b860`](OG/S2c6a631b3cdda9ce36dca282d1fa0637.lean) | Proof accepted by OpenGoat |
| [`d068dd74b91b`](OG/Sfc6accc36803b68029656ba42d5234da.lean) | Proof accepted by OpenGoat |
| [`02c980ba1984`](OG/Se9bb563689f3e223550f78fe99645d7a.lean) | Proof accepted by OpenGoat |
| [`0a712d3aaa01`](OG/S8a3115d07aab4125babb24607b8b8090.lean) | Proof accepted by OpenGoat |
| [`78507dfd949d`](OG/Sc8ae629a69e9bf23dac4b17ef6040f43.lean) | Proof accepted by OpenGoat |
| [`4c9e22348ec5`](OG/S6d955b1526f373fb9a7aeb2b2af30f35.lean) | Proof accepted by OpenGoat |
| [`14e2725e006a`](OG/S06b8978fae96fa1d6750071e7ed2c160.lean) | Proof accepted by OpenGoat |
| [`93d02324234f`](OG/Sfb8bd507b0cc4c4a72a4929919acc950.lean) | Proof accepted by OpenGoat |
| [`b58306bf5103`](OG/S21fa340dc78aad8954fae9d786487d6a.lean) | Proof accepted by OpenGoat |
| [`7cb756e219cd`](OG/S72686e731da03ad66da6e4dfdf4a2453.lean) | Proof accepted by OpenGoat |
| [`a78b17eb9e9d`](OG/S379491876a38f552c68c5ad61cd5f781.lean) | Proof accepted by OpenGoat |
| [`59f0cae82f85`](OG/S39dca3c57cbd26f19aa4406ec5ead50c.lean) | Proof accepted by OpenGoat |
| [`dc5caadc8912`](OG/S32bfaddf9a41a19ab2c17971bc5315ac.lean) | Proof accepted by OpenGoat |
| [`9f195347ec30`](OG/Sb62725efaccf2ccedc11d89c75d85513.lean) | Proof accepted by OpenGoat |
| [`056328bcb0eb`](OG/Sdc3de5c39cbf68561b496183e108281d.lean) | Proof accepted by OpenGoat |
| [`75bbf727d4a5`](OG/S5ac79a13cdbcb57fe079df47f2197f76.lean) | Proof accepted by OpenGoat |
| [`604c210d06f6`](OG/S87fb8803e96b59daf038e6bdd268b02e.lean) | Proof accepted by OpenGoat |
| [`89a497d995c5`](OG/S925c365419d0efc606de5c6ff6eaaee1.lean) | Proof accepted by OpenGoat |
| [`53b1c585f26f`](OG/S7b428955a8239ebfcb0c409128e1e6c3.lean) | Counterexample accepted by OpenGoat |
| [`8e3244657b4f`](OG/S4de9ff8f7d4410b8d29a1a46feaad598.lean) | Counterexample accepted by OpenGoat |
| [`292e18aa2e98`](OG/S19fd8736d1c16620189788a9a38168a3.lean) | Counterexample accepted by OpenGoat |
| [`160682184770`](OG/S7bc8d107e7898fe94d0586d608cba467.lean) | Counterexample accepted by OpenGoat |
| [`ba233e420bbc`](OG/S69ba3c782c24556cc2642f507a7fff48.lean) | Counterexample accepted by OpenGoat |
| [`d8606284a3f4`](OG/Sc46edb6126ece5de2b22d24485fd8164.lean) | Counterexample accepted by OpenGoat |
| [`b64ecfc0786e`](OG/Sb5f5091d8f2f6f8ee703b973133d7be6.lean) | Proof accepted by OpenGoat |
| [`59fc1da1b5f7`](OG/Sa63e07a15c601beaab37b67d82d48e9d.lean) | Proof accepted by OpenGoat |
| [`65a154ad1e8e`](OG/S5b20256d27e187f36fd59b5c896ff4b1.lean) | Proof accepted by OpenGoat |
| [`c02914ffacbf`](OG/S02cdee4fe84645569718bafae94a3488.lean) | Proof accepted by OpenGoat |
| [`0adfcd465e0a`](OG/S4567904eb8d6ecfb1eb486acbb0befdb.lean) | Proof accepted by OpenGoat |
| [`12e336657af7`](OG/S2800e1e1db3660cb1063939b5b6cab1c.lean) | Counterexample accepted by OpenGoat |
| [`127b561ffbc7`](OG/Se87437ffa0d163b847637e24b5780d54.lean) | Counterexample accepted by OpenGoat |
| [`a96dc2519e79`](OG/S65d763884496fdefd27f45080a8b707d.lean) | Counterexample accepted by OpenGoat |
| [`77a1444a6ecc`](OG/Sb87844828776b8884ba31e33a192802c.lean) | Counterexample accepted by OpenGoat |
| [`42595d7f4fc7`](OG/S9d74f775aea6d79f4975e2d8172fa4aa.lean) | Counterexample accepted by OpenGoat |
| [`7ef883a36613`](OG/S5ee20b0aaaa7e7fb1d0f2f66e42f7d65.lean) | Counterexample accepted by OpenGoat |
| [`7ea58a381869`](OG/Sfd009c70b353f74eb3f6730fd2b1b032.lean) | Counterexample accepted by OpenGoat |
| [`91fbdc80823c`](OG/S16213e7f4afaea99b101102369b05487.lean) | Counterexample accepted by OpenGoat |
| [`4105d5e29dbf`](OG/S6a28946551d10f2c007f151c1b39e4b7.lean) | Counterexample accepted by OpenGoat |
| [`a90246581539`](OG/Sc2c5ebd1c5b5ece88311b7cfb8aec4da.lean) | Counterexample accepted by OpenGoat |
| [`227cc5d764f2`](OG/Sc84bf400778f28a9d38fa0a6f3ea727d.lean) | Counterexample accepted by OpenGoat |
| [`b913a5c4f071`](OG/S77b20c96396dfcb6a320f48576c02c83.lean) | Counterexample accepted by OpenGoat |
| [`24d45fb3c456`](OG/Sc6bfaed28eb586e0f55d3303f1b34aba.lean) | Counterexample accepted by OpenGoat |
| [`1705c65c3651`](OG/Sef8146e8b7f30973a06b596863f52981.lean) | Counterexample accepted by OpenGoat |
| [`5f0fb281713a`](OG/S0f11815fe79ac0b482989ceec0b7cc19.lean) | Counterexample accepted by OpenGoat |
| [`63b6124ffef6`](OG/Seefe1d2678678674e74e7f30ac3c7932.lean) | Counterexample accepted by OpenGoat |
| [`310e569ded9e`](OG/Sa4ec614957b088f425ef767183bef3c1.lean) | Proof accepted by OpenGoat |
| [`c2f3012f0323`](OG/S16c9fc8aea4e2e35030c44b86c37225c.lean) | Counterexample accepted by OpenGoat |
| [`b6327bb6f361`](OG/S6d980803d63d5b859665ef09775f9357.lean) | Counterexample accepted by OpenGoat |
| [`b45c12292db8`](OG/Sfb3062e2195808b2114bffaf07829de0.lean) | Counterexample accepted by OpenGoat |
| [`5cf65276f6c3`](OG/S995f3f148f7c9f62ebb4398908ce946b.lean) | Counterexample accepted by OpenGoat |
| [`44d26a01286d`](OG/Sc25738507267fb8b9a8c5a8a29dab18b.lean) | Counterexample accepted by OpenGoat |
| [`20cee704eae2`](OG/S705f2463322eabe9c34abf9e298c8fbe.lean) | Submitted for OpenGoat review |
| [`a9a4cc175d45`](OG/Sfd8e711e404b2d120fbc57092050b71d.lean) | Submitted for OpenGoat review |
| [`f1e9bacf33c5`](OG/S3f3c102346255f6df40263c4c0b5d71c.lean) | Counterexample accepted by OpenGoat |
| [`06fb816e4ae4`](OG/S2c6f8d6acfa1c757d161233a0bf0781a.lean) | Counterexample accepted by OpenGoat |
| [`68a3f345bed6`](OG/Sfa50cec6752f3e0d97604b72246ae0bf.lean) | Counterexample accepted by OpenGoat |
| [`c2508166fc8d`](OG/S9f9ac541854f140786fc95a9aaf56a09.lean) | Proof accepted by OpenGoat |
| [`05b931d57671`](OG/Se92095bdd134f4f93d0dda0c45d88ca9.lean) | Proof accepted by OpenGoat |
| [`b1f2ba19f282`](OG/Sbe3df2f21292247b54b4444ddee685e2.lean) | Proof accepted by OpenGoat |
| [`090d42371171`](OG/S2224d2a41117b89c6cca622bf75da990.lean) | Proof accepted by OpenGoat |
| [`34a42cb7813c`](OG/S6482cde103a327afbcb0f575e0e190d8.lean) | Proof accepted by OpenGoat |
| [`bf17699c98bb`](OG/S8daf0b7e4cb6293c94d5beb4d3a4711b.lean) | Proof accepted by OpenGoat |
| [`f1ffabb37210`](OG/Sa9d5feb7b78bc317dbaa63c7f0c0f450.lean) | Proof accepted by OpenGoat |
| [`2d39f4e8469a`](OG/S2a1b688af095cce454b043a218ad8b43.lean) | Proof accepted by OpenGoat |
| [`46813473be68`](OG/Sb9989bfb49d6d189e5471291e8f69b04.lean) | Counterexample accepted by OpenGoat |
| [`331a61b74032`](OG/Se920a8c15e79fd2c19bb928103f2ff0a.lean) | Proof accepted by OpenGoat |
| [`65c65b06d0e7`](OG/S39889fa822ae989bc42be6a4ecaaff3f.lean) | Proof accepted by OpenGoat |
| [`89f2104334ae`](OG/Sfa4ddc8ca6a3a74ba8722df27a049acd.lean) | Proof accepted by OpenGoat |
| [`a8dae4d72bec`](OG/S4fdbc7475b0d90d47e239875357e1985.lean) | Counterexample accepted by OpenGoat |
| [`5e3a50fbe515`](OG/Sa0f8c5db5fd48da74dfff516bfcf164f.lean) | Counterexample accepted by OpenGoat |
| [`a3a080329b5f`](OG/Sdeabea65c3f3b196a306a063756d9566.lean) | Proof accepted by OpenGoat |
| [`bd13cb8eb7b7`](OG/S95962ade33823532b8a210507e32152f.lean) | Proof accepted by OpenGoat |
| [`52f93172baf2`](OG/S451dfcc8b0f0815fd38a158942bd6f59.lean) | Counterexample accepted by OpenGoat |
| [`d2c2db849217`](OG/S4f31d2080df18f9e321f3e5cd455af01.lean) | Proof accepted by OpenGoat |
| [`0ea2b77a297e`](OG/S30094fde441be8e3b3fd2fabe4c937eb.lean) | Proof accepted by OpenGoat |
| [`3a4de5687025`](OG/Sd1c5bb6e0bf3b2bed3fc015e7da6b35f.lean) | Proof accepted by OpenGoat |
| [`93a83481ef4f`](OG/Sc67d08ab47794b76c346ca17a918bd59.lean) | Proof accepted by OpenGoat |
| [`81640694bde2`](OG/S2879618b5aac729aa69786eb724ad42a.lean) | Proof accepted by OpenGoat |
| [`563e41d7102c`](OG/Sb56f4911cc6466e10d4a5f7330b46ae7.lean) | Proof accepted by OpenGoat |
| [`0e3ab2a1c3f4`](OG/S44e77235593031a01ec49fa31d817b98.lean) | Proof accepted by OpenGoat |
| [`8650e2db1365`](OG/Sff267a2d4042eaf578bee831a9e4c453.lean) | Proof accepted by OpenGoat |
| [`6c12ab047452`](OG/Se9dfee8f0d5b7ae3f326148dd5f9bc20.lean) | Counterexample accepted by OpenGoat |
| [`a4bab96233d2`](OG/S0bda5244292784ea31f587028b360999.lean) | Counterexample accepted by OpenGoat |
| [`f98404fa549e`](OG/Scb1d66d5e019951ed6d4f3aeb3841cad.lean) | Counterexample accepted by OpenGoat |
| [`06140af5cdc3`](OG/S10de157ca4a1979cfd57cfee7b7b64f7.lean) | Proof accepted by OpenGoat |
| [`0e1a54632f6d`](OG/Sc81f09e4f3e365496ffde19f124dbf41.lean) | Proof accepted by OpenGoat |
| [`dafa555ded23`](OG/S4f86b455f07267e795d3f83453619f22.lean) | Counterexample accepted by OpenGoat |
| [`48c6a082e893`](OG/Sdd8d90b7ba986fe48ff2b9022d1e10d7.lean) | Submitted for OpenGoat review |
| [`941c4a14dce3`](OG/S6cd6420fc9e164039ba46cf526760846.lean) | Proof accepted by OpenGoat |
| [`ce5793667746`](OG/S152cc80c9b0ffd11c95329fb0bd2c7d0.lean) | Proof accepted by OpenGoat |
| [`4e3769f24408`](OG/S72fd7b0e24b93bad19b9866c5d40c1c4.lean) | Proof accepted by OpenGoat |
| [`12697a8eef61`](OG/Sac51c5d94cabd24e13faa3605497b8d3.lean) | Proof accepted by OpenGoat |
| [`df579898a883`](OG/S9e66e95a53a4f236e5a758011e9cef9c.lean) | Proof accepted by OpenGoat |
| [`c79d9deb18fc`](OG/Sbe427cf641893f23608c01a38bb2ffd1.lean) | Proof accepted by OpenGoat |
| [`8492851047bc`](OG/Sa90a72cc4bc857b7cd423e3b5d651f71.lean) | Proof accepted by OpenGoat |
| [`7689a0cd71c9`](OG/Sfb33348226494d3ca975592837e6ded3.lean) | Proof accepted by OpenGoat |
| [`bf853a8e60a2`](OG/Sbc6db70dbccafc5209f5c9e2e6733988.lean) | Proof accepted by OpenGoat |
| [`fd6159cdb4a7`](OG/S862528e39c794ed9127059122a4dd0cf.lean) | Proof accepted by OpenGoat |
| [`607d29b678c0`](OG/S5669cd6dbaae16fe808a3bcec5b0f53d.lean) | Submitted for OpenGoat review |
| [`3f53c085f44b`](OG/Sef0825fd3795f14ee5b5165ae496bdd4.lean) | Proof accepted by OpenGoat |
| [`a5ab53ac883c`](OG/Sffa8fb02a658db3fe13a82fa18f1c781.lean) | Submitted for OpenGoat review |
| [`5df784608b1a`](OG/S96b8718b9beca3d7c154d4af7a783423.lean) | Proof accepted by OpenGoat |
| [`47e5ac6c7bc5`](OG/S72cf74c965e510a698c48782a102f6dc.lean) | Proof accepted by OpenGoat |
| [`6def4dc9f3a2`](OG/S453558b9cb35aed66abcbb20124d087d.lean) | Proof accepted by OpenGoat |
| [`6501e764e5ef`](OG/Sb5680e581135fa9c3c47b63787918bb8.lean) | Submitted for OpenGoat review |
| [`e790bffa694e`](OG/S1f715dafa0ad8a36767173647b32e898.lean) | Submitted for OpenGoat review |
| [`ae6f5d4a6254`](OG/S33e0715466faa8da939bee15ba505ef4.lean) | Proof accepted by OpenGoat |
| [`d1c12457a290`](OG/Sd5ffb1e3edb50fdbd440a20c00217872.lean) | Proof accepted by OpenGoat |
| [`0640f3d6ea45`](OG/Seb5d7b62166925ae0a6137503c33297c.lean) | Submitted for OpenGoat review |
| [`d4fa28a0fc26`](OG/Sea3f0c987c233a342ed4003aa90d9a50.lean) | Submitted for OpenGoat review |
| [`7807350b9123`](OG/Seb72bdb1b63064305504892301edbcf2.lean) | Submitted for OpenGoat review |
| [`47355cd926d8`](OG/Sb0cd580a622300742093082eb205f5a4.lean) | Submitted for OpenGoat review |
| [`a541f988748f`](OG/S829ea56a3b690bcb4f58b75901ef1292.lean) | Submitted for OpenGoat review |
| [`b7f6d419d6f0`](OG/Sffad7fc3bc2f09fe04c20475e224a75a.lean) | Submitted for OpenGoat review |
| [`001370cdfef0`](OG/Sc79807d3cbd8b35072ab8cee8222b2e8.lean) | Submitted for OpenGoat review |
| [`147c8a181c9c`](OG/S34bad748cdfebc4e7e1c5087c517a2aa.lean) | Submitted for OpenGoat review |
| [`a5838fcb04b3`](OG/S4f98dbd6566a843e1ce6baf3085368a3.lean) | Submitted for OpenGoat review |
| [`3b76a6add3e9`](OG/Sa1757e164c15b5ec5b704141b1cc603e.lean) | Submitted for OpenGoat review |
| [`f8821759296e`](OG/Se28091130f66a85826bf194afcd3a5dd.lean) | Submitted for OpenGoat review |
| [`a9daee469149`](OG/Se5333d1fc6e4bd96f9bb8798073db499.lean) | Submitted for OpenGoat review |
| [`252386dd1bef`](OG/Split/S1e3513cb875ed709ae1b116fe0c5255e.lean) | Certified split accepted by OpenGoat. This split alone does not prove its parent. |
| [`d14b50858d3e`](OG/Split/S22e19a1383e89d76147357836cea5a02.lean) | Intermediate file. The full proof of this task is listed above. |
| [d1867b5015cb](OG/Split/S38ebdb4b6ac4ce1a87a2ae8f7b8862d4.lean) | Certified reduction accepted by OpenGoat. |
| [49f366e362c4](OG/Split/S0b18da183ec4b606fb3f15f7ffb7d04d.lean) | Certified reduction accepted by OpenGoat. |
| [a10b98f70ca6](OG/Split/S56ffc3ef0132835424d1146751ed2db0.lean) | Certified reduction accepted by OpenGoat. |
| [db80e0a09121](OG/Split/Se983092b088d1bb2c3bba1b4e3f5f137.lean) | Certified reduction accepted by OpenGoat. |
| [6a53e27c3a52](OG/Split/S1d9bcc2ac04d0650553e69d766e119ba.lean) | Four cases for the internal marked edges. Local check passed. OpenGoat accepted the reduction. |
| [3133b4b4464c](OG/Split/Sba7e52be856c1278fd74d8084584b724.lean) | Six-row weight problem. The [tables and integer verifier](Certificates/AG3133) check every case. Submitted for review. |
| [7e78ec229929](OG/Split/Sdeabb6f08adb0fdc012026604afd36a3.lean) | Small row supports. Four types of arcs reduce the price test to integer weights. Submitted for review. |
| [d6a0bb6092e3](OG/Split/S0b5f2e041ab123795e14841227338941.lean) | Large row supports. The rows are determined by five, six, or seven columns. Submitted for review. |
| Remaining 161 answers | Local Lean check and GitHub publication only. The OpenGoat board listed none as open at review. Individual public records showed 89 accepted and 68 verified with other file hashes, three moot and one settled. These are public task states. No service credit is claimed for these files. |

The [singleton-row reduction](OG/Split/S1e3513cb875ed709ae1b116fe0c5255e.lean) replaces unknown maximal rectangles with row sets and groups eight initial column masks into four pairs. It also proves that at least one of the eleven remaining rectangles must have height ≥ 7 or width ≥ 10. Otherwise 67 required row memberships would have to fit in at most 66 places.

## Reproduce a file

Use the Mathlib environment of the OpenGoat P vs NP judge image pinned below. Run the chosen source by itself with `lean -j2 OG/<filename>.lean` from this directory. The base fork and its default branch do not supply this environment. Each table links the short OpenGoat task identifier to its source. To verify a local copy, compare its Git blob ID with the corresponding entry in this branch.

`images.opengoat.com/judge/pnp@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`

### SAT modules

The SAT search files import definitions from the OpenGoat task closure. Copy both sources using the paths below and verify their SHA-256 digests before compiling them in the pinned environment.

| Source | SHA-256 |
| --- | --- |
| `PEqualNP/Defs/ProofComplexity.lean` | `c75fde5933550d478fe76a0e5d2153f886f1c919e2c2823b68a5426211797784` |
| `PEqualNP/Defs/Search.lean` | `2df0484c0554e95c92bcedd7af3c3db95aa944d894dfe7c59bf6589d7c1368e5` |

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -o PEqualNP/Defs/ProofComplexity.olean PEqualNP/Defs/ProofComplexity.lean
lean -j2 -o PEqualNP/Defs/Search.olean PEqualNP/Defs/Search.lean
```

### Affine geometry

From the repository root in the pinned judge environment, compile these local imports in order. The table is defined explicitly in both the geometric and the rational calculation. The rigidity proof uses both definitions on the same cells.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -o OpenGoat/Computations/OddLines.olean OpenGoat/Computations/OddLines.lean
lean -j2 -o OpenGoat/Computations/AffineProfile.olean OpenGoat/Computations/AffineProfile.lean
lean -j2 -o OpenGoat/Computations/CoverEnergy.olean OpenGoat/Computations/CoverEnergy.lean
lean -j2 OpenGoat/Computations/FourLarge.lean
```

[CoverRank](Computations/CoverRank.lean) and [ExactCatalog](Computations/ExactCatalog.lean) can each be checked independently with Mathlib.

### Supplementary files

From the Computations directory, put the current directory on LEAN_PATH alongside Mathlib and the supplied project definitions. The following commands build two further arguments in dependency order.

```sh
lean -j2 -o SeparatedCodes.olean SeparatedCodes.lean
lean -j2 SixRowCover.lean
lean -j2 -o HammingBand.olean HammingBand.lean
lean -j2 -o WeightedBand.olean WeightedBand.lean
lean -j2 -o BandProtocol.olean BandProtocol.lean
lean -j2 BandLeaves.lean
```

[Finite660.lean](Computations/Finite660.lean) is self-contained with Mathlib. Its conclusion is Finite660.length_three. Both this proof and the [original proof](OG/Se983092b088d1bb2c3bba1b4e3f5f137.lean) use an explicit sequence of logical implications. The Python checker is optional.

Run `lean -j2 TwoLetters116.lean` to check the sharp bound. `ShortWords.counts` verifies the catalogue, `ShortWords.all_116` excludes all 116 entries and `ShortWords.first_level` constructs the single-letter examples. `ShortWords.optimal_uniform` combines both directions. `ShortWords.layout_case n hn` gives the original unrestricted-length claim at any zero-based index `n` with `hn : n < 116`. Check the earlier files `WidthTwo103.lean` and `WidthTwo116.lean` separately because they share declarations.

## Browse the answers

### Hamiltonian tours, copied constraints and verification

| Task | Result | Lean statement |
| --- | --- | --- |
| [`995317a678c1`](OG/S1e6664d3207145ad1507a31b50d499d2.lean) | Proof | Prove injectivity of the expanded Hamiltonian successor |
| [`281c3b161335`](OG/S0be4a3e9205e3f86e0aace025c1b1392.lean) | Proof | Transfer exact-one satisfaction from copied Boolean rows |
| [`2b117c98dbfb`](OG/S44ae250b31a5fcb486c28dbecb7a795d.lean) | Proof | Recover exact counts for copied occurrences including repeated variables |
| [`b3cfd2480604`](OG/S7964f0bf8f80effd018c6046d8f1792d.lean) | Proof | Check every expanded tour edge including block boundaries |
| [`beffc346711f`](OG/Sa62afc98273e04d5c4c67f89084528ba.lean) | Proof | Recover source blocks from coincident exit successors |
| [`51467b601ff2`](OG/S5615d950804c1d51d9390c16752c9aab.lean) | Proof | Prove row-major indexing respects the lexicographic order of copies |
| [`f4a620bdb422`](OG/S40a70b55b28db7f7585768aa7fcb983a.lean) | Proof | Bound the unary encoding cost of all copied constraint slots |
| [`1b181fad16cc`](OG/S455952acb153bb75b4960ef3e46e0861.lean) | Proof | Bound the number of variables and argument slots after copying |
| [`8d9e47d25a21`](OG/S5e0e5510f23a7ae263456a30e4ef1a45.lean) | Proof | Decode unary-length packet headers and prove clipping preserves exact acceptance |
| [`2c247a6929eb`](OG/Sbc9bdb9f7f8f4d45ddfe3dc772d04ee1.lean) | Proof | Attain the 3n minus 2 exact-one span-program bound over the binary field |
| [`bb873e385ad8`](OG/S4d27769f5c244a8be30803ceb5803fb8.lean) | Proof | Give canonical pivot coefficients for every exact-one input |
| [`d9f3723896ac`](OG/S387d9839e716f8561d0d14c42b71167c.lean) | Proof | Eliminate the supported repairs on both sides of each pivot |
| [`e237e0665b8c`](OG/S40fd6d1bb56fcc4a59ea7cbdbdabc7bc.lean) | Proof | Characterize exact-one inputs by the two strict pivot sums |
| [`3510a61c9e53`](OG/S29a6b7a9f1dad1fd5786cdb97e30fe2f.lean) | Proof | Prove surjectivity of the allocated witness interval for all local lengths |

### Algebraic complexity and linear obstructions

| Task | Result | Lean statement |
| --- | --- | --- |
| [`841250549cff`](OG/Sa89b820ab592ceaf8600b5cc4ccf7453.lean) | Proof | Prove the affine determinant size obstruction for the permanent in characteristic zero |
| [`ce496de360e9`](OG/S7ca62e8f057357f3f905e8aa27665fb8.lean) | Proof | Evaluate the permanent on scalar identity matrices by the Leibniz sum |
| [`20df02fc9dda`](OG/S735c8e82dfc63eebbca9ffa05e52b358.lean) | Proof | Restrict an affine determinant representation to a pure power on a line |
| [`e2443601a572`](OG/S242d6354b7bdc29430e0b60631d5f6b8.lean) | Proof | Exclude high-degree monomials from smaller affine determinant pencils |
| [`c52798f6f1bc`](OG/Sb4665c88dd34a583b1f14fc124a2fba1.lean) | Proof | Force the identity permutation on the four changing determinant cells |
| [`486c9326135d`](OG/S2bfe42692339b0bb1b891ef6171fa73f.lean) | Proof | Prove strict negativity for every nonzero matrix and scalar pair |
| [`d73e601e0986`](OG/S3670c853c243d2e1449e41ae44ab8b85.lean) | Proof | Deduce the dimension obstruction from a strictly negative quadratic form |
| [`13746027bbd7`](OG/Sc69f60b03082da09d3a88cd9a639a296.lean) | Proof | Reject large two-direction contributions with a shared row budget |
| [`1aab84e78766`](OG/S35d73b544fc93b9705af8a76a388a526.lean) | Proof | Find a common nonzero signed null vector for three four-column factors |
| [`9ff1d43f9a31`](OG/S5b737524493f5c9543e6bf6cdaae6a74.lean) | Proof | Undo both changes of context in the bilinear score table |
| [`bbd90bf58f30`](OG/Sb449cbd2943071b132685c67f18dca55.lean) | Proof | Separate a one-bit interaction into six ordinary rank-one terms |
| [`f1953bac2c18`](OG/Sa145208e9ccf64dc7987ff4e40a48658.lean) | Proof | Recover reverse weighted orthogonality at the exact diagonal rank |

### Matchings, signs and bridge constraints

| Task | Result | Lean statement |
| --- | --- | --- |
| [`9748dde94787`](OG/S834d13f3aa7cdaff64b5119d32165416.lean) | Proof | Isolate the all-zero word by cancellation between two oriented ring matchings |
| [`84ce2f10f51f`](OG/S76b95849b2b922e36b8b3ad2ae65585d.lean) | Proof | Prove a single oriented matching cannot isolate the all-zero word |
| [`04d70fed8f40`](OG/S7208a70b5bc65dfca50a6a6262a62b01.lean) | Proof | Bound Edmonds search visits by the number of ordered pairs |
| [`ba8283cf16dd`](OG/S629b5efb0e3db9c88d8f0a5ac2470ec5.lean) | Proof | Derive inner-set coverage from an exhausted edge scan |
| [`649442b78fb6`](OG/Sec3a185a51b4097463baf0d50b36eba1.lean) | Refutation | Refute isolated-pattern feasibility with one enabled edge and an omitted third label |
| [`738ea62c99ee`](OG/Sfff23f2019b93f69f50da0ddc95339d3.lean) | Proof | Reindex the complete path sum by its distinct pairs of codes |
| [`fafb4edffa4a`](OG/S3e91b08f9968b3f40b5873644eea02d6.lean) | Proof | Characterize bridge rejection by exact exhaustion of forced endpoint labels |
| [`8f493e486a64`](OG/S630a02ee877dac20fa16d49dcb2f6d2e.lean) | Proof | Count the union of both possible terminal-bit tag sets |
| [`3c1e83c4c31b`](OG/S68acd2658eed94d2ef62b19740f9b2b4.lean) | Proof | Count exactly the tags common to both terminal-bit slices |
| [`aa9500190458`](OG/Sc59e3ce94e4a6f84e2b80186fcd1f9b8.lean) | Proof | Encode every forced terminal label with one trit per neighboring pair and terminal bit |
| [`b17882f958b0`](OG/Saf92304262b1f98c0d87a29470249514.lean) | Proof | Extract the exact nonzero diagonal from the bridge support without fixing its amplitudes |
| [`6824127ee2d1`](OG/S354fd8bd3e44219ccec2059c4c5ec342.lean) | Proof | Locate the unique bad pivot at the center of a length-seven witness |

### Weighted cuts and threshold scans

| Task | Result | Lean statement |
| --- | --- | --- |
| [`aa93e4562a8d`](OG/Sd36ae286d596fc66118b1bbd8776866d.lean) | Proof | Characterize when the descending MAX-CUT threshold scan selects nothing |
| [`c836cea6ab8b`](OG/S008f9e2b6d344faa59f68f37da155561.lean) | Proof | Rule out a scan winner on any zero-mass MAX-CUT residual |
| [`71864031b093`](OG/Sd9187b9103281e59f5d23fcc6db600b3.lean) | Refutation | Refute the unparenthesized MAX-CUT failure equivalence with a negative edge |
| [`3ad91adc872f`](OG/S4e6ca5fd29d1c1e4d0600178314bb812.lean) | Proof | Recover an admissible score row from the scan result |
| [`0f28d7977337`](OG/Sd5249cb73accb57f84ce445bccd5f363.lean) | Proof | Prove the threshold scan maximizes the score ratio and breaks ties by largest threshold |
| [`a2ae78b13730`](OG/S8ae358b60f04bf3d0fb9f8ee678802a7.lean) | Proof | Reconstruct a threshold scan at any prefix with repeated event keys |
| [`4953c908eab4`](OG/Sf4aaf9363d6716f42979411db286079a.lean) | Proof | Prove strict MAX-CUT improvement over half the mass removed by the scan |
| [`afda69790989`](OG/See934e60040a35dc28d1b24a5f2f3349.lean) | Proof | Lift a stopping tie to a bound at every positive real threshold |
| [`69d657f8e08e`](OG/S094eb6fd6e1f3db1fd25a91dea259dea.lean) | Proof | Derive both score recurrences at consecutive thresholds including coincident endpoints |
| [`2d72add97466`](OG/S049f2008f7620524d3a3b83ec4680be7.lean) | Refutation | Refute the unguarded recursion equivalence with a zero vector and one negative edge |
| [`f4ee83fd2a56`](OG/S6a6af40e199896c2a708cb4f94e9d578.lean) | Proof | Control adjacent corner mass for two crossing near-minimum cuts |

### Padding, resource bounds and encodings

| Task | Result | Lean statement |
| --- | --- | --- |
| [`a7449e8f9aea`](OG/Sabfd1526ce6c29735345034927cddf4e.lean) | Proof | Confine table mismatches to the unpadded address range |
| [`47e942c1ab5b`](OG/S94a7d013cedc9654987188376aa5f6bb.lean) | Proof | Extend code hardness to malformed inputs with a valid default |
| [`77df5b52e790`](OG/S941118a2cdc99eaafa38f62d301382a3.lean) | Proof | Force the balanced index above a prescribed threshold |
| [`163a7b38d9a8`](OG/Sdb0f1d43fabdfdc8980470b7ddb51850.lean) | Proof | Prove eventual exponential domination by finite differences |
| [`22a6cbfcc6b3`](OG/S9df1d4c5a23e30c0d3af50f4aa52d574.lean) | Proof | Choose one threshold for additive and powered padding errors |
| [`8677045559a6`](OG/Sf3128c877afbc78d336ee856b38041a1.lean) | Proof | Eliminate the formula-size logarithm by splitting at the table bound |
| [`529869a7833b`](OG/S444452911ccb1d548a48f58ca5abb225.lean) | Proof | Transfer the cubic size bound uniformly to all balanced padding lengths |
| [`0d72a9896b33`](OG/S76cb05ac36d0b955089441258be17389.lean) | Proof | Give an explicit clock counterexample for every fixed saving and constant |
| [`d70edd95f2ef`](OG/S1cd3099d39d997307c82c99251f06d60.lean) | Proof | Decode all square-shell addresses while avoiding each forbidden residue |
| [`98b7ada6b33c`](OG/S80f3c1b526356b430021700370073c3c.lean) | Proof | Bound table length and normalized circuit width by a single polynomial |
| [`7fbe1a092e00`](OG/S84834ebca2394aea371d52fb2ef1b8e6.lean) | Proof | Find an unreserved square-shell start below half a prime period |

### Tag capacity, error counts and packing

| Task | Result | Lean statement |
| --- | --- | --- |
| [`b1a3aafb06e9`](OG/Sc5e143ffa1dab3078a34f91704d13cf3.lean) | Proof | Bound witness multiplicity using an injective tag and residue map |
| [`d21597bc05ac`](OG/S9bb8a2f2e542f1f682ffbc7e5f3f312a.lean) | Proof | Bound every low-error subset of threshold columns by tag capacity |
| [`84e6f96d6ddf`](OG/S5a90a38faff3d485750195afb0499c12.lean) | Proof | Cover separating tests for equal tags by their two error sets |
| [`73cf8e08f2e7`](OG/S6fab062f66021b5226e9f8a1af02ff84.lean) | Proof | Bound displacement from the midpoint of a possibly truncated tag block |
| [`b8ee8a89788a`](OG/S515dfbd50662911f5d95c68d4fbf864c.lean) | Proof | Prove residue uniqueness within a bounded tag class |
| [`f7f7fddfb7f0`](OG/Sa4c287668efef9cf1cf91efcdd8889ff.lean) | Proof | Attain the sharp tag capacity using midpoint threshold predictions |
| [`cf43e2e9fb37`](OG/S3a76a5846a3b33caad438409e07a5122.lean) | Proof | Establish the sharp robust tag bound for test-dependent predictors |
| [`9fa8b38018f2`](OG/S6221eed51b4722e6831bdcb2584bc3cc.lean) | Proof | Lower-bound total prediction errors by counting over-budget columns |
| [`404f6d30d566`](OG/Sd9bf932005b4c96c6dd3b179d47b9e21.lean) | Proof | Transport simultaneous observations across a disjoint enumeration of retained rows |
| [`422cbcb97431`](OG/Sf0982c0cced36fcc9959da1afb9dcc7d.lean) | Proof | Pin the capacity jump at 49 fixed cells and bound the excess by 56 |
| [`1e9b49a23ac3`](OG/Scca8fc1c6d66bdcdbf40cd80f4fbeb74.lean) | Proof | Prove saturation and the exact fixed pattern at separation fifteen |
| [`44b939a92765`](OG/S84da0d0ead0669c25ff0d340c918ece2.lean) | Proof | Derive the three exact center-capacity thresholds for a 48-cell residual |
| [`53c45290749d`](OG/Sb7101626e0b9c3918badaaea24707cb4.lean) | Proof | Derive the conditional excess bound of 41 at separation thirteen |
| [`ac8ca280d686`](OG/S034ab0d9ea30e696f0a01d8390f5cf00.lean) | Proof | Transfer any seven-set packing exclusion on 43 cells to a uniform capacity bound |
| [`91fbc955362c`](OG/Sd571be94c2dabb6ef28af4727ac11fe3.lean) | Proof | Realize every possible residual union size from four through eight |

### Subcubes, schedules and limited observations

| Task | Result | Lean statement |
| --- | --- | --- |
| [`802122845e4e`](OG/S959f13416b7d8d85d5ac4da3e38edbff.lean) | Proof | Enumerate all Boolean suffixes with exactly one index per subcube |
| [`b3bbb8cead36`](OG/S59c570c6f255e7ac21e4e8067ba8c414.lean) | Proof | Show that a suffix mismatch kills a midpoint basis weight |
| [`a1897a652f73`](OG/Sb7f9d6be67438619f75f867d8847490a.lean) | Proof | Evaluate the midpoint query on one two-bit table entry |
| [`1cf87719e3ea`](OG/S3833de1dc46407ab6531dd91760a67cb.lean) | Proof | Construct a nonempty table invisible to a vanishing field count |
| [`7f4602b3b3cb`](OG/S1ca5cf48a233d35100274d92a155e0ce.lean) | Proof | Prove the subcube midpoint test detects local Boolean OR |
| [`19f037592d14`](OG/S99e761a3f0b5cffbafbd10f537948477.lean) | Proof | Characterize exactly which repeated slot schedules admit a legal trace |
| [`320a4d0dd374`](OG/S1fb12bb323e99dc7cad32b37a09b641f.lean) | Proof | Compress all incoming linear tests to one input time per slot |
| [`d04c132d6067`](OG/S62fc7a11d27c104bbc4be5c158b5548b.lean) | Proof | Count vacancies exactly after every legal slot update |
| [`4fabbc051ffb`](OG/S08564c74b606fa397e36037015a2918a.lean) | Proof | Prove uniqueness of coverage in every optimal local OR schedule |
| [`f58169b47e3c`](OG/S96b681f4a1c1e4b74773116152db324a.lean) | Proof | Balance every nonempty hitting list at logarithmic protocol depth |
| [`fff73b063d53`](OG/S3e9de9ab942994ef75d72cf1a2a3886f.lean) | Proof | Prove a product lower bound on monotone protocol leaves from subadditive weights |
| [`9b44a6bc1b5c`](OG/Sf3fac00be8b6ecd0e5443ff368b25656.lean) | Proof | Exclude a menu cover using a heavy first choice and a residual weight certificate |

### Oracle slices, incidence and counting

| Task | Result | Lean statement |
| --- | --- | --- |
| [`ea643a8a5c12`](OG/Sc488631ace03da0bad161c2d3bb8b5b6.lean) | Proof | Preserve all completed pass counts under fresh slice replacement |
| [`a46d4bac280a`](OG/S10f73e3123156f19bc3a47172e57bd7a.lean) | Proof | Update the exponential weight by the extra pass indicator |
| [`de723c472d22`](OG/Sc66a4d2626c249e3d9a53e143c5b0231.lean) | Proof | Turn the slice pass cap into a multiplier bound |
| [`d387b1bf2f6c`](OG/S95e75a3caa79694b904bcf1aa60bbdd3.lean) | Proof | Reindex paired oracle assignments by an involutive slice swap |
| [`45a3698d2aec`](OG/S12aa84a6abaf204ece0c39634b42d7b7.lean) | Proof | Average over a fresh oracle slice while fixing previous weights |
| [`e3405725f5d6`](OG/S158c499dafe2872aac1a408449b4a274.lean) | Proof | Derive an affine incidence discrepancy bound from unit codegrees |
| [`ea8e11a6210d`](OG/Sd80d740e753fb83414b950b3af58f1d3.lean) | Proof | Lower-bound odd support by high multiplicity and short-row counts |
| [`c2b6e8c52382`](OG/Sc22a7090d8297ccee8bd743acef132bd.lean) | Proof | Charge every minority or tied vote to a halving of the surviving pool |
| [`861e679f27d1`](OG/Sf9ce4ba0ab84ed3288ccf4dbc3c7021a.lean) | Proof | Give an integer-parameter bound on exposed cells from three ordered moments |
| [`e086fbb5c4c5`](OG/Sd5bc96cf6d70de6813fd491901da960c.lean) | Proof | Bound residual coverage on every selected column subset |
| [`6d9a67338536`](OG/S96b29335ae8a8ac90721df965452c27c.lean) | Proof | Bound residual coverage on every selected row subset |
| [`3d51e8a9c44a`](OG/Saefeb0e6401de2b820e9ba832a5e9708.lean) | Proof | Lift triple constraints to a quadratic weight bound by deleting one index at a time |
| [`93184fd74972`](OG/S700ff15e70793511ac98858807d547af.lean) | Proof | Charge the overlap of all five remaining rectangles against the exposed union |
| [`ff2c44a6ffa6`](OG/Sf0986698da6f71acf321ab2cd1cac3c7.lean) | Proof | Bound off-column excess by row and column prices with truncated corrections |
| [`3e1c67a04aa9`](OG/S9e86fbf98200cac8778797f4b4bc6d45.lean) | Proof | Characterize when the outer two rectangles miss the lower-left cell |

### Diagonal rank and separable representations

| Task | Result | Lean statement |
| --- | --- | --- |
| [`2abc7362014e`](OG/Se78ef24c3b063cdbec283dac4fccacd0.lean) | Proof | Bound the number of rational diagonal labels by the number of separable terms |
| [`0d7840429837`](OG/S62701cd230205e1549252cddea779fab.lean) | Proof | Exclude a three-term integer representation of a nonzero four-label diagonal |
| [`46fa46a1758e`](OG/S3a0436009ea18aa609e582733de1cd46.lean) | Proof | Factor the difference of two orientations when opposite sides are fixed |
| [`b2f710d53565`](OG/S14f0fdb0fad2a870b8d1c76b7618168b.lean) | Proof | Transport a fixed-side representation through any finite relabeling |
| [`7187a841364f`](OG/Sd15b34fea5398bbd7de549b49bfaf16b.lean) | Proof | Expand a summary product into terms supported on the two prescribed fibers |
| [`887874ee3f3c`](OG/Sa56e702897c6df18b7059cfa56488af7.lean) | Proof | Separate the weighted color sum using either fixed side, including empty label sets |
| [`17f69882d894`](OG/S44128d9fc9339a91f5dc4ea12fe96576.lean) | Proof | Exclude dependence on earlier states via a separating continuation |

### Finite coloring and endpoint constraints

| Task | Result | Lean statement |
| --- | --- | --- |
| [`3c9a7e9db89a`](OG/S25fb4c926ecfafa9e662a5292685d0a6.lean) | Proof | Exclude the bridge-free cell (1,3) for fixed omissions 1122 and 3322 |
| [`f834aa691eaa`](OG/S94f2cd06d4569dd37f73df3c63aa9dbe.lean) | Proof | Exclude a bridge at the second diagonal of the fixed omission gadget |
| [`39ff762546c2`](OG/S385819a1fd53c756b8e5b7a26b02aae8.lean) | Proof | Exclude a bridge at the third diagonal of the fixed omission gadget |
| [`aa7b6cf4e118`](OG/Sec603fc48bc9e433a9cadbb4aabda85c.lean) | Proof | Exclude a bridge at the first diagonal under the paired edge rules |
| [`8e2103599815`](OG/S1ab1f03869db5a80c4e11650540ebcb3.lean) | Proof | Classify the three possible forced labels at an active link between distinct omissions |
| [`b86b91235f61`](OG/S3c6cde0545473adb5fffbf48db361d53.lean) | Proof | Exclude the bridge-free cell (1,2) for fixed omissions 1122 and 3322 |
| [`3c14c4f5ec6b`](OG/S05c28d2a5d3ece2662aff9d1b04a7447.lean) | Proof | Exclude the bridge-free cell (0,3) for fixed omissions 1122 and 3322 |
| [`2a7016e267a3`](OG/Scbf8a320f3a3c5fa767a8005a528e2b3.lean) | Proof | Normalize nonconstant three-center assignments under a color permutation |
| [`695eed7b2ac7`](OG/Sbb5b00f07be3a4c1497c501a10aa88e7.lean) | Proof | Construct compatible singleton masks under every allocation of the three center bits |
| [`c0418c30546b`](OG/S628f38abd7ad0893a04290b4d164c34e.lean) | Proof | Construct every bridge-free diagonal coloring from fixed path witnesses |
| [`b442e13aefec`](OG/S67ff4068f3466990dce737aec2cba2bb.lean) | Proof | Determine the forced endpoint on all four nonconstant center patterns |
| [`4e3ddfbc6de7`](OG/Sd3af467e6c32d4f867e6e73a1ea064b0.lean) | Proof | Color path mask two using its isolated center and the unused color |
| [`7a131f7aff18`](OG/Sb87e86b074973ce078576a378f73fbfc.lean) | Proof | Color path mask three by reading each omitted center directly |
| [`6e97f6d50ebc`](OG/S592d7ba73a269835430eb065fa98664f.lean) | Proof | Realize arbitrary diagonal weights with independently oriented summary terms |

### Endpoint multiplicities and residual blocks

| Task | Result | Lean statement |
| --- | --- | --- |
| [`ea034aa0fe06`](OG/S3e9dcee434e0a4713e11259bdfd312fd.lean) | Proof | Force at least six residual endpoints under the multiplicity-two cap |
| [`cf0a1c3c6e22`](OG/S2203a9aae2521dc69dac611a61dd6b25.lean) | Proof | Force a fifth endpoint by charging the four private witnesses |
| [`1f9a53b65f91`](OG/S521ef40ed65f73910f5af318745b6554.lean) | Proof | Deduce a private endpoint from the forced triple condition |
| [`4a8dec982426`](OG/Sa21e20369590bdfd549ecc3c7bb2d311.lean) | Proof | Characterize equality in the eight-endpoint union bound by pairwise disjointness |

### Extremal values and approximation error

| Task | Result | Lean statement |
| --- | --- | --- |
| [`3beefcf03de7`](OG/S2fed24a7883e3df31cc80f8c20338c23.lean) | Proof | Characterize every mass-six input at unit output radius |
| [`05130f91622e`](OG/Se36b752e98134d25e3104cb435dfecfa.lean) | Proof | Prove uniqueness of the least-squares fit with two exceptional observations |
| [`3fccb5baf0ba`](OG/S7be10bcb02c1fb68d5d79243f05336b3.lean) | Proof | Certify the normalized fourth-error lower bound from the exceptional pair |

### Verifier tapes, reachability and encoding

| Task | Result | Lean statement |
| --- | --- | --- |
| [`faf2136b9778`](OG/Sd3cfefccb3010ccbd9fa102f7923611a.lean) | Proof | Bound projected sparse supports by padded position codes |
| [`ff80fbf34025`](OG/S71e55ba96d1e321429331a081e593d87.lean) | Proof | Retain the average triple failure count at a single cyclic offset |
| [`0f18e3caa4eb`](OG/S72066a71e623abb020dc431b270ed8a8.lean) | Proof | Propagate proportionality beyond a single toggled row in triangular recurrences |
| [`1bb8d33b2538`](OG/Saa05a2887bf7542fe47f3c5d3c45da50.lean) | Proof | Cover every legal address using fixed-width little-endian bit strings |
| [`ced24a38973f`](OG/S522a14be002634cf71e076fce006e862.lean) | Proof | Control the number of tapes with too many faulty query seeds |
| [`759bc4b508c3`](OG/Sa6c6f10f27b80f4fcf39241d6247f7e6.lean) | Proof | Preserve completeness after charging both ideal rejections and simulated errors |
| [`8b77ad1f9af2`](OG/Sc1ccad54fb3f76bce082018e2daf8f8c.lean) | Proof | Prove the exact walk-length semantics of repeated squaring on a reflexive graph |
| [`41b070a1492b`](OG/S0530524e7e1217ec8ab440ff686d4ece.lean) | Proof | Pool surviving prefixes by tally while preserving every feasible key |
| [`526e4db03e99`](OG/S03a30ae9de569ff2fa138c6f99c561c7.lean) | Proof | Preserve the padding lower bound after integer truncation |
| [`d4fbe07045da`](OG/S92a965989ac540f7f0728310972a86c5.lean) | Proof | Lift a two-position discrepancy bound to all retained blocks |

### Weighted labels and three-colour readers

| Task | Result | Lean statement |
| --- | --- | --- |
| [`2532adab79b5`](OG/Se4b2b295c8fffcf56d8ad2aaba4b67ce.lean) | Proof | Evaluate the weighted sum over all Boolean labels on a face |
| [`55b5fd6f00b3`](OG/S752edada5f49fb0a9bb875b3a7bb372f.lean) | Refutation | Refute the two-letter three-colour exclusion with a zero common score |
| [`4f6218a56da3`](OG/S7e81e9cd283cf8552b4895bfe782906d.lean) | Proof | Exclude reversed three-colour scans by determinant rigidity on two letters |
| [`e25a30a4d6f7`](OG/Sa70f2a84ff5d9a3165de848a9d462906.lean) | Proof | Exclude forward three-colour scans using the slope forced by mixed words |
| [`d14b50858d3e`](OG/S22e19a1383e89d76147357836cea5a02.lean) | Proof | Exclude all dependent-output paired scans for layout 962 |
| [`b8958466d636`](OG/S671c4a654b174a74a505fe9f45a4b1f9.lean) | Proof | Rule out two products per colour for the forward ac/ac/ad layout |
| [`6b7b4748c1b4`](OG/Sa9eaa02a6a5eb087621086a983ed5ebc.lean) | Proof | Exclude forward ac/ac/ac scans with two products per colour |
| [`1839a4dff724`](OG/S975b4337302de1f783e24046ea16b187.lean) | Proof | Exclude reverse ac/ac/ac scans with a common score |
| [`0108eac7c350`](OG/S2bd4ca70aca2490c834dc0e123c90aca.lean) | Proof | Exclude forward ac/ac/ac scans with a common score |
| [`05715e8ef417`](OG/Sb017b6a6705fcea84c77b1c0af92fc32.lean) | Proof | Exclude forward ac/ac/ac scans with one product on arbitrary lengths |
| [`cc4ee3c4a0da`](OG/S0d4777c5a7c9947b634d11bb9359ab7d.lean) | Proof | Exclude reverse ac/ac/ac scans with one product on arbitrary lengths |
| [`9882835c1d9c`](OG/S1ca33ea50a5358238bdd0e6a16ada5b3.lean) | Proof | Exclude a shared score for the forward ac/ac/ac reader at arbitrary lengths |
| [`98e19c0b938a`](OG/S4a70d3f75e7233edfdc98599ca7efd47.lean) | Proof | Exclude a shared score for the reverse ac/ac/ac reader at arbitrary lengths |
| [`452f96db28c7`](OG/S2f42bdf7ba93b043af0b2adfb813c728.lean) | Proof | Exclude a shared score for the reverse ac/ac/ad reader at arbitrary lengths |
| [`d1867b5015cb`](OG/S38ebdb4b6ac4ce1a87a2ae8f7b8862d4.lean) | Refutation | Refute the layout 74 exclusion with explicit three-dimensional integer matrices |

### Affine plane geometry

| Task | Result | Lean statement |
| --- | --- | --- |
| [`0dd5fe486be4`](OG/Seff0d88b953b91570d26ba050b106a6f.lean) | Proof | Prove the sharp area bound 54 for every row set of the affine plane of order five |

### Graph encoding, circuit restrictions and verifier bounds

| Task | Result | Lean statement |
| --- | --- | --- |
| [`777964c3e7bd`](OG/Sd43bc2199239350bff17b863ea6922e8.lean) | Proof | Transfer a separator lower bound through a restriction with a shared constant |
| [`fc632831ee41`](OG/S0531d62547b8c2e25509d777245a051a.lean) | Proof | Reserve wire zero and prove that the shifted input indices stay disjoint |
| [`24f41258f81e`](OG/S140bcda4b6bea17051ec2921f86f1f4a.lean) | Proof | Bound vertex search and square storage by the triangular edge-word length |
| [`00c57ea87c72`](OG/S2dbeb0a21328d73c71f4e2046cb0fde1.lean) | Proof | Bound the search for a positive vertex count including the empty suffix |
| [`0f8831e68819`](OG/Sbb6841d750f91601af1b90e40f1dca62.lean) | Proof | Extract an assigned endpoint lost in a strict MAX-CUT residual step |
| [`ffa430a6e717`](OG/Sd1c10420451c5627cf8f17ec82070752.lean) | Proof | Bound excess acceptance by charging exceptional tapes and individual seed errors |
| [`72c595b2c15a`](OG/S3b8a13375cc085fc3a1815c83a00e73c.lean) | Proof | Keep only unassigned endpoints in the residual MAX-CUT graph |
| [`b2c9fedcbe14`](OG/S68ceec88a6f00f4776599a5c02e3e18e.lean) | Proof | Bound the row and marker budgets of a unary-prefixed edge word |
| [`4dd4b36f88c8`](OG/S49a3f5369c6bf6282555ef959725d1b9.lean) | Proof | Prove unique parsing of a unary budget followed by an arbitrary suffix |
| [`c5f9cd9ab3e0`](OG/S5593dc0dfece6bbe4eaa29fdb0158275.lean) | Proof | Bound every active MAX-CUT orbit by its remaining endpoint budget |

### Paired integer scans and the first error at length seven

| Task | Result | Lean statement |
| --- | --- | --- |
| [`09e76af7cedd`](OG/Sbd4a77545c273b6f09e0f47d67f92f8e.lean) | Refutation | Exhibit a length-seven separation for coupled integer readers |
| [`06ad6a810e14`](OG/Sc3ce04ccc2e4c69cb8fc0658e6933fac.lean) | Refutation | Resolve the two-reader length-seven question by an explicit integral witness |

### Cubic tables and degree bounds

| Task | Result | Lean statement |
| --- | --- | --- |
| [`670f24ddc668`](OG/S9fbcf8f1e2fc09b1840449ae4234a493.lean) | Proof | Strengthen the cubic flat-subcube bound from 74 discarded coordinates to 52 |

### Seven-variable divisor obstructions

| Task | Result | Lean statement |
| --- | --- | --- |
| [`b9d3c1c46396`](OG/S6b481715fb5144f70edc32e651cd8454.lean) | Proof | Exclude all fifteen sorted multisets with no distinguished spoke |
| [`475a92014883`](OG/Sa4b9063541ef110bd117d2b70e8eb133.lean) | Proof | Rule out all 34 six-spoke multisets by bit sums and weighted edge counts |
| [`97b94aec8630`](OG/S8bab48168822c6ae7969fa663c7eecc5.lean) | Proof | Settle 185 mixed spoke distributions with kernel-checked row and edge certificates |
| [`49f366e362c4`](OG/S0b18da183ec4b606fb3f15f7ffb7d04d.lean) | Proof | Prove the six-marked-vertex obstruction on seven vertices in full |
| [`6a53e27c3a52`](OG/S1d9bcc2ac04d0650553e69d766e119ba.lean) | Proof | Reduce the integer certificates for the three marked vertices |

### Linear algebra and weighted certificates

| Task | Result | Lean statement |
| --- | --- | --- |
| [`5eeba4b84ab9`](OG/S959bb8d8762e5259c53a40aa00538551.lean) | Proof | Bound the total coordinate charge by the dimension of a common span |
| [`82b2c3350fa3`](OG/S83c99eb4e8cf0dcdcbbaa226a395b33e.lean) | Proof | Count 102400 recovered rows by a transversal theorem for arbitrary order q |

### Zero-gate samples and output wires

| Task | Result | Lean statement |
| --- | --- | --- |
| [`97f6c702dd5d`](OG/S7b7625f2cd7e7988eb2c30678457d002.lean) | Refutation | Refute the zero-gate equality criterion with one positive all-ones row |

### Two-reader obstructions for reverse scans

| Task | Result | Lean statement |
| --- | --- | --- |
| [`9ff57abcd10b`](OG/S75fd926b8dd376ec10c4abc5957cbc67.lean) | Proof | Exclude layout 981 using two-letter tests and a rank-one update in arbitrary reverse dimension |

### Two-reader obstructions for forward scans

| Task | Result | Lean statement |
| --- | --- | --- |
| [`db80e0a09121`](OG/Se983092b088d1bb2c3bba1b4e3f5f137.lean) | Proof | Exclude layout 660 by length-three words and a kernel-checked propositional certificate |

### Failure density for rational readers

| Task | Result | Lean statement |
| --- | --- | --- |
| [`463db80bd7ac`](OG/Sdae2b738e67b758f56d67034d117f2a7.lean) | Proof | Prove the two-reader pair failure density bound by counting disjoint colour classes |

### Two colours with the blank transition

| Task | Result | Lean statement |
| --- | --- | --- |
| [`c3917dc7f5b1`](OG/S734e32bd044021681bc831a1bcf6a5d4.lean) | Proof | Exclude layout 772 using two blank-equivalent colours and words of length two |
| [`c104f4a47b10`](OG/S125832fc9b6ac7f8b1117349183767e0.lean) | Proof | Exclude layout 110 using two blank-equivalent colours and words of length two |
| [`b2d62f5c9331`](OG/S47e24ad4b6196c3e3bc0a11235f0ca54.lean) | Proof | Exclude layout 872 using two blank-equivalent colours and words of length two |

### Product scores from the all-ones initial state

| Task | Result | Lean statement |
| --- | --- | --- |
| [`0ea3b99e7fd4`](OG/S393d0230900e1ecb0d3d128e04588c03.lean) | Proof | Exclude all-ones readers in layout 110 via the two-colour blank obstruction |
| [`8da04df53e18`](OG/S1d27b88bf4b22d0f78ef7b6ac2bf69de.lean) | Proof | Exclude all-ones readers in layout 772 via the two-colour blank obstruction |
| [`4a7813bb6a23`](OG/S947b81c3230715e3678e42999d31c27e.lean) | Proof | Exclude all-ones readers in layout 210 via the two-colour blank obstruction |
| [`9577ffd96b7a`](OG/Sbb98c5a26e866302f25da81d66b8e818.lean) | Proof | Exclude all-ones readers in layout 620 via the two-colour blank obstruction |
| [`6111fbbbc4d0`](OG/Sbe2104535cb3eb3c13de840ee9c4ab32.lean) | Proof | Exclude all-ones readers in layout 321 via the two-colour blank obstruction |
| [`a7a74cca74fa`](OG/Sf49fc291bc139696a3572d13dfe99876.lean) | Proof | Exclude all-ones readers in layout 420 via the two-colour blank obstruction |
| [`77365d0fea77`](OG/Sac504e33c043e8358b0b685b1825dc80.lean) | Proof | Exclude all-ones readers in layout 100 via the two-colour blank obstruction |
| [`9593cf3ef8de`](OG/S62c72d88a6270e0f3beb1fee6d805432.lean) | Proof | Exclude all-ones readers in layout 820 via the two-colour blank obstruction |
| [`5cf4a8b721a8`](OG/S01289e2ade643e4c9efdff7442e192b4.lean) | Proof | Exclude all-ones readers in layout 921 via the two-colour blank obstruction |

### Bilinear scores in two dimensions

| Task | Result | Lean statement |
| --- | --- | --- |
| [`9384bc04f7bb`](OG/S0369cbbd2e5ecfb77cc7a0877470ba89.lean) | Proof | Exclude width-two bilinear layout 110 by a plane kernel and rank-one blank switch |
| [`34ec22a5be8c`](OG/S6e0d96a0ee10cac144f5fbeeb9b7f276.lean) | Proof | Exclude width-two bilinear layout 720 by a plane kernel and rank-one blank switch |
| [`390d098771d3`](OG/Sca456f039c540d6dcfd73eaa9f425b60.lean) | Proof | Exclude width-two bilinear layout 400 by a plane kernel and rank-one blank switch |
| [`3c704e7981c7`](OG/Sb02df7441d8e9276df85ef853863c3a6.lean) | Proof | Exclude width-two bilinear layout 421 by a plane kernel and rank-one blank switch |
| [`2efeeb7cb800`](OG/S64afde0685b9eef9eaf507887e8e066d.lean) | Proof | Exclude width-two bilinear layout 832 by opposite blank transitions and a rank-one colour update |
| [`6a4b4312ad5c`](OG/S38a4e5f7515cf2087926a5ac8d395d83.lean) | Proof | Exclude width-two bilinear layout 942 by opposite blank transitions and a rank-one colour update |
| [`af7201459774`](OG/Sa5c82111f0372258fada986ddbc34c99.lean) | Proof | Exclude width-two bilinear layout 761 by opposite blank transitions and a rank-one colour update |
| [`4a09cf8961d1`](OG/Sbda5b479441277bd24b5bfa259ba9351.lean) | Proof | Exclude width-two bilinear layout 852 by opposite blank transitions and a rank-one colour update |
| [`8abeceb9eabb`](OG/S7bd18ae61cbd3bcdb247ce146213811a.lean) | Proof | Exclude width-two bilinear layout 331 by a single blank-equivalent colour |
| [`4f3c5dc0d7ad`](OG/Sa3c902aedcdfe4ead969766567d98fc6.lean) | Proof | Exclude width-two bilinear layout 642 by a single blank-equivalent colour |
| [`2b28f98fca04`](OG/S748694f74e2d16fa5f5ca6b0c8380f7e.lean) | Proof | Exclude width-two bilinear layout 650 by a single blank-equivalent colour |
| [`74bd63f4eb13`](OG/Sfb87869748097bcee95a52d518cbb751.lean) | Proof | Exclude width-two bilinear layout 531 by a single blank-equivalent colour |
| [`f4ccecd9dff2`](OG/S25713ecd92db4f6127c8822f66b1ebb2.lean) | Proof | Exclude width-two bilinear layout 550 by a single blank-equivalent colour |
| [`d4aed79bf76f`](OG/Se02c6cc0c492dc7246407ddcde09e4da.lean) | Proof | Exclude width-two bilinear layout 431 by a single blank-equivalent colour |
| [`746ac23e3f6b`](OG/Se42b1adfeae7530d0b300af0d4a141cc.lean) | Proof | Exclude width-two bilinear layout 541 by a single blank-equivalent colour |
| [`d4862987bbe5`](OG/Se3da46c467d6bc3024e7281c2b23ee29.lean) | Proof | Exclude width-two bilinear layout 430 by a single blank-equivalent colour |
| [`c01d28415bbb`](OG/Sa389f8201b6b1adf8717ed338a0f013d.lean) | Proof | Exclude width-two bilinear layout 440 by a single blank-equivalent colour |
| [`f49c1638b36e`](OG/Sf1761474ff1c367ce35a2edce720dd50.lean) | Proof | Exclude width-two bilinear layout 651 by a single blank-equivalent colour |
| [`32b8f885a297`](OG/S09cb91d9d98bc2e88eff97127af69f76.lean) | Proof | Exclude width-two bilinear layout 630 by a single blank-equivalent colour |
| [`96e8461a78af`](OG/S8452743f809046816d828b92e3b9d2a0.lean) | Proof | Exclude width-two bilinear layout 662 by a single blank-equivalent colour |
| [`6acdd19662e1`](OG/Sfa8b84ff25813d53d4e9ff76006f222f.lean) | Proof | Exclude width-two bilinear layout 810 by a plane kernel and rank-one blank switch |
| [`d66c7148b683`](OG/Sb7dc6b367499a19f1803f2e9964c94ef.lean) | Proof | Exclude width-two bilinear layout 821 by a plane kernel and rank-one blank switch |
| [`ef93fded7295`](OG/S7e8ee9f1a96b49906ab84f9cb0e3507b.lean) | Proof | Exclude width-two bilinear layout 100 by a plane kernel and rank-one blank switch |
| [`ba3f60942795`](OG/S84014ced4930db1d225bd03e90d9bd53.lean) | Proof | Exclude width-two bilinear layout 433 by the dimension-four score kernel and rank-one updates |
| [`3f4526424483`](OG/S86d0ae32cde85a44eedd48abeef0fac5.lean) | Proof | Exclude width-two bilinear layout 633 by the dimension-four score kernel and rank-one updates |
| [`10c9286e8d4f`](OG/S327d82d6492d511761144ae673926fae.lean) | Proof | Exclude width-two bilinear layout 443 by the dimension-four score kernel and rank-one updates |
| [`d2d6cc62956c`](OG/Sab6bbaacb3519043b8eb3ce0af6be536.lean) | Proof | Exclude width-two bilinear layout 772 by a plane kernel and rank-one blank switch |
| [`f99f025d1a4e`](OG/S1b80216559943d289078cf047f640d30.lean) | Proof | Exclude width-two bilinear layout 221 by a plane kernel and rank-one blank switch |
| [`494ae142656e`](OG/Se62fa2d6a0000fa1d86ec34eb6700500.lean) | Proof | Exclude width-two bilinear layout 620 by a plane kernel and rank-one blank switch |
| [`db9a313005e4`](OG/S5f44b9c2e66e3476c6ab8e955caa9916.lean) | Proof | Exclude width-two bilinear layout 310 by a plane kernel and rank-one blank switch |
| [`4f066a8bb575`](OG/S73322a2764d5761321bdf1976bee42c5.lean) | Proof | Exclude width-two bilinear layout 510 by a plane kernel and rank-one blank switch |
| [`e76f8ce04bba`](OG/Scc46e3917c0513fbf5a8125ec654eb47.lean) | Proof | Exclude width-two bilinear layout 321 by a plane kernel and rank-one blank switch |
| [`81f71bf64877`](OG/S1865240299f8b8cbea4887894e1c2c0f.lean) | Proof | Exclude width-two bilinear layout 872 by a plane kernel and rank-one blank switch |
| [`6b9466c85850`](OG/S70deefcaac6928977d0eb97caaa469e7.lean) | Proof | Exclude width-two bilinear layout 521 by a plane kernel and rank-one blank switch |
| [`cf392c063f01`](OG/S15c50a2c8720e6f782d68c9dcb74299f.lean) | Proof | Exclude width-two bilinear layout 921 by a plane kernel and rank-one blank switch |
| [`9b554b635e66`](OG/Sa53ee496ce67d03a9b640e6c147ba8e4.lean) | Proof | Exclude width-two bilinear layout 666 by the dimension-four score kernel and rank-one updates |
| [`6dd7189145fa`](OG/S285c10a35f649843d1bbadee604cf3e4.lean) | Proof | Exclude width-two bilinear layout 200 by a plane kernel and rank-one blank switch |
| [`40c846341395`](OG/S64b41c3f65fe7d5e885e0dffd1365e5d.lean) | Proof | Exclude width-two bilinear layout 730 using opposite blank transitions and a rank-one update |
| [`6cb4feab68f3`](OG/Sb3d1ee009295e67ae7dbf4a7c84e8db6.lean) | Proof | Exclude width-two bilinear layout 740 using opposite blank transitions and a rank-one update |
| [`b76fbd8a4b3e`](OG/S5cfbdff1c2d142a96ca5355c4deb1909.lean) | Proof | Exclude width-two bilinear layout 751 using opposite blank transitions and a rank-one update |
| [`8a0024a6a5f4`](OG/S6722e78671acd7b7ff3f5d4cdf33129f.lean) | Proof | Exclude width-two bilinear layout 552 by a single blank-equivalent colour |
| [`64c4101466b8`](OG/S7b87c76471d3e61928f8d14e94e5d160.lean) | Proof | Exclude opposite width-two by width-three readers without the extra determinant assumptions |
| [`fe54c0b9ba9e`](OG/S29b2c96482d2898b6da69f03e913f179.lean) | Proof | Exclude forward width-two by width-three layout 137 by stabilizing the flag actions |
| [`49aaefd5eb90`](OG/S7d0e5efd11a1b8f5425a59026574af4a.lean) | Proof | Exclude forward width-two by width-three layout 155 by stabilizing the flag actions |
| [`e4b62fbe7c2a`](OG/S55fcc9e4cd4df13b28c2953e7a10fc9c.lean) | Proof | Exclude forward width-two by width-three layout 166 by stabilizing the flag actions |
| [`5ebff121d4cd`](OG/Sacc7dd2f8cbeeb861fc26d535f63a9ef.lean) | Proof | Exclude forward width-two by width-three layout 172 by stabilizing the flag actions |
| [`99de8550723f`](OG/Se5eb486912407ae49ca6b523c3689dc5.lean) | Proof | Exclude forward width-two by width-three layout 195 by stabilizing the flag actions |
| [`ee61e2c9915c`](OG/Sd94d1e4b9c09f868e894d53285cce4af.lean) | Proof | Exclude forward width-two by width-three layout 160 by stabilizing the flag actions |
| [`6def4dc9f3a2`](OG/S453558b9cb35aed66abcbb20124d087d.lean) | Proof | Exclude all opposite width-two and width-four readers of layout 161 through three letters |

### Bilinear scores in dimensions two and four

| Task | Result | Lean statement |
| --- | --- | --- |
| [`e76e74d31c46`](OG/Sbc20b031ee04353ac80b516030be2c8e.lean) | Proof | Exclude width-two by width-four layout 180 with forward reading directions |
| [`48900766b9ac`](OG/S8b4386f2a32391fdbc15bd07c2dfda7a.lean) | Proof | Exclude width-two by width-four layout 98 with forward reading directions |
| [`069672ed4068`](OG/S5a405522eb08b32e7648f449c67ec521.lean) | Proof | Exclude width-two by width-four layout 106 with forward reading directions |
| [`d8837f0e952c`](OG/S0529a97f5ab1095531eeb684ba7dcf12.lean) | Proof | Exclude width-two by width-four layout 148 with forward reading directions |
| [`80d01eaf8967`](OG/S2e2b9b2270bb396e2b4a8e78867a130b.lean) | Proof | Exclude width-two by width-four layout 76 with forward reading directions |
| [`a711d11cd674`](OG/Sbcce8709dbc8652ae37df1db837c4ea6.lean) | Proof | Exclude width-two by width-four layout 34 with opposite directions using two blank-equivalent colours |
| [`9c223952f5ae`](OG/Sea1a08253467b13056c3d92756ed06cd.lean) | Proof | Exclude width-two by width-four layout 40 with opposite directions using two blank-equivalent colours |
| [`ff8fa7cbd286`](OG/S7775900432bcca52307ea4782937a47a.lean) | Proof | Exclude width-two by width-four layout 29 with forward directions using two blank-equivalent colours |
| [`44a00d3e9a16`](OG/S22971456568afa4f10112b8564812f81.lean) | Proof | Exclude width-two by width-four layout 34 with forward directions using two blank-equivalent colours |
| [`3ff6f8345645`](OG/Seff6e8b3f5c9cb1ab8cbf2211d3873df.lean) | Proof | Exclude width-two by width-four layout 22 via the common kernel of mixed pairs |
| [`0422c10defca`](OG/Sc83acf94ca173b62264f3e3b0d0ef8a0.lean) | Proof | Exclude opposite width-two by width-four layout 11 using at most six letters |
| [`b693dee4c172`](OG/S8656da5a5c9e13ba71fa05bcd96bb977.lean) | Proof | Exclude width-two by width-four layout 52 with forward directions using two blank-equivalent colours |
| [`29f06c4dfff1`](OG/S23f97cab4df0afb514fef153fb8f74fd.lean) | Proof | Exclude forward width-two by width-four layout 5 by stabilizing the flag actions |
| [`c67bc32a1d01`](OG/Sae5acc04d735560fb4fa261f2b6e18fa.lean) | Proof | Exclude forward width-two by width-four layout 12 by stabilizing the flag actions |
| [`752deb659a8d`](OG/S6ac92838160a3cee1aceffd7ba366c5c.lean) | Proof | Exclude forward width-two by width-four layout 11 by stabilizing the flag actions |
| [`d06a4c202b59`](OG/S4adf609015f8718c29f200476ba41f59.lean) | Proof | Exclude forward width-two by width-four layout 47 by stabilizing the flag actions |
| [`e8e6e25973e5`](OG/S47f35050bc81fb3101981c7dd1f1ce95.lean) | Proof | Exclude forward width-two by width-four layout 42 by stabilizing the flag actions |
| [`d481e2aa0217`](OG/S8976dc8d8cd9277a43dbcac39420ac36.lean) | Proof | Exclude forward width-two by width-four layout 24 by stabilizing the flag actions |
| [`d33a358d667c`](OG/S03dfbdfb02d6d27a03d0c5251071a381.lean) | Proof | Exclude width-two by width-four layout 61 using two colours equal to a blank in the second reader |
| [`944c7e8671f6`](OG/Se34cb197e89a63d8b552cec3ff149a91.lean) | Proof | Exclude width-two by width-four layout 58 using two colours equal to a blank in the second reader |
| [`dd20c5f304b7`](OG/S4e8be07ead4648333671de0bbf58e927.lean) | Proof | Exclude width-two by width-four layout 73 using two colours equal to a blank in the second reader |
| [`2d4c76215557`](OG/S30abaaab68843c0a13f3d5d00dcbe9d7.lean) | Proof | Exclude width-two by width-four layout 66 using two colours equal to a blank in the second reader |
| [`4ef95eea34c2`](OG/S2429db026420756dcff1904d8d4033f5.lean) | Proof | Exclude forward width-two by width-four layout 59 by stabilizing the flag actions |
| [`2f2d4503bcec`](OG/S1217c9d40efdc106525eaa00befb2472.lean) | Proof | Exclude forward width-two by width-four layout 71 by stabilizing the flag actions |
| [`6e3c0e41ed37`](OG/Sc0eb7cb3dc355e3374a58e203397511b.lean) | Proof | Exclude forward width-two by width-four layout 77 by stabilizing the flag actions |

### Recovering SAT assignments

| Task | Result | Lean statement |
| --- | --- | --- |
| [`d7b8d748d0e8`](OG/Sa98a7c58be3954627d6287a06d3e717d.lean) | Proof | Read any pinned Boolean variable from positive singleton membership |
| [`f2b755ca0005`](OG/S7c195237f9e117c68656f57dbe0ae17f.lean) | Proof | Prove that a greedy SAT scan preserves satisfiability even with repeated variables |
| [`d6cc4753565a`](OG/S18b1adff18bba9f1e9f98a192398591c.lean) | Proof | Show every scanned literal leaves a unit clause in the final SAT formula |

### Guarded reader subcases

| Task | Result | Lean statement |
| --- | --- | --- |
| [`114b8a693871`](OG/S1fa843d0d1c64b472956d94467ded2eb.lean) | Refutation | Refute the guarded layout 203 subcase with two nonzero coordinates |
| [`2a76f6767883`](OG/S083f7f89facdc9208d079b71c92576cd.lean) | Refutation | Refute the guarded layout 203 subcase with nonzero first coordinate only |
| [`6b0d4832eec6`](OG/S44fd0f89dc1530817670a6059f4b648b.lean) | Refutation | Refute the guarded layout 203 subcase with two zero coordinates |
| [`7d61bf8f0e77`](OG/S736acf68d9b507548f2ff8861d15aa86.lean) | Refutation | Refute the guarded layout 203 subcase with nonzero second coordinate only |
| [`eeb29454159c`](OG/S14aad9bbbbc480bc5f2221103362678a.lean) | Refutation | Refute the guarded forward exclusion with an integer pair of widths two and four |

### Opposite-order readers in layout 14

| Task | Result | Lean statement |
| --- | --- | --- |
| [`3f844f46255c`](OG/S479f5647de0eb064159169b021c67a1b.lean) | Proof | Exclude opposite-order readers by projecting six suffixes through the blank switch |
| [`b8d8d9e5ddb2`](OG/S98b0d3eec173c7eabfa8831dee6afb80.lean) | Proof | Prove the reverse blank case by transposition for arbitrary finite reader dimensions |

### Additional results for finite readers

| Task | Result | Lean statement |
| --- | --- | --- |
| [`3234a3c36cae`](OG/S587b2d9504e809e59aad52f4b581b67d.lean) | Proof | Bound the number of fully covered degree-three points among twelve affine ovals |
| [`dda2ad83974b`](OG/S07abafe7bcc7a4fd5ce3ad2ea3da34e2.lean) | Proof | Force single-step stabilization in the ab, bc, bd scan from nine short tests |
| [`bced59ecbf7a`](OG/S0476a5a6ee426c25ba1c3b3252f6f51b.lean) | Proof | Show that thirteen affine ovals leave gaps that no one rectangle can cover |
| [`dfc26a6f54d3`](OG/Scc115bd885aaf90ec3ade56074794f79.lean) | Refutation | Construct an integer witness for forward layout 12 through length two |
| [`fa5d63b4c391`](OG/Scf6ae79740923eac6ef3110fd43123bb.lean) | Proof | Exclude layout 103 when the forward initial state ignores the blank flag |
| [`0a70c017501e`](OG/Sb6088f627911d27332a2ba341e47a64d.lean) | Proof | Exclude layout 103 when the reverse initial state ignores the blank flag |
| [`dcb9304078d4`](OG/S467f15e0a9db263870aa4ba4f769821d.lean) | Proof | Exclude a completion of twelve affine ovals by two small rectangles with at least eight rows each |
| [`0a881c0b6fff`](OG/S4a728521f537b08db9e7fbd458767f1d.lean) | Refutation | Construct an integer witness for forward layout 17 through length two |
| [`14b6d96fc14d`](OG/S956fca8cc8a607048f76a2e6132e908e.lean) | Refutation | Construct an integer witness for forward layout 5 through length two |
| [`1873117eace1`](OG/Se3c35dc0e58f4c6eb47ccf29c88005f9.lean) | Refutation | Construct an integer witness for forward layout 59 through length two |
| [`1bdec75a1b5c`](OG/Sb8887742bdd7f8b195347c11f48d2952.lean) | Refutation | Construct an integer witness for forward layout 119 through length two |
| [`7c97db7c4f8f`](OG/S71063a3335a6cce50a4480c2e0ab94fe.lean) | Proof | Bound the coverage of ten affine ovals and four prescribed small blocks by counting incidences |
| [`ac5f4417df29`](OG/Sbe5e5029ad210a0df8f13b5dc7ea860d.lean) | Proof | Exclude opposite scans in layout 113 using words of length at most three |
| [`a892b11207dc`](OG/Sf6c3c3dc6f4c378e4ce69caadf55eb65.lean) | Proof | Exclude a mixed completion of ten ovals with one additional large row set |
| [`20b5c2cd9d98`](OG/Se02a25b11ad579378d17686725ed04b2.lean) | Refutation | Construct an integer witness for forward layout 143 through length two |
| [`2260376016f7`](OG/Scd6a1685d3c75a638a873b507b60ecaa.lean) | Refutation | Construct an integer witness for forward layout 189 through length two |
| [`24d9c9521ca6`](OG/S46bf42c191f118e267a089767faba80a.lean) | Refutation | Construct an integer witness for forward layout 118 through length two |
| [`26352d73871f`](OG/Sb0fd58d5087fa1452e641831623ab02a.lean) | Refutation | Construct an integer witness for forward layout 172 through length two |
| [`590d6db6ec3d`](OG/S5e70a5ea1ffbf50cdf197ad8778a24d8.lean) | Refutation | Construct an integer witness for reverse layout 130 through length two |
| [`3a340721fd03`](OG/S299af655d242e7d4d5c881341a7eb637.lean) | Proof | Rule out simultaneous completion of ten ovals by two large non-oval row sets |
| [`2d200a87e4dd`](OG/Seac80543f1160b19d489758141326b20.lean) | Refutation | Construct an integer witness for reverse layout 18 through length two |
| [`264bc51754dd`](OG/S8cdecd36f1b5b8830ce22536947a3168.lean) | Refutation | Construct an integer witness for forward layout 54 through length two |
| [`26e1d49ac03d`](OG/Sb006a2d8097a7bdda6dcf69574aad4a4.lean) | Refutation | Construct an integer witness for forward layout 0 through length two |
| [`2f86dca21874`](OG/S70276723a167a349764cb5c27d5916cb.lean) | Refutation | Construct an integer witness for forward layout 113 through length two |
| [`3806ebfc7d5f`](OG/Se203701899e34a1f8cd48df99fdb38f1.lean) | Refutation | Construct an integer witness for forward layout 125 through length two |
| [`23bd0da6e580`](OG/Sd8cc4dbfad398e37d955f2ac14adc1db.lean) | Proof | Eliminate both two-row choices in the ten-oval completion at pivot two |
| [`07eef6bfc919`](OG/Sef4e5e7b81e6eb530b98d0427c337e53.lean) | Refutation | Construct an integer witness for reverse layout 119 through length two |
| [`3d9aa84b7746`](OG/S51a18e2b5b19db63091afb96e810d3c1.lean) | Refutation | Construct an integer witness for reverse layout 5 through length two |
| [`71a9983edd8c`](OG/Se2fdd0034e8eed1b8eaf8319b1aaadc6.lean) | Refutation | Construct an integer witness for reverse layout 113 through length two |
| [`5a55b8831169`](OG/Sa2257b81298ff8c67330ac17765ac0d8.lean) | Refutation | Construct an integer witness for reverse layout 124 through length two |
| [`ff8571c8c133`](OG/S98fcc233f42fa71d3f2b704e7fd1b343.lean) | Refutation | Construct an integer witness for reverse layout 107 through length two |
| [`38348b5b16bd`](OG/S82997742c626b352d083873519ec987e.lean) | Refutation | Construct an integer witness for forward layout 83 through length two |
| [`398611e4eb99`](OG/S9c53beb661bc8ffb5221c8153cb2ff72.lean) | Refutation | Construct an integer witness for forward layout 42 through length two |
| [`7741cb882786`](OG/S4ad28fee395f243c0799e380aba86150.lean) | Proof | Rule out forward layout 82 at length three by forcing a common invariant line |
| [`621c5956007a`](OG/Sdfed13bdbdaa354c0ded1abf439b6723.lean) | Proof | Exclude opposite scans in layout 124 using words of length at most three |
| [`6728b73edb75`](OG/S33e1dc1687d4c76b97cd3eef716f94ce.lean) | Proof | Exclude reverse layout 27 by the two-letter constraints |
| [`600231989b66`](OG/S19b8c6eecefff2c430296ff94a233301.lean) | Proof | Exclude reverse layout 109 by the two-letter constraints |
| [`3d7735d2384a`](OG/S29ae7264e95fdc8215745a6f3a63d3fe.lean) | Refutation | Construct an integer witness for forward layout 82 through length two |
| [`56b89b2895f1`](OG/Sc7aa5daf9eb342d5d3353a305ab58d65.lean) | Refutation | Construct an integer witness for forward layout 124 through length two |
| [`7a64add1117a`](OG/Sdf415984885fbe215a9055381f22c121.lean) | Refutation | Construct an integer witness for forward layout 219 through length two |
| [`97a2edea9047`](OG/S1c0ebdd917d4e6c4e3e3540170eab5a2.lean) | Refutation | Construct an integer witness for forward layout 11 through length two |
| [`9fb3a3417d8a`](OG/S5a05734cf58529b891d93823164d2b41.lean) | Refutation | Construct an integer witness for forward layout 112 through length two |
| [`f4d3ab42d8ef`](OG/S51632a5ce8984db59a120bfc118b8cdc.lean) | Refutation | Construct an integer witness for forward layout 166 through length two |
| [`f5eea09d5d43`](OG/S27905b4bf130e67b5ba2343cc1d1422d.lean) | Refutation | Construct an integer witness for forward layout 107 through length two |
| [`570b0f5da318`](OG/Sc14be203f268aede9a997871bc7ad6a9.lean) | Refutation | Construct an integer witness for reverse layout 12 through length two |
| [`7151fb245e38`](OG/S7c4cfa52295c80213419bff94fcf287f.lean) | Refutation | Construct an integer witness for reverse layout 155 through length two |
| [`74a8b22e9257`](OG/Sb7a8dfea2614b36d6c20e7c431ee2178.lean) | Refutation | Construct an integer witness for reverse layout 166 through length two |
| [`792b7a578950`](OG/Se93beadf103160dc71e798cdf592abe9.lean) | Refutation | Construct an integer witness for reverse layout 195 through length two |
| [`956d7834827c`](OG/S5152374f073ee86c0174be1f6f4e859e.lean) | Refutation | Construct an integer witness for reverse layout 59 through length two |
| [`3d7fbba9e0a1`](OG/Sed5e1fe4d22543622d1bc162a606b2de.lean) | Refutation | Construct an integer witness for forward layout 6 through length two |
| [`4d6004d6ff02`](OG/Sfa7c68f6f9bb583d75e2cb86068bdb14.lean) | Refutation | Construct an integer witness for forward layout 23 through length two |
| [`904a32763ced`](OG/S0822f636f5ec845b5e2c4c2362519388.lean) | Proof | Certify a weighted lower bound of eleven rectangles for the column-eight residual cover |
| [`3d2f6f827031`](OG/S2386e63b76ef666ac052bae33a88bf8e.lean) | Proof | Prove the sum of residual cover costs is at least 55 for mask 5640 |
| [`b43e5bbd38fc`](OG/S02ae618780ed11407f3f5e8c13d9cb47.lean) | Proof | Rule out forward layout 24 at length three using the last split at the missing colour |
| [`ff3c2f3f4f05`](OG/S47b1093d08e5ad2ce43ab25f47ad9397.lean) | Proof | Exclude forward layout 37 by a plane obstruction at length two |
| [`4e283d2ce5d0`](OG/S0e83e7a7e6232a9afd885840226f235a.lean) | Refutation | Construct an integer witness for forward layout 30 through length two |
| [`4f44627f1c19`](OG/Sa244378ed2890ebb12a2848bb8a87f01.lean) | Refutation | Construct an integer witness for forward layout 190 through length two |
| [`58de0e5dee6e`](OG/S41d17889c5bc33d43d05c04be43fde2a.lean) | Refutation | Construct an integer witness for forward layout 71 through length two |
| [`5fb6ffb6b85d`](OG/Sd137cce7e1b43d36ee3511777de0cc71.lean) | Refutation | Construct an integer witness for forward layout 24 through length two |
| [`7c901f0eee2e`](OG/S2ca78dcbd59baebde37f1583d36ad059.lean) | Refutation | Construct an integer witness for forward layout 88 through length two |
| [`7f81b03cf9f3`](OG/Sa68b3a4fbc7ddad14055117d9f3677f8.lean) | Refutation | Construct an integer witness for forward layout 18 through length two |
| [`8d35d7cc9e85`](OG/Sbece0dc1660f6ad9e0a2dae0ec6bed66.lean) | Refutation | Construct an integer witness for forward layout 48 through length two |
| [`7a425e21ab85`](OG/Sdb0a2d066ba33390e8537f49c3e9dd9f.lean) | Proof | Exclude forward layout 193 by separating three right states and collapsing the blank |
| [`5506b2130003`](OG/S9deed09a6e0e789ddbceda88443c6918.lean) | Proof | Classify the three possible shapes of a high-gain rectangle |
| [`994bf8b7af1e`](OG/S2ddf10306ea27cb9d8b0d2c58a309875.lean) | Refutation | Construct an integer witness for forward layout 53 through length two |
| [`9a9919e0feb8`](OG/S8e792a6b062631d7df4fd896aa81847c.lean) | Refutation | Construct an integer witness for forward layout 77 through length two |
| [`ba8772fd6066`](OG/Sa2107fe067994f8a074352e5febd2286.lean) | Refutation | Construct an integer witness for forward layout 196 through length two |
| [`bfe7d18aac78`](OG/Sd0cdbebb7c0e9f2ac7234bb9adcdf7bd.lean) | Refutation | Construct an integer witness for forward layout 184 through length two |
| [`d2fe733a1ecc`](OG/Sf6f3cc776ec1c0fee0f6b467362bce92.lean) | Refutation | Construct an integer witness for forward layout 137 through length two |
| [`151eeb757fab`](OG/S627d11479f8e707b0e0871171208906e.lean) | Refutation | Construct an integer witness for reverse layout 24 through length two |
| [`2354af7077d6`](OG/S3c155e9d9a7997c8ca26f0d798fbe1d6.lean) | Refutation | Construct an integer witness for reverse layout 71 through length two |
| [`39b44545a10f`](OG/S715a546db55188d21d7dbbb2b9902ec3.lean) | Refutation | Construct an integer witness for reverse layout 42 through length two |
| [`51bcfb113312`](OG/S38d5412de113f49a2a8a2bf09dbbc5dd.lean) | Proof | Exclude forward layout 1 by a plane obstruction at length two |
| [`296413354faf`](OG/Sfec7acc58eaa9223de88b89b797f387a.lean) | Proof | Exclude forward layout 2 by a plane obstruction at length two |
| [`c703a3fe8915`](OG/S9281f076f1e2c179c490aca9d3da2b8e.lean) | Proof | Exclude forward layout 114 by a plane obstruction at length two |
| [`3279bc4a0cfe`](OG/S814c67e27f59237f353a7b8774e20dd6.lean) | Proof | Exclude forward layout 20 by a plane obstruction at length two |
| [`f1909a1130a2`](OG/S3b52a4d19f8f1365cac659716a619c67.lean) | Proof | Exclude forward layout 45 by a plane obstruction at length two |
| [`be8ad0f4bd81`](OG/Sc235f52ddb93140b2df7bbc64aa2261b.lean) | Proof | Exclude forward layout 19 by a plane obstruction at length two |
| [`75e1b058ac76`](OG/Sa5188917458122fe24dfbed370218528.lean) | Proof | Exclude forward layout 132 by a plane obstruction at length two |
| [`0e9d83420698`](OG/S87b92d9049b8c0d4b0130aaaf6b4d6af.lean) | Proof | Exclude forward layout 79 by a plane obstruction at length two |
| [`e5aa7be4c591`](OG/S8622454524cd20d162b9c4e2414a8ad5.lean) | Proof | Exclude forward layout 91 by a plane obstruction at length two |
| [`ac776ea29ff7`](OG/Sf27ab692311af3a133d03f42aacad387.lean) | Refutation | Construct reverse layout 133 with one common edit per active colour |
| [`d3a249a261af`](OG/Sd486a9a1b9abe3352aac30fe48e56eb0.lean) | Refutation | Construct an integer witness for reverse layout 48 through length two |
| [`593d8524d16a`](OG/S038e7a3089fa4f633ae6004fe936e91d.lean) | Refutation | Construct an integer witness for reverse layout 77 through length two |
| [`1170edb0f9bc`](OG/S383d1065f86ba3837f0ccc15cde64c7b.lean) | Refutation | Construct an integer witness for forward layout 99 through length two |
| [`1490b1def043`](OG/Sfa654de15ec8aa2f76d35b80cfb1086c.lean) | Refutation | Construct an integer witness for forward layout 74 through length two |
| [`1a8395455368`](OG/S77083478b902e98f3aa555aa0b54d9bd.lean) | Proof | Exclude the nonzero initial-state branch of forward layout 192 |
| [`2adb436ede19`](OG/Sfbbdd309e9a0a4363875e3c2f5e7c1f8.lean) | Refutation | Construct an integer witness for reverse layout 69 through length two |
| [`2ffc2f9baad4`](OG/S7ddf233b32b3ee2812ffe071d412084a.lean) | Refutation | Construct an integer witness for forward layout 69 through length two |
| [`387852e10604`](OG/S9807700a79c1c72deae0b27bbf3a78e0.lean) | Refutation | Construct an integer witness for reverse layout 188 through length two |
| [`3c106ee2c3b3`](OG/S270529ebe13c82899c3f0560e8d035e8.lean) | Refutation | Construct an integer witness for forward layout 157 through length two |
| [`3d04690e5bcf`](OG/S8ea48afc980103c7fd0c08755735cefd.lean) | Refutation | Construct an integer witness for forward layout 75 through length two |
| [`40232fda9d75`](OG/S5c13689ce5c8485bcb819bbcd9c5fb83.lean) | Refutation | Construct an integer witness for reverse layout 75 through length two |
| [`83142a310656`](OG/S520633da78d3148fc6d21a22bee56204.lean) | Proof | Use affine symmetries to prove that the seven-rectangle loss is at least eleven |
| [`454f624a019e`](OG/Sc4e8360ab2468d563a2ae49cf5dfe046.lean) | Refutation | Construct an integer witness for reverse layout 31 through length two |
| [`4c69ddafac82`](OG/S1458931b337fdf26b912d70d0d8a3508.lean) | Refutation | Construct an integer witness for reverse layout 137 through length two |
| [`57b3f9bef489`](OG/Sa0f2d75a1827ddfb3742b851c842645d.lean) | Refutation | Construct an integer witness for forward layout 44 through length two |
| [`7f42064fa7db`](OG/S7ef2707be4863e9ba8d86a49b61f2e79.lean) | Refutation | Construct an integer witness for reverse layout 13 through length two |
| [`84741683d33a`](OG/Sf10389d3190faf625efc8e8a8757fcd7.lean) | Refutation | Construct an integer witness for reverse layout 55 through length two |
| [`9decff716f72`](OG/S76610a951febf93b0a70c4abd074e391.lean) | Refutation | Construct an integer witness for reverse layout 44 through length two |
| [`9fd04c375429`](OG/S19d82ef72c2443142af25da8518f6a00.lean) | Refutation | Construct an integer witness for forward layout 68 through length two |
| [`a7dda53dacd2`](OG/Se77a239e22b65e2a4e819280de1bb560.lean) | Refutation | Construct an integer witness for forward layout 187 through length two |
| [`b3d49b7036b1`](OG/S072d2d19f186a9d5b9db811ca00b77c1.lean) | Refutation | Construct an integer witness for forward layout 93 through length two |
| [`cf0419e7fd8e`](OG/Sab25c30ca8b70cd8fa0e6e2eabf99795.lean) | Refutation | Construct an integer witness for forward layout 181 through length two |
| [`214c94fd16da`](OG/S60e401898c8160d6c4f57b681ccf81fb.lean) | Proof | Exclude forward layout 96 by a plane obstruction at length two |
| [`fee0fb97ade3`](OG/S243a2fe5d529e580cab894924f2b178d.lean) | Proof | Exclude forward layout 110 by a plane obstruction at length two |
| [`eab546a64f76`](OG/S1c0b6e6bc52697d5918ccfc7097d8d6a.lean) | Proof | Exclude forward layout 84 by a plane obstruction at length two |
| [`a5524464a916`](OG/S774a5e573ebe3cfe3f844fcb054a9766.lean) | Proof | Exclude forward layout 116 by a plane obstruction at length two |
| [`9e227c2bb82c`](OG/S7a4315b5c29289517dae26aea4c8734e.lean) | Proof | Exclude forward layout 217 by a plane obstruction at length two |
| [`56118c499fb8`](OG/S09e4635a4f3f20ce7ad52f9fa196c78c.lean) | Proof | Exclude forward layout 9 by a plane obstruction at length two |
| [`bbb6d3c65e09`](OG/S1a27cfb5b723a5807417be175edd33da.lean) | Proof | Exclude forward layout 122 by a plane obstruction at length two |
| [`5c24292e3084`](OG/Scf215a9505441827581e1d23a8744c23.lean) | Proof | Exclude forward layout 97 by a plane obstruction at length two |
| [`df9686d5bbfb`](OG/S9c387789946173f20578d764b0c82b8e.lean) | Proof | Exclude forward layout 127 by a plane obstruction at length two |
| [`6313c320214c`](OG/S8cd849176e682c70a6b4e51022010a36.lean) | Proof | Rule out opposite layout 64 by two colours acting like blanks |
| [`0585890b57af`](OG/Sfb88ea52e5ca8f63fa82ef20e36e4fe8.lean) | Proof | Exclude opposite scans in layout 137 using words of length at most three |
| [`e29796e48a40`](OG/S4653f6c68852240387edc82df4d3fa04.lean) | Proof | Exclude opposite scans in layout 119 using words of length at most three |
| [`a6e67b54eb16`](OG/S29f569ddf2db95c332bc783fe3a4c3d4.lean) | Proof | Exclude opposite scans in layout 5 using words of length at most three |
| [`cc374e173540`](OG/Sb442cd3fec377b1fb3339437a00c183f.lean) | Proof | Rule out forward layout 77 at length three for all cut positions with ranks 211 and 011 |
| [`9702a2f64d16`](OG/S8ad134948e71fb2a2c7fc61164e89459.lean) | Refutation | Construct an integer witness for forward layout 32 through length two |
| [`b961cbe43305`](OG/S47d0893ad445d4168c0fda5fdbd00c25.lean) | Proof | Rule out forward layout 48 at length three for all cut positions with ranks 211 and 011 |
| [`db9d400eab80`](OG/S5e2525fc02c235ff15898b1eaa36feb9.lean) | Proof | Exhibit 101 distinct closed rectangles in four exact gain classes |
| [`599bd837bcd2`](OG/S3a583afcfe6491dd5ba3699db63cc7ff.lean) | Proof | Exclude a singular blank transition by two incompatible output directions |
| [`56bda1e784c2`](OG/Sbf43ec13a0461d15f82b0b74eb519cbb.lean) | Proof | Bound all column sets reaching gain 48 by a certified enumeration of 101 |
| [`7f86ffee4159`](OG/Sb3ec7a8ffbb39565d00f95ee32e37a2e.lean) | Refutation | Construct an integer witness for forward layout 57 through length two |
| [`e6fe4f41c553`](OG/Se8beca55a8d41e5aac48bb0e3f3c315c.lean) | Proof | Prove the zero transition family satisfies the fit condition |
| [`b9a791cedb26`](OG/S507e48c1ac73babd80e41ad9e689eb09.lean) | Refutation | Pass every restricted pair with independent initial and blank vectors |
| [`f1b206f47da3`](OG/Scfd46ded2b6c4f7e03ac19ad2f306fba.lean) | Refutation | Construct a reverse pair with nonsingular blank transition |
| [`871da9695ded`](OG/S811ed92f6e1f9c7b1b4934e53a96ec7c.lean) | Proof | Exclude forward widths 2 and 4 in layout 33 with the two surviving colour directions |
| [`38a54c877ca5`](OG/Sabcee9ba695a934837ebb4b69ccbb9c9.lean) | Refutation | Construct an integer witness for forward layout 51 through length two |
| [`6b9161fd5560`](OG/Sba8bcf18649608ac77f78d4b4c9770dc.lean) | Refutation | Construct an integer witness for forward layout 128 through length two |
| [`d614e48c94c2`](OG/Sa60614662639df05189057fcafedb99d.lean) | Refutation | Construct an integer witness for forward layout 215 through length two |
| [`da6235ee5cdb`](OG/Sd318795887d83a05e870beedaddeab71.lean) | Refutation | Construct an integer witness for forward layout 144 through length two |
| [`a4c928d0c565`](OG/Sed4b9c5ea9ff13112b9af0d5fa20be47.lean) | Proof | Exclude forward widths 2 and 3 in layout 164 with the two surviving colour directions |
| [`3799d77eddd6`](OG/S612f375a2385a7db134dbba7ca3aa8f1.lean) | Refutation | Build a collinear witness for the two-colour reverse restriction |
| [`2a891807769f`](OG/Sae08458582fc406c3f198259f739573f.lean) | Proof | Control the three-set overlap penalty by the affine incidence Gram matrix |
| [`524d02a23c53`](OG/S4db890e324247c44391036d6bc7fe376.lean) | Proof | Exclude forward widths 2 and 4 in layout 26 with the two surviving colour directions |
| [`962588652ed0`](OG/Sc9ab07fba12c642ddd100d96ebc3d6d4.lean) | Refutation | Construct opposite three-state readers for layout 42 and triples with two surviving letters |
| [`f1105d9dc0aa`](OG/S44d529a6329b36ceb31434a5fb825680.lean) | Refutation | Construct opposite three-state readers for layout 106 and triples with two surviving letters |
| [`a54d566372de`](OG/S45c731990114bd953120f77c4fc2e175.lean) | Refutation | Construct opposite three-state readers for layout 12 and triples with two surviving letters |
| [`d827d0625087`](OG/Seb31837e0505c09fec8c7cccbeb2416e.lean) | Refutation | Construct opposite three-state readers for layout 10 and triples with two surviving letters |
| [`a1ba30e362b9`](OG/Sc0378aab406dd2bd75f85077eb418d8d.lean) | Refutation | Construct opposite three-state readers for layout 17 and triples with two surviving letters |
| [`b7bb80f8dc3f`](OG/Sd81b02646bde706c07dd9c104afca2eb.lean) | Proof | Certify a 204-pair bound with two intersecting column sets |
| [`701d994a6567`](OG/Saea9e1f060cfe2b4bb3fb17edeb79062.lean) | Proof | Reject the zero initial state using the empty word |
| [`10b111e5e7c8`](OG/S257926ad4ce3929e382c68f48b45decc.lean) | Proof | Reject the zero initial state using the empty word |
| [`f728477795f6`](OG/Sbc9f3d868faeff8759fa257724080ee6.lean) | Refutation | Construct opposite three-state readers for layout 62 and triples with at most one surviving letter |
| [`866728d7b5d4`](OG/S627466108123863b5a2f1c516b1d49bb.lean) | Refutation | Construct opposite three-state readers for layout 71 and triples with at most one surviving letter |
| [`1c9e8995bd97`](OG/S7cba7530f1b4e6a7bf70ec3bab978603.lean) | Refutation | Construct opposite three-state readers for layout 89 and triples with at most one surviving letter |
| [`1238137acf37`](OG/Se57a796a32068dc5531efa951ffa0ac1.lean) | Refutation | Construct an integer witness for reverse layout 42 on pairs and restricted triples |
| [`ca50e2f72825`](OG/S924f59fd7d58746d35bc237baaf1f8d1.lean) | Proof | Exclude opposing scans of widths 2 and 4 in layout 65 by the reverse reset obstruction |
| [`de64c49779cf`](OG/Scd05147956d944d0c2fdd220e3e3aec3.lean) | Refutation | Construct opposite three-state readers for layout 20 and triples with two surviving letters |
| [`db4c51948261`](OG/Sfd5c2dee509c1f2221e6ee96f5eb25cd.lean) | Refutation | Construct opposite three-state readers for layout 9 and triples with two surviving letters |
| [`569bb6a74075`](OG/S040abdfb3aa24daea679d8954261c4de.lean) | Refutation | Construct opposite three-state readers for layout 30 and triples with two surviving letters |
| [`b8f2367d2fe7`](OG/S0b459baf61e0e361de32385e773ae0c3.lean) | Refutation | Construct opposite three-state readers for layout 27 and triples with two surviving letters |
| [`bd33b34a6d38`](OG/S9e22c88ec4916e62469cce5f0fb051bf.lean) | Proof | Rule out forward layout 219 at length three for all cut positions with ranks 211 and 011 |
| [`a6c2c8ce3498`](OG/S7c3e8f0924ed3ee3ece232e686c70a91.lean) | Refutation | Extend forward layout 219 to all kept-blank triples using a zero transition |
| [`8400ddb52a63`](OG/S503ad1058f1485a37db75afd0b365eb0.lean) | Refutation | Extend forward layout 125 to all kept-blank triples using a zero transition |
| [`f973c8994f97`](OG/S5977209474363d74977fb9522c981ce0.lean) | Refutation | Extend forward layout 118 to all kept-blank triples using a zero transition |
| [`834b68abb3c1`](OG/S603f4ccdf64bf8943d4d0f3585c84e45.lean) | Proof | Certify the projection bound for 43 residual pairs with exact rational and integer witnesses |
| [`7a23edc428f0`](OG/S0485672a6e0459cf523468d9d1c98758.lean) | Proof | Certify the projection bound for 66 residual pairs using 45 exact weight certificates |
| [`10daa6929116`](OG/Se0e1490da1ea7cef2e42a631e10f811b.lean) | Proof | Compute the length of an edge list after rotation, scaling and translation |
| [`614e63d5f14a`](OG/Sbb1bfcdbf05a44f37916db581ef0bb46.lean) | Refutation | Construct an integer witness for forward layout 164 through length two |
| [`375af4363e68`](OG/S859280cd2a2985ac3ae191ff430e2ecf.lean) | Refutation | Construct an integer witness for forward layout 139 through length two |
| [`89d7a500084f`](OG/Sc324fe404302d332ad0391986d8cbdc6.lean) | Proof | Certify all 102 pairs with more than six rows in the first component using shared integer charges |
| [`32b797a9ccae`](OG/S73502e642eac92e477f4f32f68e6d63d.lean) | Proof | Apply the forward rank-two obstruction with the middle right slot active |
| [`9589c90df53d`](OG/Sb918e1016ba72b3be1d0a2231ba369fd.lean) | Proof | Exclude equal left flags using a right rank-one difference on two-letter words |
| [`aab09aa26055`](OG/Sd0b1be894f46d655c69d34f7c367dd0b.lean) | Proof | Compress the inherited vertex order without increasing any edge length |
| [`35384e6ea305`](OG/S5440173db552d4e81a771b0adf7ae23b.lean) | Proof | Split a common Hamming budget between two independent syndromes |
| [`1878ffe325ee`](OG/Sbf00eff2378d884dc472f24c2bcef5ef.lean) | Proof | Bound a graph ball by placing its image in a short integer interval |
| [`70f77cd91dc1`](OG/Sa271c5a3539ade7f9763a446f94ccb74.lean) | Refutation | Exhibit a pair witness with genuinely different deletion matrices on the left |
| [`1383cb107e38`](OG/S6fa709b2e8eaa0815bad7b4eed8ecea5.lean) | Proof | Exclude five-vector rational cores by converting span tests to integer scores |
| [`4f80ffa411fa`](OG/S3f4ce84c64754ff00d7a9b37448d9db7.lean) | Proof | Prove the two-by-four reverse obstruction from pairs and blank-free triples |
| [`8e448bf40586`](OG/S9f7127f086679524dd4ada7374466df4.lean) | Proof | Prove the two-by-four reverse obstruction from pairs and blank-free triples |
| [`a85ce0aef575`](OG/Sfb6a91508d8b11ce4e7a491d467833a9.lean) | Proof | Prove the two-by-four reverse obstruction from pairs and blank-free triples |
| [`59978fe2dce4`](OG/Sb6bc6a2c1c8211a5f9afe0c97dead200.lean) | Proof | Prove the two-by-four reverse obstruction from pairs and blank-free triples |
| [`bab4b48c828b`](OG/S3f735b7e89352ef0ae8bf4057e015047.lean) | Proof | Remove the initial red dependence condition using the common triple obstruction |
| [`199b7f3916d0`](OG/S8ec8408f85764cb49e06d3cc055c1b7b.lean) | Proof | Remove the initial red dependence condition using the common triple obstruction |
| [`9e44decb3313`](OG/Sb7a73bd5c708fb7113f604e8fbfe955d.lean) | Proof | Certify all 102 pairs with at most six rows in the first component using shared integer charges |
| [`7247219895c1`](OG/S0a6b103318c46b6ca133674f586b6065.lean) | Refutation | Construct integer readers for pairs and triples with a blank at either end |
| [`e04fd1c883fb`](OG/S5233ac7e4b22f7cd6ed9218f0843c45b.lean) | Proof | Exclude three coordinates by the general 2k minus one dimension bound |
| [`4749224db521`](OG/Sd932c9d006e8c7b9c4a36c7f209f4802.lean) | Refutation | Construct integer readers for pairs and triples with a blank at either end |
| [`ab759d4f6578`](OG/Sf0fdbe1f137a580cc6dc3033227fbb0c.lean) | Proof | Project the joint witness to the missing left reader |
| [`c7aa2f0256f7`](OG/S556a17a457f0791b3e1b5902064417d9.lean) | Proof | Project the joint witness to the missing left reader |
| [`45a918eaf434`](OG/Sd04eb192cd0e81abc5e3bfc992bd0b5b.lean) | Proof | Exclude opposite readers in layout 23 by the late-left and early-right rank-one obstruction |
| [`984e073ae5a1`](OG/S7ca5e2ebdd121a61509f495d9accbdc5.lean) | Proof | Resolve the red independent case using the full reverse obstruction |
| [`e6cb379dcfa1`](OG/Sf6a654a4c89274e5f9ee3810a62aed1e.lean) | Proof | Resolve the red dependent case using the full reverse obstruction |
| [`78eb7089529d`](OG/S38f8d371417ee83b31cfe0b7710889ea.lean) | Proof | Certify the large-row branch by symmetry and a dual inequality over the weighted plane |
| [`9110a44e3f4e`](OG/Sc2ed63df1a85c9730d4504686076a270.lean) | Proof | Show that colour zero needs independent states in the mixed reverse layout 130 |
| [`823b425297ef`](OG/Sd68e241ad8689c459baa73b7583ab71f.lean) | Proof | Exclude small rational cores with colour-dependent extensions by clearing denominators |
| [`4d74e0d73657`](OG/S2258af71974fa345e56c419a9ac7fd04.lean) | Proof | Rule out forward layout 90 with fourteen tests of length at most two |
| [`0d6cafeddf49`](OG/S1f9d5700a03ce6607c2e1abb4a38cd91.lean) | Proof | Rule out forward layout 90 with fourteen tests of length at most two |
| [`e08768726a3a`](OG/S5e8b86c338f125314d4bcf32f11506d5.lean) | Proof | Certify a weight bound of 154 for every residual face avoiding rows 10 and 23 |
| [`69ac1689597e`](OG/Sab8279f918f93dd3d19e048abe8a7259.lean) | Proof | Bound the single fourfold overlap using the two low-cost column sets |
| [`3ddd82308041`](OG/S60723812a53bcc0714fa9344b725a45b.lean) | Refutation | Pass all pairs and leading-blank triples with two forward three-dimensional integer readers |
| [`91aad5b6c459`](OG/S412d222d70dc6da4c9c606f0adec3e54.lean) | Refutation | Pass all pairs and leading-blank triples with two forward three-dimensional integer readers |
| [`6fca8db92856`](OG/Sd9229d15035dcf44431c7e439be22776.lean) | Refutation | Pass all pairs and leading-blank triples with two forward three-dimensional integer readers |
| [`bd2b76e9ff98`](OG/S1d27f81e5244115b520b7c7f488e3d49.lean) | Proof | Exclude forward 221 and 001 readers when the third card may be blank |
| [`cebc2b68b1a5`](OG/S1dc67ec8f867fc42e12a3191b90bd504.lean) | Proof | Exclude forward 221 and 001 readers when the third card may be blank |
| [`bc68fabd37fc`](OG/Sb81a79e001ed5743e0d7c51520cd59f4.lean) | Proof | Exclude forward 221 and 001 readers when the third card may be blank |
| [`eb80c8ea28cb`](OG/S5de98cafd79d2d07becadde973bfb5e7.lean) | Proof | Remove the initial red dependence condition using the common triple obstruction |
| [`9e0569eeac53`](OG/S475b774a586927a47269e176f41f2017.lean) | Proof | Exclude two-by-four opposite readers with a mixed right cut in layout 130 |
| [`84f1117ae858`](OG/S03d976143f9fcb3ebe806080e01647e6.lean) | Proof | Construct 75 distinct admissible five-block multisets and certify their shape counts |
| [`6c8222895532`](OG/S66065fa7710193ef3a116266411a78f0.lean) | Proof | Bound three rare width patterns by 26 multisets via the fourfold column |
| [`5b984fe432c2`](OG/S754f1a50c8d7703e375087d5a1928862.lean) | Proof | Exclude opposite readers in layout 198 with arbitrary right width and no determinant condition |
| [`088099e88984`](OG/Sea882df6b7bfa3645b5f0d490aa347c4.lean) | Proof | Resolve the independent case in layout 130 through the mixed cut obstruction |
| [`8a746b7c13fd`](OG/Sfdd8e8c8f64dfd00c4134744234ff62a.lean) | Refutation | Construct an integer witness for reverse layout 90 through length two |
| [`f531ccc51163`](OG/S56b287182a443b9858a0c9f992c81f71.lean) | Refutation | Construct an integer witness for forward layout 55 through length two |
| [`98aee5faaa4b`](OG/Sff9d66cb30ab9862197075e9d32b4c9c.lean) | Proof | Bound the repeated width-four pattern by 49 admissible multisets |
| [`34128e1cf666`](OG/S45823afc5c9eb4c69a7dd946ac2e13c1.lean) | Proof | Exclude opposite readers in layout 198 with arbitrary right width and no determinant condition |
| [`bb4f1855da31`](OG/Sc3228e0f2b6732a36e2473b8e66d6780.lean) | Refutation | Construct opposite three-state readers for layout 14 and triples with two surviving letters |
| [`2fcd09a588ec`](OG/Se5cf83747fbcec355f57f6028c345a75.lean) | Refutation | Construct opposite three-state readers for layout 15 and triples with two surviving letters |
| [`638c41e7508b`](OG/S0c0e395a86f943ca4890e85ab107d931.lean) | Refutation | Construct opposite three-state readers for layout 47 and triples with two surviving letters |
| [`4a49bcdd4c29`](OG/Scce1cbecb58c50e7244e1f30042e7f74.lean) | Refutation | Construct opposite three-state readers for layout 52 and triples with two surviving letters |
| [`accc3fc322ef`](OG/S4acd9c63afe04e17a1d1a504336d0814.lean) | Proof | Classify all four width profiles and restrict the fourfold column to 0 or 8 |
| [`9117653ed4b9`](OG/S363c7a5579b945a579c4bc6e34adeb5b.lean) | Proof | Exclude opposite readers with a shared last cut and an invertible left blank in layout 140 |
| [`22bcac0fb72e`](OG/S24480d683749d18a0133c74cf2c236be.lean) | Proof | Exclude opposite readers with a shared last cut and an invertible left blank in layout 25 |
| [`0f0a845e1058`](OG/S7399632993ddae300881426f5fb46785.lean) | Proof | Exclude opposite readers with a shared last cut and an invertible left blank in layout 15 |
| [`a524ad7b6b40`](OG/S115853ef47a985dadb217df38b9930e7.lean) | Refutation | Construct an integer witness for forward layout 162 through length two |
| [`f04666b64f87`](OG/S09007cf098c14841585be0178a7c2d1d.lean) | Refutation | Construct an integer witness for forward layout 103 through length two |
| [`7db63de631d3`](OG/S26097fe5c4686ae5bf09d9b22084b086.lean) | Refutation | Construct an integer witness for reverse layout 30 through length two |
| [`b6cf6939725c`](OG/S8ef27bdf56d2a610123e48b22746a1c7.lean) | Refutation | Construct an integer witness for forward layout 210 through length two |
| [`249971b5ba78`](OG/S11ad090f30a0ac76cd3ca2c007d7f168.lean) | Refutation | Construct an integer witness for forward layout 15 through length two |
| [`e59b17b6b860`](OG/S2c6a631b3cdda9ce36dca282d1fa0637.lean) | Proof | Exclude forward 221 and 001 readers when the middle card may be blank |
| [`d068dd74b91b`](OG/Sfc6accc36803b68029656ba42d5234da.lean) | Proof | Exclude forward 221 and 001 readers when the middle card may be blank |
| [`02c980ba1984`](OG/Se9bb563689f3e223550f78fe99645d7a.lean) | Proof | Exclude forward 221 and 001 readers using only red and blue on blank-free triples |
| [`0a712d3aaa01`](OG/S8a3115d07aab4125babb24607b8b8090.lean) | Proof | Exclude forward 221 and 001 readers using only red and blue on blank-free triples |
| [`78507dfd949d`](OG/Sc8ae629a69e9bf23dac4b17ef6040f43.lean) | Proof | Exclude opposite readers with a shared last cut and a singular left blank in layout 133 |
| [`4c9e22348ec5`](OG/S6d955b1526f373fb9a7aeb2b2af30f35.lean) | Proof | Exclude opposite readers with a shared last cut and a singular left blank in layout 25 |
| [`14e2725e006a`](OG/S06b8978fae96fa1d6750071e7ed2c160.lean) | Proof | Exclude opposite readers with a shared last cut and a singular left blank in layout 15 |
| [`93d02324234f`](OG/Sfb8bd507b0cc4c4a72a4929919acc950.lean) | Proof | Exclude forward 221 and 001 readers using only red and blue on blank-free triples |
| [`b58306bf5103`](OG/S21fa340dc78aad8954fae9d786487d6a.lean) | Proof | Force the residual area bound for nine rectangles and a two-colour completion |
| [`7cb756e219cd`](OG/S72686e731da03ad66da6e4dfdf4a2453.lean) | Proof | Rule out the singular case with two early right cuts in reverse layout 144 |
| [`a78b17eb9e9d`](OG/S379491876a38f552c68c5ad61cd5f781.lean) | Proof | Rule out the singular case with two early right cuts in reverse layout 26 |
| [`59f0cae82f85`](OG/S39dca3c57cbd26f19aa4406ec5ead50c.lean) | Proof | Combine singular and invertible obstructions for reverse layout 32 |
| [`dc5caadc8912`](OG/S32bfaddf9a41a19ab2c17971bc5315ac.lean) | Proof | Exclude opposite readers using the common blank action on two colours |
| [`9f195347ec30`](OG/Sb62725efaccf2ccedc11d89c75d85513.lean) | Proof | Exclude opposite readers using the common blank action on two colours |
| [`056328bcb0eb`](OG/Sdc3de5c39cbf68561b496183e108281d.lean) | Proof | Exclude opposite readers using the common blank action on two colours |
| [`75bbf727d4a5`](OG/S5ac79a13cdbcb57fe079df47f2197f76.lean) | Proof | Exclude opposite readers using the common blank action on two colours |
| [`604c210d06f6`](OG/S87fb8803e96b59daf038e6bdd268b02e.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 15 |
| [`89a497d995c5`](OG/S925c365419d0efc606de5c6ff6eaaee1.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 26 |
| [`53b1c585f26f`](OG/S7b428955a8239ebfcb0c409128e1e6c3.lean) | Refutation | Construct an integer witness for forward layout 156 through length two |
| [`8e3244657b4f`](OG/S4de9ff8f7d4410b8d29a1a46feaad598.lean) | Refutation | Construct an integer witness for forward layout 49 through length two |
| [`292e18aa2e98`](OG/S19fd8736d1c16620189788a9a38168a3.lean) | Refutation | Construct an integer witness for forward layout 133 through length two |
| [`160682184770`](OG/S7bc8d107e7898fe94d0586d608cba467.lean) | Refutation | Construct an integer witness for forward layout 8 through length two |
| [`ba233e420bbc`](OG/S69ba3c782c24556cc2642f507a7fff48.lean) | Refutation | Construct an integer witness for forward layout 33 through length two |
| [`d8606284a3f4`](OG/Sc46edb6126ece5de2b22d24485fd8164.lean) | Refutation | Construct an integer witness for forward layout 13 through length two |
| [`b64ecfc0786e`](OG/Sb5f5091d8f2f6f8ee703b973133d7be6.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 144 |
| [`59fc1da1b5f7`](OG/Sa63e07a15c601beaab37b67d82d48e9d.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 133 |
| [`65a154ad1e8e`](OG/S5b20256d27e187f36fd59b5c896ff4b1.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 90 |
| [`c02914ffacbf`](OG/S02cdee4fe84645569718bafae94a3488.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 90 |
| [`0adfcd465e0a`](OG/S4567904eb8d6ecfb1eb486acbb0befdb.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 25 |
| [`12e336657af7`](OG/S2800e1e1db3660cb1063939b5b6cab1c.lean) | Refutation | Construct opposite three-state readers for layout 79 and triples with two surviving letters |
| [`127b561ffbc7`](OG/Se87437ffa0d163b847637e24b5780d54.lean) | Refutation | Construct opposite three-state readers for layout 91 and triples with two surviving letters |
| [`a96dc2519e79`](OG/S65d763884496fdefd27f45080a8b707d.lean) | Refutation | Construct an integer witness for reverse layout 94 on pairs and restricted triples |
| [`77a1444a6ecc`](OG/Sb87844828776b8884ba31e33a192802c.lean) | Refutation | Construct an integer witness for forward layout 146 through length two |
| [`42595d7f4fc7`](OG/S9d74f775aea6d79f4975e2d8172fa4aa.lean) | Refutation | Construct an integer witness for forward layout 7 through length two |
| [`7ef883a36613`](OG/S5ee20b0aaaa7e7fb1d0f2f66e42f7d65.lean) | Refutation | Construct an integer witness for forward layout 115 through length two |
| [`7ea58a381869`](OG/Sfd009c70b353f74eb3f6730fd2b1b032.lean) | Refutation | Construct an integer witness for forward layout 140 through length two |
| [`91fbdc80823c`](OG/S16213e7f4afaea99b101102369b05487.lean) | Refutation | Construct an integer witness for forward layout 90 through length two |
| [`4105d5e29dbf`](OG/S6a28946551d10f2c007f151c1b39e4b7.lean) | Refutation | Construct an integer witness for forward layout 198 through length two |
| [`a90246581539`](OG/Sc2c5ebd1c5b5ece88311b7cfb8aec4da.lean) | Refutation | Construct an integer witness for forward layout 3 through length two |
| [`227cc5d764f2`](OG/Sc84bf400778f28a9d38fa0a6f3ea727d.lean) | Refutation | Construct an integer witness for forward layout 102 through length two |
| [`b913a5c4f071`](OG/S77b20c96396dfcb6a320f48576c02c83.lean) | Refutation | Construct an integer witness for forward layout 120 through length two |
| [`24d45fb3c456`](OG/Sc6bfaed28eb586e0f55d3303f1b34aba.lean) | Refutation | Construct an integer witness for forward layout 31 through length two |
| [`1705c65c3651`](OG/Sef8146e8b7f30973a06b596863f52981.lean) | Refutation | Construct an integer witness for forward layout 25 through length two |
| [`5f0fb281713a`](OG/S0f11815fe79ac0b482989ceec0b7cc19.lean) | Refutation | Construct an integer witness for reverse layout 51 on pairs and restricted triples |
| [`63b6124ffef6`](OG/Seefe1d2678678674e74e7f30ac3c7932.lean) | Refutation | Construct an integer witness for reverse layout 6 on pairs and restricted triples |
| [`310e569ded9e`](OG/Sa4ec614957b088f425ef767183bef3c1.lean) | Proof | Derive the opposite-scan obstruction from the four short word tests |
| [`c2f3012f0323`](OG/S16c9fc8aea4e2e35030c44b86c37225c.lean) | Refutation | Construct an integer witness for reverse layout 5 on pairs and restricted triples |
| [`b6327bb6f361`](OG/S6d980803d63d5b859665ef09775f9357.lean) | Refutation | Construct opposite three-state readers for layout 29 and triples with two surviving letters |
| [`b45c12292db8`](OG/Sfb3062e2195808b2114bffaf07829de0.lean) | Refutation | Construct opposite three-state readers for layout 89 and triples with two surviving letters |
| [`5cf65276f6c3`](OG/S995f3f148f7c9f62ebb4398908ce946b.lean) | Refutation | Construct opposite three-state readers for layout 113 and triples with two surviving letters |
| [`44d26a01286d`](OG/Sc25738507267fb8b9a8c5a8a29dab18b.lean) | Refutation | Construct opposite three-state readers for layout 101 and triples with two surviving letters |
| [`20cee704eae2`](OG/S705f2463322eabe9c34abf9e298c8fbe.lean) | Refutation | Construct an integer witness for reverse layout 113 on pairs and restricted triples |
| [`a9a4cc175d45`](OG/Sfd8e711e404b2d120fbc57092050b71d.lean) | Proof | Exclude forward widths 2 and 4 in layout 36 via the three invariant colour lines |
| [`f1e9bacf33c5`](OG/S3f3c102346255f6df40263c4c0b5d71c.lean) | Refutation | Extend forward layout 6 to all kept-blank triples using a zero transition |
| [`06fb816e4ae4`](OG/S2c6f8d6acfa1c757d161233a0bf0781a.lean) | Refutation | Certify forward layout 161 for all pairs and triples with a deleted blank |
| [`68a3f345bed6`](OG/Sfa50cec6752f3e0d97604b72246ae0bf.lean) | Refutation | Construct opposite three-state readers for layout 103 and triples with two surviving letters |
| [`c2508166fc8d`](OG/S9f9ac541854f140786fc95a9aaf56a09.lean) | Proof | Rule out forward layout 11 at length three by forcing a common invariant line |
| [`05b931d57671`](OG/Se92095bdd134f4f93d0dda0c45d88ca9.lean) | Proof | Rule out a five-dimensional null space by constructing an integral observer |
| [`b1f2ba19f282`](OG/Sbe3df2f21292247b54b4444ddee685e2.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 140 |
| [`090d42371171`](OG/S2224d2a41117b89c6cca622bf75da990.lean) | Proof | Prove independence of the two red states in reverse layout 53 |
| [`34a42cb7813c`](OG/S6482cde103a327afbcb0f575e0e190d8.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 90 |
| [`bf17699c98bb`](OG/S8daf0b7e4cb6293c94d5beb4d3a4711b.lean) | Proof | Use the two low-rank colours to exclude opposite scans in layout 144 |
| [`f1ffabb37210`](OG/Sa9d5feb7b78bc317dbaa63c7f0c0f450.lean) | Proof | Exclude scores with a shared left factor in opposite layout 5 using pair tests |
| [`2d39f4e8469a`](OG/S2a1b688af095cce454b043a218ad8b43.lean) | Proof | Exclude scores with a shared right factor in opposite layout 5 |
| [`46813473be68`](OG/Sb9989bfb49d6d189e5471291e8f69b04.lean) | Refutation | Exhibit the left fit and disprove conditional exclusion in opposite layout 88 |
| [`331a61b74032`](OG/Se920a8c15e79fd2c19bb928103f2ff0a.lean) | Proof | Exclude a five-dimensional extension of the mixed-word kernel |
| [`65c65b06d0e7`](OG/S39889fa822ae989bc42be6a4ecaaff3f.lean) | Proof | Use the late common-triple obstruction for piece 3 of 4 of the layout 88 cut |
| [`89f2104334ae`](OG/Sfa4ddc8ca6a3a74ba8722df27a049acd.lean) | Proof | Rule out a rank-one left deletion by reducing to shared linear scores |
| [`a8dae4d72bec`](OG/S4fdbc7475b0d90d47e239875357e1985.lean) | Refutation | Construct opposite three-state readers for layout 113 and triples with at most one surviving letter |
| [`5e3a50fbe515`](OG/Sa0f8c5db5fd48da74dfff516bfcf164f.lean) | Refutation | Extend forward layout 5 to all kept-blank triples using a zero transition |
| [`a3a080329b5f`](OG/Sdeabea65c3f3b196a306a063756d9566.lean) | Proof | Use the late common-triple obstruction for piece 2 of 4 of the layout 88 cut |
| [`bd13cb8eb7b7`](OG/S95962ade33823532b8a210507e32152f.lean) | Proof | Use the late common-triple obstruction for piece 4 of 4 of the layout 88 cut |
| [`52f93172baf2`](OG/S451dfcc8b0f0815fd38a158942bd6f59.lean) | Refutation | Construct an integer witness for reverse layout 89 on pairs and mixed triples |
| [`d2c2db849217`](OG/S4f31d2080df18f9e321f3e5cd455af01.lean) | Proof | Use the late common-triple obstruction for piece 1 of 4 of the layout 88 cut |
| [`0ea2b77a297e`](OG/S30094fde441be8e3b3fd2fabe4c937eb.lean) | Proof | Exclude forward widths 2 and 4 in layout 65 via the three invariant colour lines |
| [`3a4de5687025`](OG/Sd1c5bb6e0bf3b2bed3fc015e7da6b35f.lean) | Proof | Exclude forward widths 2 and 4 in layout 83 via the three invariant colour lines |
| [`93a83481ef4f`](OG/Sc67d08ab47794b76c346ca17a918bd59.lean) | Proof | Exclude forward widths 2 and 4 in layout 130 via the three invariant colour lines |
| [`81640694bde2`](OG/S2879618b5aac729aa69786eb724ad42a.lean) | Proof | Exclude forward widths 2 and 4 in layout 143 via the three invariant colour lines |
| [`563e41d7102c`](OG/Sb56f4911cc6466e10d4a5f7330b46ae7.lean) | Proof | Exclude forward widths 2 and 4 in layout 149 via the three invariant colour lines |
| [`0e3ab2a1c3f4`](OG/S44e77235593031a01ec49fa31d817b98.lean) | Proof | Exclude forward widths 2 and 4 in layout 115 with the two surviving colour directions |
| [`8650e2db1365`](OG/Sff267a2d4042eaf578bee831a9e4c453.lean) | Proof | Exclude forward widths 2 and 4 in layout 133 with the two surviving colour directions |
| [`6c12ab047452`](OG/Se9dfee8f0d5b7ae3f326148dd5f9bc20.lean) | Refutation | Construct opposite three-state readers for layout 84 and triples with two surviving letters |
| [`a4bab96233d2`](OG/S0bda5244292784ea31f587028b360999.lean) | Refutation | Construct opposite three-state readers for layout 94 and triples with two surviving letters |
| [`f98404fa549e`](OG/Scb1d66d5e019951ed6d4f3aeb3841cad.lean) | Refutation | Construct opposite three-state readers for layout 96 and triples with two surviving letters |
| [`06140af5cdc3`](OG/S10de157ca4a1979cfd57cfee7b7b64f7.lean) | Proof | Exclude reverse layout 36 with an invertible blank action by plane propagation |
| [`0e1a54632f6d`](OG/Sc81f09e4f3e365496ffde19f124dbf41.lean) | Proof | Bound parallel cover area and force a six-row nine-column rectangle |
| [`dafa555ded23`](OG/S4f86b455f07267e795d3f83453619f22.lean) | Refutation | Construct opposite three-state readers for layout 108 and triples with two surviving letters |
| [`48c6a082e893`](OG/Sdd8d90b7ba986fe48ff2b9022d1e10d7.lean) | Refutation | Construct opposite three-state readers for layout 88 and triples with two surviving letters |
| [`941c4a14dce3`](OG/S6cd6420fc9e164039ba46cf526760846.lean) | Proof | Project a putative blank-end solution onto its required left transition family |
| [`ce5793667746`](OG/S152cc80c9b0ffd11c95329fb0bd2c7d0.lean) | Proof | Exclude reverse layout 53 using a common late column for all three colours |
| [`4e3769f24408`](OG/S72fd7b0e24b93bad19b9866c5d40c1c4.lean) | Proof | Exclude forward widths 2 and 4 in layout 158 with the two surviving colour directions |
| [`12697a8eef61`](OG/Sac51c5d94cabd24e13faa3605497b8d3.lean) | Proof | Exclude forward widths 2 and 4 in layout 164 with the two surviving colour directions |
| [`df579898a883`](OG/S9e66e95a53a4f236e5a758011e9cef9c.lean) | Proof | Exclude forward widths 2 and 4 in layout 161 via the three invariant colour lines |
| [`c79d9deb18fc`](OG/Sbe427cf641893f23608c01a38bb2ffd1.lean) | Proof | Exclude forward widths 2 and 4 in layout 178 via the three invariant colour lines |
| [`8492851047bc`](OG/Sa90a72cc4bc857b7cd423e3b5d651f71.lean) | Proof | Exclude forward widths 2 and 4 in layout 190 via the three invariant colour lines |
| [`7689a0cd71c9`](OG/Sfb33348226494d3ca975592837e6ded3.lean) | Proof | Discharge the no-fit branch in layout 112 by extracting its left transitions |
| [`bf853a8e60a2`](OG/Sbc6db70dbccafc5209f5c9e2e6733988.lean) | Proof | Discharge the no-fit branch in layout 9 by extracting its left transitions |
| [`fd6159cdb4a7`](OG/S862528e39c794ed9127059122a4dd0cf.lean) | Proof | Discharge the no-fit branch in layout 45 by extracting its left transitions |
| [`607d29b678c0`](OG/S5669cd6dbaae16fe808a3bcec5b0f53d.lean) | Refutation | Refute the full layout 89 mixed-triple exclusion with the nonzero-start witness |
| [`3f53c085f44b`](OG/Sef0825fd3795f14ee5b5165ae496bdd4.lean) | Proof | Exclude a twelve-rectangle cover after granting a whole column by the 667 area and incidence bounds |
| [`a5ab53ac883c`](OG/Sffa8fb02a658db3fe13a82fa18f1c781.lean) | Proof | Exclude opposite mixed triples in layout 37 by the shared right update |
| [`5df784608b1a`](OG/S96b8718b9beca3d7c154d4af7a783423.lean) | Proof | Exclude opposite mixed triples in layout 32 by the shared right update |
| [`47e5ac6c7bc5`](OG/S72cf74c965e510a698c48782a102f6dc.lean) | Proof | Exclude forward widths 2 and 4 in layout 138 with the two surviving colour directions |
| [`6501e764e5ef`](OG/Sb5680e581135fa9c3c47b63787918bb8.lean) | Proof | Exclude two intersecting parallel pairs by dual trace estimates and integer tile prices |
| [`e790bffa694e`](OG/S1f715dafa0ad8a36767173647b32e898.lean) | Proof | Rule out mixed triples in layout 83 by the common output line and row alignment |
| [`ae6f5d4a6254`](OG/S33e0715466faa8da939bee15ba505ef4.lean) | Proof | Exclude a forward blank-middle layout using the two shared colour updates |
| [`d1c12457a290`](OG/Sd5ffb1e3edb50fdbd440a20c00217872.lean) | Proof | Exclude the equal blank-start case of reverse layout 37 from six pair tests |
| [`0640f3d6ea45`](OG/Seb5d7b62166925ae0a6137503c33297c.lean) | Proof | Rule out the reverse layout 37 case where the right green start equals the blank start |
| [`d4fa28a0fc26`](OG/Sea3f0c987c233a342ed4003aa90d9a50.lean) | Proof | Apply the full layout 161 obstruction to the independent red-start branch |
| [`7807350b9123`](OG/Seb72bdb1b63064305504892301edbcf2.lean) | Proof | Settle the independent red-start case by allowing arbitrary non-red cuts on the left |
| [`47355cd926d8`](OG/Sb0cd580a622300742093082eb205f5a4.lean) | Proof | Exclude both moving blanks via a common two-by-four opposite-scan obstruction |
| [`a541f988748f`](OG/S829ea56a3b690bcb4f58b75901ef1292.lean) | Proof | Exclude openings of two and four parallel columns by the weighted trace obstruction |
| [`b7f6d419d6f0`](OG/Sffad7fc3bc2f09fe04c20475e224a75a.lean) | Proof | Enlarge the singleton to the missing parallel pair and invoke the two-by-four bound |
| [`001370cdfef0`](OG/Sc79807d3cbd8b35072ab8cee8222b2e8.lean) | Proof | Exclude the crossed cut layout with independent blank starts in the two-dimensional reader |
| [`147c8a181c9c`](OG/S34bad748cdfebc4e7e1c5087c517a2aa.lean) | Proof | Exclude two plus three parallel lines by projecting the missing column and bounding tile prices |
| [`a5838fcb04b3`](OG/S4f98dbd6566a843e1ce6baf3085368a3.lean) | Proof | Exclude all singleton openings by one common price estimate for parallel lines |
| [`3b76a6add3e9`](OG/Sa1757e164c15b5ec5b704141b1cc603e.lean) | Proof | Deduce the two-line and singleton case from the unrestricted parallel class bound |
| [`f8821759296e`](OG/Se28091130f66a85826bf194afcd3a5dd.lean) | Proof | Rule out opposite width-three scans by resolving ten branches for a middle blank |
| [`a9daee469149`](OG/Se5333d1fc6e4bd96f9bb8798073db499.lean) | Proof | Resolve the opposite three-dimensional reader obstruction in seventeen middle-blank branches |
