# The minimum loss for eight rectangles is 19

This extends the seven-rectangle question [83142a310656](SevenOvals.py) in the order-five affine plane. The classification and bounds below are computational proofs using finite enumeration and integer arithmetic.

| Number of labelled rectangles | Bound on the loss | Status |
| ---: | ---: | --- |
| 7 | 11 | Exact, see [SevenOvals.py](SevenOvals.py) |
| 8 | 19 | Exact, with all minimizers classified below |
| 9 | 28 to 32 | Lower bound and a construction |
| 10 | 34 | Lower bound |
| 11 | 40 | Lower bound |
| 12 | 46 | Lower bound |
| $n \ge 13$ | $48n-575$ | Lower bound |

Run `python -I -B ManyOvals.py` in this directory with [ManyOvals.py](ManyOvals.py) and [SevenOvals.py](SevenOvals.py) together. Both use only the standard library. The program recreates the list of rectangles, verifies the symmetries and checks all finite searches below. It prints an explicit minimizer as eight pairs of integer masks.

## Geometry and loss

Rows represent 25 points and columns represent 30 lines. In the list `M` in SevenOvals.py, bit $j$ of row $i$ records incidence. Each rectangle consists of six points and nine lines, with no chosen point incident to a chosen line. Rectangles can repeat. The catalogue checks all six-point sets. Exactly 1,000 have at least nine available lines, and every such set has exactly nine. We can therefore specify a rectangle by its point mask alone.

For a family of $n$ labelled rectangles, let $m_{pj}$ count how many of them contain cell $(p,j)$. Put $e_{pj}=\max(0,m_{pj}-1)$. The loss is

$$
L=\sum_p \left(\sum_j e_{pj}-\max_j e_{pj}\right).
$$

At a point belonging to $d$ rectangles at most 24 columns are available. There are $9d$ visits and the largest waived excess is at most $d-1$ for $d>0$. The point therefore contributes at least $8d-23$, also valid for $d=0$. Summing gives $L\ge 48n-575$. This proves the last row of the table. If $n\le 12$ and any point has $d=12$, its contribution alone is at least 73.

## Pair weights

For a pair of labelled rectangles let $r$ be the number of common points and $c$ the number of common lines. Its weight is $r\,\operatorname{sgn}(c-2)$. Let $W$ be the sum over unordered pairs of distinct labels. Identical rectangles with different labels are allowed.

For $d\le11$ the point loss is at least $d-1$ plus the sum of $\operatorname{sgn}(c-2)$ over pairs through the point. For $d=0,1$ this follows directly. For $d=2,3$ the script verifies the inequality on pointed rectangles. It checks that the invertible affine maps preserve the line system and are transitive on all 6,000 pairs of a rectangle and a chosen point on it. We may fix that first pair and try every multiset of the remaining one or two rectangles through the point. For $4\le d\le 11$, the bound $8d-23\ge d-1+\binom d2$ suffices.

Each pair contributes once at each common point. Thus, unless the large-degree case has already settled the bound,

$$
L\ge 6n-25+W.
$$

## Exhaustive search

For a family of $k$ rectangles, remove a label of maximum weighted degree. The removed degree is at least $2W/k$, since the degrees sum to $2W$. Hence if the original weight is at most $t$, the remaining weight is at most $\lfloor t(k-2)/k\rfloor$. This holds also for negative weights.

At each size from 8 through 12 we only need the cases with $W\le-2$. Starting with that threshold at 12 and recursing gives the same threshold at every size down to 4. The complete prefix bounds for sizes 2 through 12 are

```text
-1  -1  -2  -2  -2  -2  -2  -2  -2  -2  -2
```

Reverse the deletion order. The first rectangle may be fixed by transitivity. For the second we take one representative under the 12 affine maps fixing the first rectangle. For the third we use one representative under the subgroup fixing the first two rectangles individually. Every subsequent extension is retained if its total weight meets the bound and the newly added label has maximum degree, with ties allowed. Sorting and deduplicating multisets is valid because the next tests depend only on the current multiset. The search therefore includes an affine image of every possible low-weight family, even with repeated rectangles.

To limit memory, the search divides the 309,195 surviving size-five multisets into batches of at most 25,000. Rediscovering the same larger multiset in two batches cannot change a minimum or the orbit membership test.

The program stores each possible extension in a separate eight-bit digit. A weight lies between $-2$ and $6$, so after adding two each entry is between 0 and 8. At most eleven entries are summed. Adding a threshold adjustment of at most 128 cannot carry out of a byte. When subtracting one summand there is no borrow. The high bit of each adjusted digit tests its threshold exactly.

## What survives

* At size eight, a loss of at most 19 requires $W\le -4$. The script evaluates the exact cell loss on every retained multiset with that weight bound. The minimum is 19.
* Among the retained low-weight families, the smallest losses at sizes nine, ten and eleven are 33, 53 and 111 respectively. At size twelve no low-weight family survives. In all other cases $W\ge -1$, so $L\ge 6n-26$ for sizes nine through twelve.
* The eight point masks below give a witness of loss 19. Bit zero denotes point zero.

```text
3238  21257  788568  1188884  6393857  11076352  18219168  25190466
```

All surviving minimizers belong to the orbit of this witness under the affine group, as checked by exact set membership. Conversely, these maps preserve the loss. The orbit has 6,000 unordered families, each with eight distinct rectangles. There are exactly $6000\cdot8!=241{,}920{,}000$ labelled minimizers.

## Optimal families do not extend to one another

The seven-rectangle minimizers and the eight-rectangle minimizers each form a single orbit. For each size, fix one minimizer and append each of the 1,000 possible rectangles in turn, including previously chosen rectangles. Affine maps preserve loss and permute the choices, so this also tests extensions of every minimizer.

* From seven to eight, the best extension has loss **25**. Six choices attain it. Reaching the true minimum **19** requires changing at least one of the first seven rectangles.
* From eight to nine, the best extension has loss **39**. A single choice attains it. The nine masks below have loss **32**, so no nine-rectangle minimizer contains an optimal eight-rectangle subfamily.

```text
3238 6744 24899 1188884 3473417 11076352 13156360 16961568 21242496
```

These bounds leave the exact nine-rectangle minimum open between 28 and 32 inclusive.
