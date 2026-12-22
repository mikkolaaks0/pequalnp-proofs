# Why $x(c+1)\le60$ in the affine plane of order five

A counting proof of the first estimate in [the six-rectangle price reduction](AffinePrice.md). It works for every nonempty rectangle of nonincidences, even one that has not been closed. No enumeration of subsets is needed.

Complete the affine plane to the projective plane by adjoining the six points at infinity and their line. If $x$ affine points avoid $c$ given affine lines, they also avoid the line at infinity. We therefore have two sets of sizes $x$ and $y=c+1$ without incidences. In the projective plane there are 31 points, 31 lines, six lines through each point and six points on each line. Two distinct points determine a unique line, and dually. We may interchange points and lines, so write $k=\min(x,y)$ for the size of the smaller set, regarded as points.

For $k$ points write $r_L$ for the number on line $L$ and $a_k$ for the number of lines avoiding all of them. Counting incidences and pairs gives
$$a_k=31-6k+\binom{k}{2}-T,\qquad
T=\sum_{L:r_L\ge3}\binom{r_L-1}{2}.$$
Indeed a line with $r_L\ge1$ contributes $r_L-\binom{r_L}{2}+\binom{r_L-1}{2}=1$ to the number of lines hit.

**Seven points.** If $a_7\ge9$ then $T\le1$. There is at most one line containing three selected points and none containing more. Through a selected point off such a triple, the six lines all contain one other selected point. At each point of a triple, exactly one line contains no other selected point. Thus there are at most three tangents and at most one trisecant. All lines with an odd number of selected points together meet at most $3\cdot5+3=18$ unselected points. Yet at every one of the 24 unselected points the six lines through it partition the seven selected points. Some part has odd size. This contradiction proves $a_7\le8$.

**Eight points.** If $a_8\ge8$, no line meets the set just once. Removing that one point would give seven points avoiding at least nine lines. So through each selected point the six lines partition the other seven selected points into six nonempty parts. The sizes must be $2,1,1,1,1,1$. Each selected point is on exactly one trisecant. The selected triples on these lines partition eight points, impossible.

For $k\ge8$ an eight-point subset would have to avoid at least eight lines. For the other cases the bounds are as follows.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Upper bound on $a_k$ | 25 | 20 | 16 | 13 | 11 | 10 | 8 |
| Upper bound on $xy$ | 25 | 40 | 48 | 52 | 55 | 60 | 56 |

Consequently $x(c+1)\le60$. Equality requires the smaller set to be a six-arc (no three collinear in the appropriate plane) and the larger set to consist of all ten avoiding lines. In affine notation the possible sizes are $(x,c)=(6,9)$ or $(10,5)$. Otherwise the product is at most 56.

For six rectangles on the chosen row each price $2250/x$ is at least $75(c+1)/2$. Summing gives $2b\ge75(S+6)$ since the score of the row in each such rectangle is exactly $14c$. A rectangle with $x(c+1)<60$ contributes a further surplus of at least $75(c+1)/28$ above its individual price bound.
