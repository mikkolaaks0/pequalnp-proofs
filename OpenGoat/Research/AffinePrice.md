# An integer witness test for the six-rectangle price bound

For OpenGoat a3e9959eb240. [Lean reduction](../OG/Split/S1d68c5e988b565675dcb40e372d77ba4.lean) · [Exact check in Python](../Computations/AffinePrice.py)

The Lean file proves the implication from three smaller statements to the target. Below are independent arguments for the first two, a witness procedure for the third, and an example showing that dropping global coverage from the third is unsound. A proof for all full covers in the third case is still needed.

## Large total width

Let the six rectangles on row $i$ have widths $c_k$ and heights $x_k$. Write $S=\sum c_k$, $b=\sum 2250/x_k$, and $Q=\sum q_k$ for these six rectangles. Each $q_k$ is the sum of the columns of the matrix $Y$ with entries $14$ on clear cells and $-51$ on incidences. Thus $Q_i=14S$.

1. The script starts with the full set of columns. For every successive point it preserves the current family and also includes the intersection of each member with that point's clear cells. By induction the result contains exactly the clear column sets of all point subsets. Every closed rectangle is recovered by taking all the points clear on such a set. There are 360905 nonempty rectangles in 33 shapes, and $x(c+1)\le60$, with equality only at $(6,9)$ and $(10,5)$. Hence $2b\ge75(S+6)$.
2. Write $n_j$ for the number of these rectangles containing column $j$, and $u_d$ for the total of $n_j$ within parallel class $d$. Two lines of the same direction are disjoint unless identical. Lines from distinct directions meet once. The column inner products of $Y$ are respectively $16925$ on the diagonal, $-4200$ for distinct parallel lines and $25$ otherwise. This gives
$$\|Q\|^2=21125\sum n_j^2-4225\sum u_d^2+25S^2.$$
The 24 clear columns have $1\le n_j\le6$, hence $n_j^2\le7n_j-6$. The six remaining multiplicities vanish. Using $6\sum u_d^2\ge S^2$ yields
$$6\|Q\|^2+4075S^2\le126750(7S-144).$$

For any admissible row $p_i$, the reproduction constraint gives $Q\cdot p_i=Q_i$. Expand $\|3600p_i-Q\|^2\ge0$. The preceding inequalities and $(S-38)^2\ge0$ imply $b+1000\|p_i\|^2\ge1820$ for $S\ge38$. This last implication is checked in Lean.

## Smaller total width

For a fixed arrangement with $S<38$, project the coordinate vector $e_i$ onto the span of **all fourteen** vectors $q_k$. This projection $v/d$ is rational since the vectors are integral. The script obtains it by rational Gram–Schmidt with zero vectors skipped, tracking all coefficients in the original basis. Clearing denominators gives $v=\sum t_k q_k$, integers $t_k$ and $d>0$.

For any admissible $p_i$ the difference $p_i-v/d$ is orthogonal to the span. Thus this projection minimizes the squared norm and equality is attained. The witness condition is exactly
$$1820d^2\le b d^2+1000(2dv_i-\|v\|^2).$$
For an arbitrary integer witness, sufficiency follows just by expanding $\|dp_i-v\|^2\ge0$. No rank or nonsingularity assumption is necessary. A verifier only needs the integers and the cell sets.

## Why the global cover matters

The script checks a family of fourteen closed rectangles of total area 670 satisfying the anchor, marker and degree conditions. Row 3 and column 0 are both fully covered. Six rectangles meet at their intersection. The base charge on that row is 1400 and the projection has squared norm $2670828455648827/7600417164451225$. The resulting price is approximately 1751.406, below 1820. All rows other than row 3 can use their coordinate vectors to satisfy the reproduction equations.

The family leaves 149 other cells uncovered, including $(0,17)$. It is a counterexample to the **local relaxation only**. Run the Python file with assertions enabled to reproduce the masks, projection test and counts.
