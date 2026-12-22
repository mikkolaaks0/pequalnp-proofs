# Tests for fourteen-rectangle covers of the affine plane of order five

Partial results for OpenGoat 8f89a4d11e17. These tests are necessary conditions. The existence of a full cover satisfying the task remains undecided by this note.

Let $B$ be the 25 by 30 point-line incidence matrix, with one on incidences. Let $M$ be the matrix of covering multiplicities of fourteen rectangles of nonincidences. Write $a$ for the sum of all entries of $M$, $s_j$ for column sums and $r_p$ for row sums. Define
$$E=\sum_{p,j}(M_{pj}-1)_+(M_{pj}-2)_+.$$
There are 600 covered cells, so $\|M\|_F^2=3a-1200+E$. Each summand defining $E$ is even.

## A check in Lean

[CoverScore.lean](CoverScore.lean) treats the rational quadratic score directly, with no division by a quantity of unknown sign. For each probe $t$, let $m$ be its cell loads, $S_j=\sum_p m_{jp}$ and $D_j=600\sum_p m_{jp}^2-23S_j^2$. The universal score cap of 105 is equivalent to
$$169(\sum_j S_j)^2 \le 420\sum_j D_j \quad\text{for every probe}.$$
There is also a columnwise formulation with the singular case accounted for. Substituting all ones, the resulting bound is
$$491a^2\le252000(3a-1200+E).$$
In particular $E\ge68$ at $a=664$, and $E\ge52$ for any $a\le720$.

## A sharper two-sided inequality

The following argument is independent of the score hypothesis. Set
$$A=\sum_j(s_j-a/30)^2/25,\qquad C=\sum_p(r_p-a/25)^2/30.$$
For any $\delta,\eta>0$ with $\delta\eta=6/169$,
$$E\ge19a^2/9750-3a+1200+(1-\delta)A+(1-\eta)C+T.$$
Here $T$ is a nonnegative parallel-class correction. For each of the six parallel classes $c$ put $d_{pc}=\sum_{j\in c}M_{pj}-r_p/6$. Then
$$T=\frac15\left(\sum_{p,c}d_{pc}^2-\frac{1-\delta}{25}\sum_c(\sum_p d_{pc})^2\right).$$
Taking $\delta=2/13,\eta=3/13$ gives an entirely rational test. With $T$ omitted, optimizing the two variance coefficients gives $A+C-2\sqrt{6AC}/13$, by a limit if either variance is zero.

### Proof

Let $J$ denote an all-ones matrix of the indicated size. Write $H=I-(1-\delta)J/25$, $K=I-(1-\eta)J/30$, and $Y=J-65B/14$. Then $\langle Y,M\rangle=a$, because $M$ vanishes on incidences. The identities $BB^t=5I+J$, $B\mathbf1=6\mathbf1$ and $B^t\mathbf1=5\mathbf1$ give
$$YY^t=(21125I-815J)/196.$$
Thus $W=H^{-1/2}YK^{-1/2}$ satisfies $WW^t=\lambda I$ with $\lambda=21125/196$. Indeed the squared constant-direction singular value is $750/(196\delta\eta)$ and the other 24 are $\lambda$.

Let $Q$ be the orthogonal projection onto vectors constant on each of the six parallel classes with total sum zero. As every point belongs to one line in each class, $WQ=0$. Since this space has dimension five, it is the entire kernel. Hence $W^tW=\lambda(I-Q)$.

For $D=H^{1/2}MK^{1/2}$ put $L=DW^t$. It has trace $a$, rank at most fourteen by the rectangle decomposition, and squared norm $\lambda(\|D\|_F^2-\|DQ\|_F^2)$. Orthogonally projecting onto its image and using Cauchy-Schwarz for the trace gives $a^2\le14\|L\|_F^2$. The projection onto the parallel-class contrasts gives $\|DQ\|_F^2=T$ since $KQ=Q$. Splitting along the constant and orthogonal directions on both sides gives
$$\|D\|_F^2=\|M\|_F^2-(1-\delta\eta)a^2/750-(1-\delta)A-(1-\eta)C.$$
The claimed coefficient follows from $1/(14\lambda)+(1-6/169)/750=19/9750$.

## A sharp local bound for a point in four large rectangles

Suppose a point $p$ occurs in exactly four rectangles and each has at least five rows. Assume the separation condition from the task. Thus every other point belongs to at most two of these four row sets. Then at most four columns at $p$ have multiplicity four.

If five lines were missed by all four row sets, their complement $U$ would have at least nine points by the 16 other row occurrences. The five lines cover at least $25-\binom52=15$ points, so $|U|\le10$. No line through $p$ can contain four points of $U$. Otherwise each of the five missed lines is parallel to it or passes through the one remaining point. With $b$ parallel and $5-b$ concurrent, their union has size $5b+4(5-b)+1-b(5-b)=17+(b-2)^2$, which leaves at most eight points.

At least seven points besides $p$ occur twice, since there are at most nine other points and at least 16 occurrences. Two such points $q,r$ share the same pair of rectangles. The complementary pair cannot share any $s\ne p$. Both $qs$ and $rs$ would meet all four row sets and would therefore have to pass through $p$ to allow coverage there. This would give four points of $U$ on one line. The complementary pair now requires eight distinct points besides $p,q,r$, impossible.

For sharpness of the local statement take $p=0$ in the task numbering and the four row sets
$$\{0,2,11,15,16\},\quad\{0,4,7,8,15\},\quad\{0,8,9,10,16\},\quad\{0,7,10,11,13\}.$$
Each takes all common clear columns. The union covers all 24 clear columns at zero and the intersection consists of columns $13,18,21,29$. Every other point occurs at most twice. This is a local example only.
