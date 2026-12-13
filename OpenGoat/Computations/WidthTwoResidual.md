# Two forward readers of width two and the thirteen remaining layouts

**Status.** This is a separate mathematical argument for human review. It has not been checked in Lean.

The following proof treats the thirteen codes in `OneBlank.remaining` in `WidthTwo103.lean` in a single argument.

| Zero-based index | 14 | 15 | 22 | 30 | 39 | 52 | 67 | 76 | 84 | 99 | 101 | 108 | 109 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Layout | 333 | 644 | 543 | 664 | 444 | 643 | 663 | 443 | 633 | 654 | 544 | 433 | 666 |

Every digit in these codes is one of $3,4,5,6$. For each of these digits, both readers have exactly one outer product in the formula for the change from the kept blank to the kept colour. The change from the kept blank to the deleted blank is also an outer product on each reader. These are all the restrictions on the transitions that we will need. In particular, a change is allowed to be zero.

## Theorem

Let $X$ and $Y$ be two-dimensional vector spaces over $\mathbb Q$. Start two readers at $x\in X$ and $y\in Y$. Both process the word from left to right, multiplying their current column vectors by the indicated linear maps.

| Letter | Meaning | Left map | Right map |
| --- | --- | --- | --- |
| $i\in\{0,1,2\}$ | kept colour | $A_i$ | $B_i$ |
| $\square$ | kept blank | $D$ | $E$ |
| $\star$ | deleted blank | $U$ | $V$ |

Suppose that each of the following maps has rank at most one, for every colour $i$.

$$
A_i-D,\qquad B_i-E,\qquad U-D,\qquad V-E.
$$

There are no such data and three bilinear forms $C_0,C_1,C_2$ on $X\times Y$ for which the score at colour $c$ is nonzero exactly when every kept letter is $c$, even on just the following words.

| Words tested | Colours with nonzero score |
| --- | --- |
| Empty word $\varepsilon$ | All three |
| $i$, $ii$, $i\star$ | Only $i$ |
| $ij$ with $i\ne j$ | None |
| $\square$, $\square i$, $i\square$, $ii\square$ | None |

All these words have length at most three and contain at most one blank. The integer problem is a special case, by viewing integer matrices and scores over $\mathbb Q$. Any additional transitions for deleted colours can be arbitrary, since these words do not use them.

## The score map and its kernel

Suppose the tests hold. Write $t_w\in X\otimes Y$ for the tensor of the two states after $w$. Thus $t_\varepsilon=x\otimes y$, and with $a_i=A_i x$ and $b_i=B_i y$ we have $t_i=a_i\otimes b_i$. The forms define a linear map

$$
C:X\otimes Y\longrightarrow\mathbb Q^3,\qquad
C(p\otimes q)=(C_0(p,q),C_1(p,q),C_2(p,q)).
$$

The single-colour tests give three nonzero multiples of distinct coordinate vectors. Hence $t_0,t_1,t_2$ are independent and $K=\ker C$ is a line. Each tensor with only score $i$ nonzero lies in $\operatorname{span}(t_i,K)$ and has nonzero coefficient at $t_i$ there. The tensor $t_\varepsilon$ is outside the span of $K$ and any two of $t_0,t_1,t_2$, since the remaining score would vanish.

The three tensors $t_{i\star}$ are also independent. They lie in $\operatorname{im}U\otimes\operatorname{im}V$, so both $U$ and $V$ are invertible. The bounds on $U-D$ and $V-E$ then imply $D\ne0$ and $E\ne0$.

We record two consequences for use below.

* At most one $a_i$ can be proportional to $x$. Otherwise two independent $t_i$ would span the plane $x\otimes Y$, which contains $t_\varepsilon$. Likewise at most one $b_i$ is proportional to $y$.
* Suppose $K$ is spanned by a nonzero $d\otimes e$. Write $p\parallel q$ for proportional nonzero vectors. There can be at most one colour with $a_i\parallel d$, since two such $t_i$ together with $d\otimes e$ would be three independent vectors in $d\otimes Y$. Similarly there is at most one colour with $b_i\parallel e$. The two conditions cannot hold for the same colour, since then $t_i\in K$. Write $L$ for the first colour if it exists, $R$ for the second if it exists, and $G$ for the set of colours satisfying neither condition. There is at least one colour in $G$.

For $i\in G$, the only nonzero simple tensors in $\operatorname{span}(t_i,K)$ are multiples of $t_i$ or of $d\otimes e$. Indeed, in the bases $(d,a_i)$ and $(e,b_i)$ this plane consists of diagonal coefficient matrices, and a nonzero simple tensor has matrix rank one. Applying this to $t_{ii}$ and using its nonzero score gives

$$
A_i a_i=\alpha_i a_i,\qquad B_i b_i=\beta_i b_i,\qquad
\alpha_i\beta_i\ne0. \tag{1}
$$

## Case 1. A kept blank kills one starting vector

By symmetry assume $Dx=0$. Now $D$ has rank one and kernel $\mathbb Qx$. Fix a nonzero vector $d$ spanning its image. For every $i$, the image of $A_i-D$ is exactly $\mathbb Q a_i$, since it has rank at most one and sends $x$ to $a_i\ne0$. In particular,

$$
A_i a_i\in\mathbb Q a_i\quad\Longrightarrow\quad D a_i\in\mathbb Q a_i. \tag{2}
$$

First suppose at least one of $t_{i\square},t_{ii\square}$ is nonzero for some $i$. It belongs to $K$ and its left factor is in $\mathbb Qd$. Thus $K=\mathbb Q(d\otimes e)$ for some $e\ne0$. For every $j\in G$, (1) and (2) give $D a_j=0$, since $a_j$ is outside $\mathbb Qd$. Thus $a_j\parallel x$. There is at most one such colour, so $G=\{g\}$ and both $L$ and $R$ exist.

Now $K$ and $t_R$ span $X\otimes e$. In particular their span contains $x\otimes e$. Together with $t_g$, proportional to $x\otimes b_g$ with $b_g$ independent of $e$, they span a space containing $x\otimes y$. This contradicts the nonzero score at $L$ on the empty word.

It remains to consider the situation in which all six tensors $t_{i\square},t_{ii\square}$ vanish. The kernel of $D\otimes E$ has dimension at most three because both maps are nonzero. It contains $t_0,t_1,t_2$, so these form a basis of that kernel. It also contains each $t_{ii}$. Comparing the three scores in this basis shows that $t_{ii}$ is a nonzero multiple of $t_i$. Hence $A_i a_i\parallel a_i$ for all $i$ and (2) applies.

At most one $a_i$ belongs to $\ker D=\mathbb Qx$. For each of the other at least two colours we have $D a_i\ne0$, so $a_i\parallel d$ and $E b_i=0$ by $t_{i\square}=0$. Since $\ker E$ has dimension at most one, those two $t_i$ are proportional. This contradicts their independence.

## Case 2. Neither starting vector is killed

Put $d=Dx\ne0$ and $e=Ey\ne0$. Now $t_\square=d\otimes e$ spans $K$. Use $L,R,G$ as above.

For $i\in G$ the image of $A_i-D$ is $\mathbb Q(a_i-d)$, since $x$ maps to $a_i-d\ne0$. By (1), $D a_i$ differs from $\alpha_i a_i$ by a multiple of $a_i-d$. It is nonzero, since $a_i$ and $d$ are independent. Similarly $E b_i\ne0$. Their tensor $t_{i\square}$ belongs to $K$, so $D a_i$ is proportional to $d$ and $E b_i$ to $e$. Comparing coefficients in the two bases yields

$$
D a_i=\alpha_i d,\qquad E b_i=\beta_i e. \tag{3}
$$

If $i\in G$ and $x$ is independent of $a_i$, there is a linear form $f_i$ on $X$ with

$$
D z=f_i(z)d,\qquad A_i z=f_i(z)a_i\quad\text{for all }z\in X. \tag{4}
$$

Indeed, set $f_i(x)=1$ and $f_i(a_i)=\alpha_i$ and use (1) and (3) on this basis. In particular $A_i a_j=\alpha_j a_i$ for every $j\in G$, since (3) gives $f_i(a_j)=\alpha_j$. Likewise, if $y$ is independent of $b_i$, there is a form $g_i$ with $E z=g_i(z)e$ and $B_i z=g_i(z)b_i$ on $Y$, and $B_i b_j=\beta_j b_i$ for every $j\in G$.

### At least two colours in $G$

For distinct $i,j\in G$, if both independence conditions for (4) and its right-hand counterpart hold at $i$, the word $ji$ gives $t_{ji}=\alpha_j\beta_j t_i$. Its score at $i$ is nonzero, which is forbidden. Thus every $i\in G$ has $a_i\parallel x$ or $b_i\parallel y$. Both cannot hold at once, since $t_\varepsilon$ has three nonzero scores. Each condition can hold for at most one colour.

Consequently $G$ has exactly two colours, say $i,j$ with $a_i\parallel x$ and $b_j\parallel y$. The last colour is $L$ or $R$. In the first case $K$ and $t_L$ span $d\otimes Y$. Adding $t_j$ gives a space containing $X\otimes y$, since $a_j$ is independent of $d$. This would make the empty word's score at $i$ zero. In the second case $K$ and $t_R$ span $X\otimes e$. Adding $t_i$ gives a space containing $x\otimes Y$, making the score at $j$ zero. Both cases are impossible.

### Exactly one colour in $G$

Write $G=\{g\}$. Both $L$ and $R$ exist. If $a_g\parallel x$, then $K,t_R,t_g$ span a space containing $x\otimes Y$, contradicting the empty word's score at $L$. Likewise $b_g\parallel y$ would contradict the score at $R$. Thus (4) and its right-hand counterpart hold at $g$.

The deleted blank after $L$ gives a nonzero tensor in $\operatorname{span}(K,t_L)=d\otimes Y$, so $Ud\parallel d$. Similarly the word $R\star$ gives $Ve\parallel e$. If $f_g(d)=0$, then $(U-D)d=Ud$ is a nonzero multiple of $d$. The rank bound would force the image of $U-D$ to be contained in $\mathbb Qd$. By (4) the image of $D$ is already in this line, so $U$ would be singular. Hence $f_g(d)\ne0$, and symmetrically $g_g(e)\ne0$.

But the word $\square g$ now gives

$$
t_{\square g}=A_g d\otimes B_g e
             = f_g(d)g_g(e)\,t_g,
$$

with nonzero score at $g$. This contradicts the required rejection of a kept blank and completes the proof.
