# Twelve tests for two readers running in opposite directions

[Lean proof](TwelveTests.lean) · `TwelveTests.obstruction`

One integer matrix reader runs forward and one runs backward. The state spaces may have different finite dimensions. Each of three target colours has a bilinear score on the final states. The score for colour $c$ should be nonzero exactly when every kept letter has colour $c$. A kept blank therefore kills every score.

## The test set

Write $F_i$ for a kept colour and $G_i$ for a deleted colour. Prepend either a kept blank or a deleted blank to each row below. This gives twelve words. With a kept blank the required set of nonzero scores is empty in every row.

| Suffix | Nonzero scores with a deleted blank |
| --- | --- |
| $F_0$ | 0 |
| $G_0$ | 0, 1, 2 |
| $F_0 F_0$ | 0 |
| $G_0 F_0$ | 0 |
| $G_1 F_0$ | 0 |
| $F_1 G_0$ | 1 |

The forward blank transition is the same in both modes. The reverse blank transitions differ by an outer product $uv^T$. For the forward reader the differences $G_i-F_i$ have the form $p r_i^T$ for $i=0,1$. There is no assumption on transitions for colour 2, or on how reverse colour transitions are related.

## Argument

Let $s$ be the forward state just after the blank. For suffix $q$, let $z_q$ be the final forward state and $t_q$ the reverse state just before its final blank. Write $f_k(z)=C_k(z,u)$ for the bilinear score with its second input fixed. The difference between the two blank modes is

$$
(v^T t_q) f_k(z_q).
$$

Each row requires a nonzero score for at least one target. Since the kept blank gives zero, the scalar $v^T t_q$ is nonzero. The three values $f_k(z_q)$ therefore have exactly the support listed in the table.

Set $e_i=F_i s$ and $w_i=G_i s=e_i+a_i p$, where $a_i=r_i^T s$. The first two rows force $a_0 f_2(p)$ to be nonzero. For $k=1,2$ put $g_k(z)=f_k(F_0 z)$. The next three rows give

$$
g_k(e_0)=g_k(w_0)=g_k(w_1)=0.
$$

Linearity first gives $g_k(p)=0$ and then $g_k(e_1)=0$. Hence the last row has $f_k(G_0 e_1)=(r_0^T e_1) f_k(p)$ for both $k=1,2$. Target 1 forces the shared scalar to be nonzero, so target 2 is nonzero too. This contradicts the table.

## Scope

This strengthens the [forward blank case](../OG/S479f5647de0eb064159169b021c67a1b.lean) of layout 14. Reversing the words and transposing the scores handles the [reverse blank case](../OG/S98b0d3eec173c7eabfa8831dee6afb80.lean). The case in which both readers switch their blank transition remains outside this argument.
