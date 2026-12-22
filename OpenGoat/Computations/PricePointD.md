# A sharp obstruction on the branch containing points 0, 3, 8 and 19

For OpenGoat `e23a5ec31b1a`, the strict numerical hypothesis is impossible. The exact minimum of its left side is

$$\frac{7\,073\,087}{2\,052\,300}
= \frac{29\,561}{8\,580}+\frac{26\,453}{24\,456\,575}.$$

This remains true **without either closure assumption**. In the enlarged problem it suffices to require coverage of the clear columns at point 3, the inclusion $\{0,3,8,19\}\subseteq U$, and $3\in V$. No price assignment is needed in this branch.

## Exhaustive argument

Let $C(A)$ be the columns clear on all rows in $A$, and $R(J)$ the rows clear on all columns in $J$. Put $B=\{2,3,5,6\}$ and $M=C(\{3\})\setminus C(B)$.

1. The mandatory four rows of U already prevent U from covering columns 0, 5, 7, 22 and 26 of M. Every row of V must be clear on those five columns. Thus V is a subset of {1,3,4,11,13,16,17,22}. This also proves the condition excluding 21 from V.
2. There are 128 subsets of these eight rows containing point 3. For each V the admissible U are precisely the sets between the four mandatory rows and $R(M\setminus C(V))$. [PricePointD.lean](../Research/PricePointD.lean) proves the two reductions for arbitrary finite tables.
3. Group these intervals by the sizes of U and V. There are 2,122,558 pairs in all. For the common columns of B, U and V the three partial sums give $q(3)>0$. With $D=\sum_r q(r)^2$, the projection term is exactly $q(3)^2/D$ by [the projection identity](../Research/PricePointA.lean). It is nonnegative. Hence any size class whose initial term exceeds the displayed minimum can be discarded. The smallest initial term discarded is $125/36$.
4. This leaves 1,069 ordered pairs, of which 628 meet both closure conditions. For each of these 1,069 pairs, evaluate the literal rational expression including the projection term. Its value is at least the displayed fraction.

The lower bound is attained by $U=\{0,3,8,10,14,19\}$ and $V=\{3,4,11,13,16,17\}$. Both sets are closed and satisfy all the membership and coverage requirements. Here $q(3)=1204$, $D=2\,736\,400$ and the initial term is $35/12$. The rational calculation for this example and the positive gap are checked in Lean.

## Consequence for the split on point 8

When 0 and 19 are in U, 21 is outside V and 8 belongs to the union, every pair passing the strict test must have 8 in V only. [The other branch](PricePointC.md) gives exact prices for all fourteen such ordered pairs. This settles both sides computationally.

## Verification

Run [PricePointD.py](PricePointD.py) with `python -B PricePointD.py` using Python 3.10+ and assertions enabled. It constructs the incidence relation directly from the affine formula, counts the discarded size classes by binomial coefficients and evaluates both forms of the projection with exact fractions. It uses no earlier price records or external packages. The finite count and the evaluations of the 1,069 pairs remain to be formalized in Lean.
