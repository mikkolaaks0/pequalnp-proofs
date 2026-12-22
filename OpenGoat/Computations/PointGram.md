# The unique minimum in the branch containing 0, 8 and 19

This supplements [the point-three minimum](PricePointD.md) for OpenGoat e23a5ec31b1a. The minimum of the score with denominator min(9,|U|) is **7073087/2052300**. Exactly one ordered pair attains it.

- U = {0,3,8,10,14,19}
- V = {3,4,11,13,16,17}

For each of the 30 lines j let m(j) count how many of the three clear-column sets contain it. Let M be the sum of those counts, and let G(d) be the sum for direction d. Two lines have five common points when equal, none when distinct and parallel, and one when crossing. Expanding the column vectors with entries 43 and −157 gives Gram entries 225 + 200000 [j=k] − 40000 [dir(j)=dir(k)]. Thus the square norm of the charge equals

    225 M² + 200000 ∑ⱼ m(j)² − 40000 ∑d G(d)².

[PointGram.lean](../Research/PointGram.lean) proves this identity given the Gram entries. [PointGram.py](PointGram.py) checks all 900 entries and uses the identity to recompute the minimum from scratch. The search accounts for 2,122,558 ordered pairs without assuming closure. It prunes a size class only when its reciprocal term alone is **strictly** above the incumbent. This preserves ties. Just 1,069 pairs require the projected term.

Run `python -B PointGram.py` with assertions enabled in this directory. The Gram identity is Lean-checked. The finite minimization and uniqueness are computational results.
