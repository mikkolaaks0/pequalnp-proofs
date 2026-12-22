# A fractional obstruction for the three-block opening

OpenGoat `dc738e71cfd7` asks about an **integral** completion by eleven more maximal rectangles. The following result rules out a particular proof strategy. It leaves the integral question open.

Both choices of the third rectangle and **all five choices of how to meet the extra cell condition** admit fractional solutions. They satisfy every residual cell demand and every positive row and column deficit, multiplied by **1.0011**. Thus even a separate system of nonnegative aggregate prices in each of these ten cases cannot separate the required demands from the sum of the allowed per-slot charges.

## The ten cases

The two keys are 236 and 249, giving (9,11) and (9,24). Fix the first three blocks as in the task. This leaves 472 cells for the first key and 471 for the second. Each remaining slot 0 to 4 must contain the corresponding marked cell from the list (11,7), (12,12), (14,24), (17,27), (20,9). Slot 0 excludes row 0. Slot 1 has exactly four rows.

For a fixed key classify the placement of (5,22) by its first occurrence among slots 0 through 3. This gives cases 0 through 3. In case 4 it occurs in none of those four slots, so the extra requirement forces at least one of slots 5 through 10 to contain it. Permute those six interchangeable slots to designate slot 5. This reasoning does not use slot 4 to witness the extra condition.

## Why this limits the pricing method

In each case the data give a fractional mixture of maximal rectangles for every slot. Every supported rectangle satisfies that slot's individual restrictions. Each mixture has total mass one. For each cell outside the first three blocks the aggregate incidence is at least 1.0011. For a point or line occurring in b of the three fixed blocks, aggregate incidence is at least 1.0011 times max(0, 3 − b).

Give the demands any nonnegative prices. Write H for their total required value and L(r) for the value contributed by rectangle r. If every legal rectangle of slot j has L(r) at most M(j), double counting gives

    1.0011 H  ≤  sum over slots of expected L  ≤  sum over slots of M(j).

One cannot have H greater than the right-hand side. [The Lean calculation](../Research/SlotMixtures.lean) proves the weighted identity and bound with integer scaling. It takes the checked supply hypotheses as inputs. Joint constraints on combinations of slots and integrality arguments are outside this bound.

## Check the data

Run `python -B SlotMixtures.py` with Python 3.10+ and assertions enabled, alongside [RowEight.py](RowEight.py) and [the records](SlotMixtures.txt). There are 3,889 records. Each header starts with @ followed by y, the placement case and the number of records. A record gives a slot class, a row-set bit mask and a numerator with denominator 100,000,000. The verifier derives the columns and checks maximality from the original point masks.

When a class represents m interchangeable slots, its records have total mass m. Dividing each of those weights by m and assigning the resulting distribution to each of the m slots preserves aggregate incidences. In cases 0 to 3 the last class represents six slots. In case 4 there is a separate designated slot and a class representing the remaining five. All checks use integer arithmetic.
