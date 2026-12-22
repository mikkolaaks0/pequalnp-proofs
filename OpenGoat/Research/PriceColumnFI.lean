import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace ColumnPairTwoSixteen
open Finset

def rows : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,
   76022852,83921032,68227344,138938625,142643714,151068708,135413832,
   136578192,276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

def lines : List ℕ :=
  [1082401,2164802,4329604,8659208,17318416,17043521,1581186,2146564,
   4261384,8521776,8470657,16909570,1313284,2625576,4235344,4720897,
   8425986,16850980,1196104,2360464,2236929,4472866,8913988,16812168,
   1118480,31,992,31744,1015808,32505856]

/-- The mask 34336 blocks exactly the lines hit by one of the
    four points used by the independent verifier. -/
theorem second_columns : ∀ j : Fin 30,
    (34336 &&& lines.getD j.val 0 = 0) ↔
      (∀ i ∈ ([5,9,10,15] : List ℕ), (rows.getD i 0).testBit j.val = false) := by
  decide

theorem second_rows : ∀ i : Fin 25,
    (34336 : ℕ).testBit i.val = true ↔ i.val ∈ ([5,9,10,15] : List ℕ) := by
  decide

/-- Exact cutoff used to select the conditional rows. -/
theorem threshold (L : ℕ) :
    950226559 < L ↔ 10452492150 ≤ 11 * L := by omega

theorem sufficient_demand : 10 * 1000000 < (10000006 : ℕ) := by decide

end ColumnPairTwoSixteen
