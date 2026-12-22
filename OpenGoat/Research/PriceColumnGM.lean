import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace SharedTwelve
open Finset

/-- Eliminate the free root cap. The exact integer threshold uses
    one less than the total before division by eleven. -/
theorem threshold {X R : Type} [DecidableEq X] (E : Finset X)
    (cells : R → Finset X) (good : R → Prop) :
    (∃ (p : X → ℕ) (d : ℕ), 11*d < ∑ x ∈ E, p x ∧
      ∀ r, good r → d < ∑ x ∈ cells r, p x →
        ∃ (w : X → ℕ) (b : ℕ), 10*b < ∑ x ∈ E \ cells r, w x ∧
          ∀ s, good s → ∑ x ∈ cells s, w x ≤ b) ↔
    (∃ p : X → ℕ, 0 < ∑ x ∈ E, p x ∧
      ∀ r, good r → (∑ x ∈ E, p x) ≤ 11 * ∑ x ∈ cells r, p x →
        ∃ (w : X → ℕ) (b : ℕ), 10*b < ∑ x ∈ E \ cells r, w x ∧
          ∀ s, good s → ∑ x ∈ cells s, w x ≤ b) := by
  constructor
  · rintro ⟨p,d,h,c⟩
    refine ⟨p, by omega, ?_⟩
    intro r hr he
    exact c r hr (by omega)
  · rintro ⟨p,h,c⟩
    refine ⟨p, ((∑ x ∈ E, p x) - 1) / 11, by omega, ?_⟩
    intro r hr he
    exact c r hr (by omega)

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

/-- The mask 33832 blocks exactly the lines hit by one of the
    four points used by the independent verifier. -/
theorem second_columns_33832 : ∀ j : Fin 30,
    (33832 &&& lines.getD j.val 0 = 0) ↔
      (∀ i ∈ ([3,5,10,15] : List ℕ), (rows.getD i 0).testBit j.val = false) := by
  decide

theorem second_rows_33832 : ∀ i : Fin 25,
    (33832 : ℕ).testBit i.val = true ↔ i.val ∈ ([3,5,10,15] : List ℕ) := by
  decide

theorem cutoff_33832 (L : ℕ) :
    952898355 < L ↔ 10481881916 ≤ 11 * L := by omega

theorem sufficient_demand_33832 :
    10 * 1000000 < (10000004 : ℕ) := by decide

/-- The mask 33840 blocks exactly the lines hit by one of the
    four points used by the independent verifier. -/
theorem second_columns_33840 : ∀ j : Fin 30,
    (33840 &&& lines.getD j.val 0 = 0) ↔
      (∀ i ∈ ([4,5,10,15] : List ℕ), (rows.getD i 0).testBit j.val = false) := by
  decide

theorem second_rows_33840 : ∀ i : Fin 25,
    (33840 : ℕ).testBit i.val = true ↔ i.val ∈ ([4,5,10,15] : List ℕ) := by
  decide

theorem cutoff_33840 (L : ℕ) :
    952707793 < L ↔ 10479785729 ≤ 11 * L := by omega

theorem sufficient_demand_33840 :
    10 * 1000000 < (10000001 : ℕ) := by decide

/-- The mask 33952 blocks exactly the lines hit by one of the
    four points used by the independent verifier. -/
theorem second_columns_33952 : ∀ j : Fin 30,
    (33952 &&& lines.getD j.val 0 = 0) ↔
      (∀ i ∈ ([5,7,10,15] : List ℕ), (rows.getD i 0).testBit j.val = false) := by
  decide

theorem second_rows_33952 : ∀ i : Fin 25,
    (33952 : ℕ).testBit i.val = true ↔ i.val ∈ ([5,7,10,15] : List ℕ) := by
  decide

theorem cutoff_33952 (L : ℕ) :
    954789716 < L ↔ 10502686878 ≤ 11 * L := by omega

theorem sufficient_demand_33952 :
    10 * 1000000 < (10000005 : ℕ) := by decide

end SharedTwelve
