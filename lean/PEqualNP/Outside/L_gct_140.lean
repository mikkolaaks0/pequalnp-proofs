import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

open PEqualNP.RiffleRank

set_option maxHeartbeats 0 in
private lemma six {F : Type} [Field F] : RiffleRankLe 6 (pairId (Fin 3) F) := by
  let e (i j : Fin 3) : F := if j = i then 1 else 0
  let cross (i j b z : Fin 3) : F :=
    if b = i then e j z else if b = j then e i z else 0
  let signed (i b d : Fin 3) : F := if d = i then (if b = i then 1 else -1) else 0
  let A : Fin 6 → Fin 3 → F :=
    ![e 0, e 1, e 2, fun z => e 0 z + e 1 z, fun z => e 0 z + e 2 z,
      fun z => e 1 z + e 2 z]
  let C : Fin 6 → Fin 3 → Fin 3 → F :=
    ![fun _ z => e 0 z, fun _ z => e 1 z, fun _ z => e 2 z,
      cross 0 1, cross 0 2, cross 1 2]
  let D : Fin 6 → Fin 3 → Fin 3 → F :=
    ![signed 0, signed 1, signed 2, cross 0 1, cross 0 2, cross 1 2]
  refine ⟨fun i a b c d => A i a * C i b c * D i b d,
    fun i => ⟨A i, C i, D i, fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [A, C, D, pairId, e, cross, signed, Fin.sum_univ_succ]

end PEqualNP.Outside.L_gct_140

theorem PEqualNP.Outside.L_gct_140 :
    ∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F fieldF
  exact PEqualNP.Outside.L_gct_140.six
