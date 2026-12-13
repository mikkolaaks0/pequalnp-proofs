import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.Sd3af467e6c32d4f867e6e73a1ea064b0 : let m : Fin 7 → Fin 3 := ![0,0,1,1,2,2,0]; let E : Fin 4 → Finset (Fin 6) := ![{0,5},{2},{4},{1,3,5}]; let pathOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ m i → x i ≠ h j) ∧ ∀ e ∈ E r, x e.castSucc ≠ x e.succ; let oneColour := fun h : Fin 3 → Fin 3 => ∀ a b, h a = h b; let patternOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) => ∀ a b : Fin 3, (h a = h b ↔ a = b ∨ (r.val < 3 ∧ a.val ≠ r.val ∧ b.val ≠ r.val)); ∀ h, patternOK 2 h → ∃ x, pathOK 2 h x := by
  intro m E pathOK _one patternOK h pat
  have missing : ∃ z, ∀ j, z ≠ h j := by
    have q : ∀ a b c : Fin 3, a = b → ∃ z : Fin 3, ∀ j, z ≠ (![a,b,c] : Fin 3 → Fin 3) j := by decide +kernel
    have canon : (![h 0,h 1,h 2] : Fin 3 → Fin 3) = h := by
      funext i
      have all := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      rcases all with rfl|rfl|rfl <;> rfl
    have ans := q (h 0) (h 1) (h 2) ((pat 0 1).mpr (.inr (by decide)))
    rw [canon] at ans
    exact ans
  obtain ⟨z,hz⟩ := missing
  refine ⟨fun i => if i = 5 then h 2 else z,?_,?_⟩
  · intro i j ne
    change (if i = 5 then h 2 else z) ≠ h j
    split
    · next hi =>
      subst i
      change j ≠ 2 at ne
      intro eq
      rcases (pat 2 j).mp eq with e|hh
      · exact ne e.symm
      · exact hh.2.1 rfl
    · exact hz j
  · intro e he
    have key : e = 4 := Finset.mem_singleton.mp he
    subst e
    exact hz 2
