import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.Sb87e86b074973ce078576a378f73fbfc : let m : Fin 7 → Fin 3 := ![0,0,1,1,2,2,0]; let E : Fin 4 → Finset (Fin 6) := ![{0,5},{2},{4},{1,3,5}]; let pathOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ m i → x i ≠ h j) ∧ ∀ e ∈ E r, x e.castSucc ≠ x e.succ; let oneColour := fun h : Fin 3 → Fin 3 => ∀ a b, h a = h b; let patternOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) => ∀ a b : Fin 3, (h a = h b ↔ a = b ∨ (r.val < 3 ∧ a.val ≠ r.val ∧ b.val ≠ r.val)); ∀ h, patternOK 3 h → ∃ x, pathOK 3 h x := by
  intro m E pathOK _one patternOK h pat
  have inj (a b) (ne : a ≠ b) : h a ≠ h b := fun he =>
    ((pat a b).mp he).elim ne (fun q => (by decide : ¬ (3 : Fin 4).val < 3) q.1)
  have links : ∀ e ∈ E 3, m e.castSucc ≠ m e.succ := by decide
  exact ⟨fun i => h (m i),fun i j ne => inj _ _ ne.symm,fun e he => inj _ _ (links e he)⟩
