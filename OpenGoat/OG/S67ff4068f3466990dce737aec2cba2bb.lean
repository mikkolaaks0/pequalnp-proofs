import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.S67ff4068f3466990dce737aec2cba2bb : let m : Fin 7 → Fin 3 := ![0,0,1,1,2,2,0]; let E : Fin 4 → Finset (Fin 6) := ![{0,5},{2},{4},{1,3,5}]; let pathOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ m i → x i ≠ h j) ∧ ∀ e ∈ E r, x e.castSucc ≠ x e.succ; let oneColour := fun h : Fin 3 → Fin 3 => ∀ a b, h a = h b; let patternOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) => ∀ a b : Fin 3, (h a = h b ↔ a = b ∨ (r.val < 3 ∧ a.val ≠ r.val ∧ b.val ≠ r.val)); ∀ r h x, patternOK r h → pathOK r h x → (if r = 0 ∨ r = 3 then x 6 = h 0 else ∀ j, x 6 ≠ h j) := by
  intro m E pathOK _one patternOK r h x pat path
  let near := fun (i : Fin 7) (h : Fin 3 → Fin 3) (z : Fin 3) => ∀ j, j ≠ m i → z ≠ h j
  let test := fun r (h : Fin 3 → Fin 3) (v z : Fin 3) =>
    decide (patternOK r h ∧ near 5 h v ∧ near 6 h z ∧ ((5 : Fin 6) ∈ E r → v ≠ z))
  have small : ∀ (r : Fin 4) (a b c v z : Fin 3), test r ![a,b,c] v z = true →
      (if r = 0 ∨ r = 3 then z = a else ∀ j, z ≠ (![a,b,c] : Fin 3 → Fin 3) j) := by
    decide +kernel
  have canon : (![h 0,h 1,h 2] : Fin 3 → Fin 3) = h := by
    funext i
    have all := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    rcases all with rfl|rfl|rfl <;> rfl
  have result := small r (h 0) (h 1) (h 2) (x 5) (x 6)
  rw [canon] at result
  exact result (decide_eq_true ⟨pat,path.1 5,path.1 6,fun he => path.2 5 he⟩)
