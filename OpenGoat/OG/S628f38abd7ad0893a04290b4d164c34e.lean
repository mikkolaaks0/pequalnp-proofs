import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.S628f38abd7ad0893a04290b4d164c34e : let m : Fin 7 → Fin 3 := ![0,0,1,1,2,2,0]; let E : Fin 4 → Finset (Fin 6) := ![{0,5},{2},{4},{1,3,5}]; let pathOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ m i → x i ≠ h j) ∧ ∀ e ∈ E r, x e.castSucc ≠ x e.succ; let legal := fun (e : Fin 3) (h : Fin 3 → Fin 3) => ∀ a b, a ≠ e → b ≠ e → a ≠ b → h a ≠ h b; let owns := fun (p : Fin 3 → Bool) (L R : Fin 4 → Finset (Fin 3)) => (∀ r, ∀ e ∈ L r, p e = true) ∧ (∀ r, ∀ e ∈ R r, p e = false); let allowed := fun (L R : Fin 4 → Finset (Fin 3)) (r s : Fin 4) (h : Fin 3 → Fin 3) => ∀ e ∈ L r ∪ R s, legal e h; let win := fun (L R : Fin 4 → Finset (Fin 3)) (d : Bool) (r s : Fin 4) => ∃ (h : Fin 3 → Fin 3) (x y : Fin 7 → Fin 3), allowed L R r s h ∧ pathOK r h x ∧ pathOK s h y ∧ (d = true → x 6 ≠ y 6); let fitsMasks := fun (L R : Fin 4 → Finset (Fin 3)) => (∀ r s, (L r ∪ R s).Nonempty) ∧ (∀ r, ∀ e ∈ L r ∪ R r, e.val ≠ r.val); ∀ L R : Fin 4 → Finset (Fin 3), fitsMasks L R → ∀ r, win L R false r r := by
  intro m E pathOK legal owns allowed win fitsMasks L R masks r
  let H : Fin 4 → Fin 3 → Fin 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,1,2]]
  let X : Fin 4 → Fin 7 → Fin 3 :=
    ![![2,1,2,2,2,2,1],![2,2,2,1,2,2,2],![2,2,2,2,2,1,2],![0,0,1,1,2,2,0]]
  have works : ∀ r, pathOK r (H r) (X r) := by decide +kernel
  have good : ∀ (r : Fin 4) (e : Fin 3), e.val ≠ r.val → legal e (H r) := by decide +kernel
  exact ⟨H r,X r,X r,fun e he => good r e (masks.2 r e he),works r,works r,by simp⟩
