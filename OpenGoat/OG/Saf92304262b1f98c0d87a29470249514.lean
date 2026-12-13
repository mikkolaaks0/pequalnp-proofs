import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

theorem OG.Saf92304262b1f98c0d87a29470249514 : let m : Fin 7 → Fin 3 := ![0,0,1,1,2,2,0]; let E : Fin 4 → Finset (Fin 6) := ![{0,5},{2},{4},{1,3,5}]; let pathOK := fun (r : Fin 4) (h : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ m i → x i ≠ h j) ∧ ∀ e ∈ E r, x e.castSucc ≠ x e.succ; let legal := fun (e : Fin 3) (h : Fin 3 → Fin 3) => ∀ a b, a ≠ e → b ≠ e → a ≠ b → h a ≠ h b; let owns := fun (p : Fin 3 → Bool) (L R : Fin 4 → Finset (Fin 3)) => (∀ r, ∀ e ∈ L r, p e = true) ∧ (∀ r, ∀ e ∈ R r, p e = false); let allowed := fun (L R : Fin 4 → Finset (Fin 3)) (r s : Fin 4) (h : Fin 3 → Fin 3) => ∀ e ∈ L r ∪ R s, legal e h; let win := fun (L R : Fin 4 → Finset (Fin 3)) (d : Bool) (r s : Fin 4) => ∃ (h : Fin 3 → Fin 3) (x y : Fin 7 → Fin 3), allowed L R r s h ∧ pathOK r h x ∧ pathOK s h y ∧ (d = true → x 6 ≠ y 6); let fitsMasks := fun (L R : Fin 4 → Finset (Fin 3)) => (∀ r s, (L r ∪ R s).Nonempty) ∧ (∀ r, ∀ e ∈ L r ∪ R r, e.val ≠ r.val); ∀ L R : Fin 4 → Finset (Fin 3), fitsMasks L R → ∀ W : Bool → Fin 4 → Fin 4 → ℤ, (∀ d r s, W d r s ≠ 0 ↔ win L R d r s) → ∀ r s, W false r s - W true r s ≠ 0 ↔ r = s := by
  intro m E pathOK legal owns allowed win fitsMasks L R masks W enc
  let col := fun i : Fin 7 => fun h : Fin 3 → Fin 3 => fun z : Fin 3 =>
    ∀ j, j ≠ m i → z ≠ h j
  let test := fun r (h : Fin 3 → Fin 3) (z : Fin 3) =>
    col 6 h z ∧ ∀ e ∈ E r, ∃ a b : Fin 3, col e.castSucc h a ∧ col e.succ h b ∧
      a ≠ b ∧ (e.succ = 6 → b = z)
  have project (r h x) (ok : pathOK r h x) : test r h (x 6) := by
    refine ⟨ok.1 6,?_⟩
    intro e he
    exact ⟨x e.castSucc,x e.succ,ok.1 _,ok.1 _,ok.2 e he,fun eq => congrArg x eq⟩
  let kind := fun h : Fin 3 → Fin 3 =>
    if h 1 = h 2 then (0 : Fin 4) else if h 0 = h 2 then 1 else if h 0 = h 1 then 2 else 3
  let eligible := fun (h : Fin 3 → Fin 3) => decide (∃ e, legal e h)
  let valid := fun (r : Fin 4) (h : Fin 3 → Fin 3) (z : Fin 3) => decide (test r h z)
  have classify : ∀ a b c : Fin 3, eligible ![a,b,c] = true → ∀ r z, valid r ![a,b,c] z = true → r = kind ![a,b,c] := by decide +kernel
  have endpoint : ∀ a b c : Fin 3, eligible ![a,b,c] = true → ∀ z z', valid (kind ![a,b,c]) ![a,b,c] z = true → valid (kind ![a,b,c]) ![a,b,c] z' = true → z = z' := by
    decide +kernel
  have restrict (d r s) (yes : win L R d r s) : r = s ∧ d = false := by
    obtain ⟨h,x,y,allow,px,py,br⟩ := yes
    obtain ⟨e,he⟩ := masks.1 r s
    have le : ∃ e, legal e h := ⟨e,allow _ he⟩
    have canon : (![h 0,h 1,h 2] : Fin 3 → Fin 3) = h := by
      funext i
      have all : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      rcases all with rfl|rfl|rfl <;> rfl
    have k := classify (h 0) (h 1) (h 2)
    have endp := endpoint (h 0) (h 1) (h 2)
    rw [canon] at k endp
    have hx := project _ _ _ px
    have hy := project _ _ _ py
    have el : eligible h = true := decide_eq_true le
    have er := k el r _ (decide_eq_true hx)
    have es := k el s _ (decide_eq_true hy)
    refine ⟨er.trans es.symm,?_⟩
    rw [er] at hx
    rw [es] at hy
    cases d with
    | false => rfl
    | true => exact (br rfl (endp el _ _ (decide_eq_true hx) (decide_eq_true hy))).elim
  let H : Fin 4 → Fin 3 → Fin 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,1,2]]
  let X : Fin 4 → Fin 7 → Fin 3 :=
    ![![2,1,2,2,2,2,1],![2,2,2,1,2,2,2],![2,2,2,2,2,1,2],![0,0,1,1,2,2,0]]
  have works : ∀ r, pathOK r (H r) (X r) := by decide +kernel
  have good : ∀ (r : Fin 4) (e : Fin 3), e.val ≠ r.val → legal e (H r) := by decide +kernel
  intro r s
  have off : W true r s = 0 := by
    by_contra hn
    exact (by decide : true ≠ false) (restrict _ _ _ ((enc _ _ _).mp hn)).2
  rw [off,sub_zero, enc]
  constructor
  · intro h
    exact (restrict _ _ _ h).1
  · intro eq
    subst s
    exact ⟨H r,X r,X r,fun e he => good r e (masks.2 r e he),works r,works r,by simp⟩
