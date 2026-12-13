import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

theorem OG.Sb4665c88dd34a583b1f14fc124a2fba1 : let C := fun (i j : Fin 4) (t : Bool) => ∃ a b c d e f g h x y z : Fin 3, (i ≠ 3 → x ≠ y) ∧ (i ≠ 2 → x ≠ z) ∧ (i ≠ 0 → y ≠ z) ∧ a ≠ y ∧ a ≠ z ∧ b ≠ y ∧ b ≠ z ∧ c ≠ x ∧ c ≠ z ∧ d ≠ x ∧ d ≠ z ∧ e ≠ x ∧ e ≠ y ∧ f ≠ x ∧ f ≠ y ∧ g ≠ x ∧ g ≠ z ∧ h ≠ x ∧ h ≠ z ∧ (i = 0 → a ≠ b) ∧ (i = 2 → b ≠ c ∧ c ≠ d) ∧ (j = 3 → e ≠ f) ∧ (j = 1 ∨ j = 2 → f ≠ g) ∧ (j = 2 → g ≠ h) ∧ (t = true → d ≠ h); ∀ σ : Fin 4 → Fin 4, (∀ i j, σ i = σ j → i = j) → (∀ i, C i (σ i) false ∧ ¬ C i (σ i) true) → ∀ i, σ i = i := by
  intro C σ inj admissible
  -- With two forbidden colours there is at most one available colour.
  have forced (x y a b : Fin 3) (xy : x ≠ y)
      (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) : a = b := by omega
  have lower (i : Fin 4) : σ i ≤ i := by
    obtain ⟨a,b,c,d,e,f,g,h,x,y,z,xy,xz,yz,ay,az,by',bz,cx,cz,dx,dz,ex,ey,
      fx,fy,gx,gz,hx,hz,ab,_,ef,fg,gh,_⟩ := (admissible i).1
    by_contra tooBig
    have ban3 : σ i ≠ 3 := by
      intro q
      exact ef q (forced x y e f (xy (by omega)) ex ey fx fy)
    have ban2 : σ i ≠ 2 := by
      intro q
      exact gh q (forced x z g h (xz (by omega)) gx gz hx hz)
    have row : i = 0 := by omega
    have same : y = z := by
      by_contra diff
      exact ab row (forced y z a b diff ay az by' bz)
    have gy : g ≠ y := by rw [same]; exact gz
    exact fg (by omega) (forced x y f g (xy (by omega)) fx fy gx gy)
  have h0 := lower 0
  have h1 := lower 1
  have h2 := lower 2
  have h3 := lower 3
  have h10 : σ 1 ≠ σ 0 := fun e => (by decide : (1 : Fin 4) ≠ 0) (inj _ _ e)
  have h20 : σ 2 ≠ σ 0 := fun e => (by decide : (2 : Fin 4) ≠ 0) (inj _ _ e)
  have h21 : σ 2 ≠ σ 1 := fun e => (by decide : (2 : Fin 4) ≠ 1) (inj _ _ e)
  have h30 : σ 3 ≠ σ 0 := fun e => (by decide : (3 : Fin 4) ≠ 0) (inj _ _ e)
  have h31 : σ 3 ≠ σ 1 := fun e => (by decide : (3 : Fin 4) ≠ 1) (inj _ _ e)
  have h32 : σ 3 ≠ σ 2 := fun e => (by decide : (3 : Fin 4) ≠ 2) (inj _ _ e)
  intro i
  fin_cases i <;> norm_num <;> omega
