import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem OG.Sc1ccad54fb3f76bce082018e2daf8f8c : ∀ (m : ℕ) (E : Fin m → Fin m → Prop) (R W : ℕ → Fin m → Fin m → Prop), (∀ a, E a a) → (∀ a b, R 0 a b ↔ E a b) → (∀ k a b, R (k+1) a b ↔ ∃ c, R k a c ∧ R k c b) → (∀ a b, W 0 a b ↔ a = b) → (∀ j a b, W (j+1) a b ↔ ∃ c, E a c ∧ W j c b) → ∀ k a b, R k a b ↔ ∃ j ≤ 2^k, W j a b := by
  intro m E R W refl base step zero succ
  have concat (p q : ℕ) (a b) : W (p+q) a b ↔ ∃ c, W p a c ∧ W q c b := by
    induction p generalizing a with
    | zero => simp [zero]
    | succ p ih =>
      rw [Nat.succ_add,succ]
      constructor
      · rintro ⟨d,ad,h⟩
        obtain ⟨c,dc,cb⟩ := (ih d).mp h
        exact ⟨c,(succ _ _ _).mpr ⟨d,ad,dc⟩,cb⟩
      · rintro ⟨c,ac,cb⟩
        obtain ⟨d,ad,dc⟩ := (succ _ _ _).mp ac
        exact ⟨d,ad,(ih d).mpr ⟨c,dc,cb⟩⟩
  intro k
  induction k with
  | zero =>
    intro a b
    rw [base,Nat.pow_zero]
    constructor
    · intro ab
      exact ⟨1,le_rfl,(succ _ _ _).mpr ⟨b,ab,(zero _ _).mpr rfl⟩⟩
    · rintro ⟨j,h,w⟩
      have c : j = 0 ∨ j = 1 := by omega
      rcases c with rfl|rfl
      · obtain rfl := (zero _ _).mp w
        exact refl _
      · obtain ⟨u,au,ub⟩ := (succ 0 _ _).mp w
        rwa [← (zero _ _).mp ub]
  | succ k ih =>
    intro a b
    rw [step,Nat.pow_succ]
    constructor
    · rintro ⟨c,ac,cb⟩
      obtain ⟨p,hp,u⟩ := (ih _ _).mp ac
      obtain ⟨q,hq,v⟩ := (ih _ _).mp cb
      exact ⟨p+q,by omega,(concat _ _ _ _).mpr ⟨c,u,v⟩⟩
    · rintro ⟨j,h,w⟩
      let p := min j (2^k)
      have eq : p + (j-p) = j := by unfold p; omega
      obtain ⟨c,ac,cb⟩ := (concat p (j-p) a b).mp (by rwa [eq])
      exact ⟨c,(ih _ _).mpr ⟨p,by unfold p; omega,ac⟩,
        (ih _ _).mpr ⟨j-p,by unfold p; omega,cb⟩⟩
