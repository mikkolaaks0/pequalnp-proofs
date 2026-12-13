import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.S05c28d2a5d3ece2662aff9d1b04a7447 : let C := Fin 3
let allow := fun (c : C → C) (m x : C) => ∀ k, k ≠ m → x ≠ c k
let side := fun (c : C → C) (m : C) (a b d : Prop) (x : C) => ∃ u v w : C, allow c m u ∧ allow c m v ∧ allow c 1 w ∧ allow c 1 x ∧ (a → u ≠ v) ∧ (b → v ≠ w) ∧ (d → w ≠ x)
let good := fun (i j : Fin 4) (e : Prop) => ∃ (c : C → C) (x y : C), (i ≠ 2 → c 0 ≠ c 2) ∧ (i ≠ 3 → c 0 ≠ c 1) ∧ (i ≠ 0 → c 1 ≠ c 2) ∧ side c 0 (i = 0) (i = 2) (i = 2) x ∧ side c 2 (j = 3) (j = 1 ∨ j = 2) (j = 2) y ∧ (e → x ≠ y)
¬ good 0 3 False := by
  intro C allow side good h
  obtain ⟨c,x,y,one,two,three,l,r,bridge⟩ := h
  let mask := fun c : C → C => decide (((0 : Fin 4) ≠ 2 → c 0 ≠ c 2) ∧ ((0 : Fin 4) ≠ 3 → c 0 ≠ c 1) ∧ ((0 : Fin 4) ≠ 0 → c 1 ≠ c 2))
  let left := fun (c : C → C) (x : C) => decide (side c 0 ((0 : Fin 4) = 0) ((0 : Fin 4) = 2) ((0 : Fin 4) = 2) x)
  let right := fun (c : C → C) (y : C) => decide (side c 2 ((3 : Fin 4) = 3) ((3 : Fin 4) = 1 ∨ (3 : Fin 4) = 2) ((3 : Fin 4) = 2) y)
  have table : ∀ a b v x y : C, mask ![a,b,v] = true → left ![a,b,v] x = true →
      right ![a,b,v] y = true → (False → x ≠ y) → False := by decide +kernel
  have canon : (![c 0,c 1,c 2] : C → C) = c := by
    funext j
    have q := (by decide : ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2) j
    rcases q with rfl|rfl|rfl <;> rfl
  have no := table (c 0) (c 1) (c 2) x y
  rw [canon] at no
  exact no (decide_eq_true ⟨one,two,three⟩) (decide_eq_true l) (decide_eq_true r) bridge
