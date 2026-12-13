import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

theorem OG.S630a02ee877dac20fa16d49dcb2f6d2e : let D := Fin 5 × Fin 3; let c : Fin 5 → Fin 3 → Fin 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,1,2],![0,0,0]]; let pal := fun (k : Fin 5) (a : Fin 3) => Finset.univ.filter (fun z : Fin 3 => ∀ j, j ≠ a → z ≠ c k j); let stepEnd := fun (a : Fin 3) (b : Bool) (k : Fin 5) (T : Finset (Fin 3)) => (pal k a).filter (fun z => ∃ y ∈ T, b = false ∨ z ≠ y); let tags := fun (a u : Fin 3) (b : Bool) => Finset.univ.filter (fun p : Fin 5 × Fin 3 => p.1 ≠ 4 ∧ ∃ T ⊆ pal p.1 u, stepEnd a b p.1 T = {p.2}); ∀ a u, (tags a u false ∪ tags a u true).card = if a = u then 5 else 4 := by
  decide +kernel
