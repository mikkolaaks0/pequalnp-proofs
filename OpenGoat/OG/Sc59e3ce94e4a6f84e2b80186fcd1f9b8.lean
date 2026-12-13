import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

theorem OG.Sc59e3ce94e4a6f84e2b80186fcd1f9b8 : let D := Fin 5 × Fin 3; let c : Fin 5 → Fin 3 → Fin 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,1,2],![0,0,0]]; let pal := fun (k : Fin 5) (a : Fin 3) => Finset.univ.filter (fun z : Fin 3 => ∀ j, j ≠ a → z ≠ c k j); let stepEnd := fun (a : Fin 3) (b : Bool) (k : Fin 5) (T : Finset (Fin 3)) => (pal k a).filter (fun z => ∃ y ∈ T, b = false ∨ z ≠ y); let tags := fun (a u : Fin 3) (b : Bool) => Finset.univ.filter (fun p : Fin 5 × Fin 3 => p.1 ≠ 4 ∧ ∃ T ⊆ pal p.1 u, stepEnd a b p.1 T = {p.2}); ∃ f : Fin 3 → Fin 3 → Bool → (Fin 5 × Fin 3) → Fin 3, ∀ a u b, Set.InjOn (f a u b) ↑(tags a u b) := by
  intro D c pal stepEnd tags
  have count : ∀ a u b, (tags a u b).card ≤ 3 := by decide +kernel
  let code := fun a u b => Fintype.equivFin (↑(tags a u b) : Type)
  let f := fun a u b p => if h : p ∈ tags a u b then
      Fin.castLE (show Fintype.card (↑(tags a u b) : Type) ≤ 3 by
        simpa using count a u b) (code a u b ⟨p,h⟩) else 0
  refine ⟨f,?_⟩
  intro a u b x hx y hy eq
  have hx' : x ∈ tags a u b := hx
  have hy' : y ∈ tags a u b := hy
  simp only [f,dif_pos hx',dif_pos hy'] at eq
  have e : code a u b ⟨x,hx'⟩ = code a u b ⟨y,hy'⟩ := Fin.ext (congrArg (fun z : Fin 3 => z.val) eq)
  exact congrArg Subtype.val ((code a u b).injective e)
