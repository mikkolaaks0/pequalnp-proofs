import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

theorem OG.Scbf8a320f3a3c5fa767a8005a528e2b3 : let pat := fun (p : Fin 4) (i : Fin 3) => if p.val = 3 then i else if i.val = p.val then (1 : Fin 3) else 0
∀ c : Fin 3 → Fin 3, (∃ i j, c i ≠ c j) → ∃ p : Fin 4, ∃ f : Fin 3 → Fin 3, (∀ i j, f i = f j → i = j) ∧ ∀ i, f (c i) = pat p i := by
  decide +kernel
