import Mathlib.Data.Fintype.Basic

theorem OG.Sec3a185a51b4097463baf0d50b36eba1 : ¬ (let side := fun (s : Fin 7 → Fin 3) (e : Fin 6 → Bool) (c : Fin 3 → Fin 3) (x : Fin 7 → Fin 3) => (∀ i j, j ≠ s i → x i ≠ c j) ∧ ∀ i : Fin 6, e i = true → x i.castSucc ≠ x i.succ
let pat := fun (p : Fin 4) (i : Fin 3) => if p.val = 3 then i else if i.val = p.val then (1 : Fin 3) else 0
∀ s e (p : Fin 4), p.val < 3 → side s e (pat 3) s → ∃ x, side s e (pat p) x) := by
  intro claim
  let s : Fin 7 → Fin 3 := fun i => if i = 0 then 0 else 1
  let e : Fin 6 → Bool := fun i => decide (i = 0)
  obtain ⟨x,hx,he⟩ := claim s e 2 (by decide) (by decide)
  have f0 : x 0 ≠ 0 := hx 0 1 (by decide)
  have f1 : x 0 ≠ 1 := hx 0 2 (by decide)
  have g0 : x 1 ≠ 0 := hx 1 0 (by decide)
  have g1 : x 1 ≠ 1 := hx 1 2 (by decide)
  have diff : x 0 ≠ x 1 := he 0 (by decide)
  omega
