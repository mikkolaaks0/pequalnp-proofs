import Mathlib.Data.Nat.Basic

theorem OG.S29a6b7a9f1dad1fd5786cdb97e30fe2f : ∀ (n p e : ℕ), let idv : Fin n ⊕ (Fin p × Fin e) → ℕ := Sum.elim (fun a => (a : ℕ)) (fun z => n + (z.1 : ℕ) * e + (z.2 : ℕ)); ∀ a : Fin (n + p * e), ∃ x : Fin n ⊕ (Fin p × Fin e), idv x = (a : ℕ) := by
  intro n p e idv a
  by_cases lt : a.val < n
  · exact ⟨Sum.inl ⟨a.val,lt⟩,rfl⟩
  have ep : 0 < e := by
    by_contra no
    have z : e = 0 := by omega
    have := a.isLt
    have pe : p * e = 0 := by rw [z,Nat.mul_zero]
    omega
  have row : (a.val - n) / e < p := (Nat.div_lt_iff_lt_mul ep).mpr (by omega)
  refine ⟨Sum.inr (⟨_,row⟩,⟨(a.val-n)%e,Nat.mod_lt _ ep⟩),?_⟩
  change n + (a.val-n)/e * e + (a.val-n)%e = a.val
  rw [Nat.mul_comm]
  have h := Nat.div_add_mod (a.val-n) e
  omega
