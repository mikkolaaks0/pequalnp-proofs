import Mathlib.Data.List.Basic
import Mathlib.Tactic.Push

theorem OG.S354fd8bd3e44219ccec2059c4c5ec342 : let L := Option (Fin 3) × Bool; let clean := fun w : List L => ∀ e ∈ w, e.2 = true ∨ e.1 = some 0; ∀ w : List L, w.length = 7 → ¬ clean w → (∀ (p s : List L) (e : L), w = p ++ [e] ++ s → ¬ clean [e] → 3 ≤ p.length ∧ 3 ≤ s.length) → ∃ p e s, w = p ++ [e] ++ s ∧ p.length = 3 ∧ s.length = 3 ∧ clean p ∧ clean s ∧ ¬ clean [e] := by
  intro L clean w len dirty bound
  have bad (u) (h : ¬ clean u) : ∃ p e s, u = p ++ [e] ++ s ∧ ¬ clean [e] := by
    unfold clean at h
    rw [not_forall] at h
    obtain ⟨e,h⟩ := h
    have he := not_imp.mp h
    obtain ⟨he,no⟩ := he
    obtain ⟨p,s,eq⟩ := List.append_of_mem he
    refine ⟨p,e,s,by simpa using eq,?_⟩
    intro g
    exact no ((g e List.mem_cons_self))
  obtain ⟨p,e,s,eq,he⟩ := bad w dirty
  obtain ⟨lp,ls⟩ := bound p s e eq he
  rw [eq,List.length_append,List.length_append,List.length_singleton] at len
  refine ⟨p,e,s,eq,by omega,by omega,?_,?_,he⟩
  · by_contra no
    obtain ⟨a,b,c,hh,hb⟩ := bad p no
    have h := (bound a (c ++ [e] ++ s) b (by rw [eq,hh]; simp [List.append_assoc]) hb).1
    rw [hh,List.length_append,List.length_append,List.length_singleton] at len
    omega
  · by_contra no
    obtain ⟨a,b,c,hh,hb⟩ := bad s no
    have h := (bound (p ++ [e] ++ a) c b (by rw [eq,hh]; simp [List.append_assoc]) hb).2
    rw [hh,List.length_append,List.length_append,List.length_singleton] at len
    omega
