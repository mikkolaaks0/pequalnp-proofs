import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Bitwise

theorem OG.S7e24023a194ee5ee093753bc0ad992a6 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let z := fun (i : Fin 25) (j : Fin 30) ↦ (M.getD i.val 0).testBit j.val = false; let F : Finset (Fin 25) := {0,1,5,6,13,23}; let G : Finset (Fin 30) := {2,4,7,8,12,19,23,24,28}; let move := fun (p : Equiv.Perm (Fin 25)) (q : Equiv.Perm (Fin 30)) ↦ F.map p.toEmbedding = F ∧ G.map q.toEmbedding = G ∧ ∀ i j, z (p i) (q j) ↔ z i j; ∀ (p : Equiv.Perm (Fin 25)) (q : Equiv.Perm (Fin 30)), move p q → p 0 ∈ F ∧ p 1 ∈ F ∧ p 5 ∈ F ∧ p 0 ≠ p 1 ∧ p 0 ≠ p 5 ∧ p 1 ≠ p 5 := by
  intro M z F G move p q mv
  have keep (i : Fin 25) (hi : i ∈ F) : p i ∈ F := by
    rw [← mv.1]
    exact Finset.mem_map.mpr ⟨i,hi,rfl⟩
  exact ⟨keep _ (by unfold F; decide), keep _ (by unfold F; decide),
    keep _ (by unfold F; decide), p.injective.ne (by decide),
    p.injective.ne (by decide), p.injective.ne (by decide)⟩
