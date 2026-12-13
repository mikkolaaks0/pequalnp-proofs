import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

private theorem fewColumns : ∀ (m n : ℕ) (tag : Fin m → Fin (2 ^ n)) (P : Fin m → Fin (2 ^ n) → Bool) (E : Fin m → Finset (Fin m)), (∀ i j, i ∉ E j → (P i (tag j) = true ↔ j ≤ i)) → ∀ (e : ℕ) (S : Finset (Fin m)), (∀ j ∈ S, (E j).card ≤ e) → S.card ≤ 2 ^ n * (2 * e + 1) := by
  intro m n tag P E valid e S few
  -- Every test between equally tagged columns must fail in one of them.
  have close (j k : Fin m) (hj : j ∈ S) (hk : k ∈ S) (eq : tag j = tag k) :
      j.val ≤ k.val + 2 * e := by
    let pos : Fin (j.val - k.val) → Fin m :=
      fun z => ⟨k.val + z.val, by omega⟩
    have le : (Finset.univ : Finset (Fin (j.val-k.val))).card ≤ (E j ∪ E k).card := by
      apply Finset.card_le_card_of_injOn pos
      · intro z _
        by_cases hit : pos z ∈ E j
        · exact Finset.mem_union.mpr (Or.inl hit)
        apply Finset.mem_union.mpr
        right
        by_contra miss
        have lo : k ≤ pos z := by change k.val ≤ k.val + z.val; omega
        have hi : pos z < j := by change k.val + z.val < j.val; omega
        have yes := (valid (pos z) k miss).mpr lo
        rw [← eq] at yes
        exact (not_le_of_gt hi) ((valid (pos z) j hit).mp yes)
      · intro x _ y _ same
        apply Fin.ext
        exact Nat.add_left_cancel (congrArg Fin.val same : k.val + x.val = k.val + y.val)
    rw [Finset.card_univ, Fintype.card_fin] at le
    have add := Finset.card_union_le (E j) (E k)
    have h1 := few j hj
    have h2 := few k hk
    omega
  -- The residue distinguishes columns inside a tag class of diameter 2e.
  let d := 2 * e + 1
  let f : Fin m → Fin (2 ^ n) × Fin d :=
    fun j => (tag j, ⟨j.val % d, Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have bound : S.card ≤ (Finset.univ : Finset (Fin (2 ^ n) × Fin d)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro _ _
      exact Finset.mem_univ _
    intro j hj k hk h
    have eq : tag j = tag k := congrArg Prod.fst h
    have er : j.val % d = k.val % d :=
      congrArg (fun p : Fin (2 ^ n) × Fin d => p.2.val) h
    have left := close j k hj hk eq
    have right := close k j hk hj eq.symm
    have ej := Nat.mod_add_div j.val d
    have ek := Nat.mod_add_div k.val d
    have step : ∀ a b : ℕ, a < b → d * a + d ≤ d * b := by
      intro a b hab
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left d hab
    apply Fin.ext
    have ed : d = 2 * e + 1 := rfl
    rcases lt_trichotomy (j.val / d) (k.val / d) with lt | he | gt
    · have hlt := step _ _ lt
      omega
    · rw [he] at ej
      omega
    · have hgt := step _ _ gt
      omega
  simpa [d] using bound

theorem OG.S3a76a5846a3b33caad438409e07a5122 : ∀ (m n : ℕ) (tag : Fin m → Fin (2 ^ n)) (P : Fin m → Fin (2 ^ n) → Bool) (E : Fin m → Finset (Fin m)), (∀ i j, i ∉ E j → (P i (tag j) = true ↔ j ≤ i)) → ∀ e : ℕ, (∀ j, (E j).card ≤ e) → m ≤ 2 ^ n * (2 * e + 1) := by
  intro m n tag P E valid e few
  have cap := fewColumns m n tag P E valid e Finset.univ (fun j _ => few j)
  simpa using cap
