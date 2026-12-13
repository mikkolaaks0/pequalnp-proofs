import Mathlib.Data.List.Basic

theorem OG.S5e0e5510f23a7ae263456a30e4ef1a45 : ∀ (p w : List Bool) (S : List Bool → List Bool → List Bool → Prop), let m := (p.takeWhile (fun b => b)).length; let n := w.length; (2*m+1 ≤ p.length ∧ (p.drop (2*m+1)).foldl (fun (s : ℕ) (b : Bool) => min (n+1) (2*s + (if b then 1 else 0))) 0 = n ∧ S ((p.drop (m+1)).take m) (p.drop (2*m+1)) w) ↔ ∃ x c : List Bool, p = List.replicate x.length true ++ [false] ++ x ++ c ∧ c.foldl (fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)) 0 = n ∧ S x c w := by
  intro p w S m n
  let full := fun (s : ℕ) (b : Bool) => 2*s + (if b then 1 else 0)
  let sat := fun (s : ℕ) (b : Bool) => min (n+1) (full s b)
  have fold (c : List Bool) (s : ℕ) :
      c.foldl sat (min (n+1) s) = min (n+1) (c.foldl full s) := by
    induction c generalizing s with
    | nil => rfl
    | cons b c ih =>
      have q : sat (min (n+1) s) b = min (n+1) (full s b) := by
        unfold sat full
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      rw [List.foldl_cons, List.foldl_cons, q, ih]
  have ok (c : List Bool) : c.foldl sat 0 = n ↔ c.foldl full 0 = n := by
    have q := fold c 0
    rw [Nat.min_eq_right (Nat.zero_le _)] at q
    omega
  have header (L : List Bool) (k : ℕ) (hk : (L.takeWhile fun b => b).length = k)
      (hl : k < L.length) : ∃ t, L = List.replicate k true ++ false :: t := by
    induction L generalizing k with
    | nil => simp at hl
    | cons b L ih =>
      cases b
      · simp at hk
        subst k
        exact ⟨L,rfl⟩
      · simp only [List.takeWhile_cons, ite_true, List.length_cons] at hk hl
        subst k
        obtain ⟨t,eq⟩ := ih _ rfl (by omega)
        exact ⟨t,by rw [List.replicate_succ,List.cons_append]; exact congrArg (List.cons true) eq⟩
  have read (k : ℕ) (t : List Bool) :
      (List.replicate k true ++ false :: t).takeWhile (fun b => b) = List.replicate k true := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]
  constructor
  · rintro ⟨bound,score,valid⟩
    obtain ⟨t,eq⟩ := header p m rfl (by omega)
    have len : m ≤ t.length := by
      have hh := congrArg List.length eq
      simp only [List.length_append,List.length_replicate,List.length_cons] at hh
      omega
    have d1 : p.drop (m+1) = t := by
      calc
        _ = (List.replicate m true ++ false :: t).drop (m+1) := congrArg (List.drop _) eq
        _ = t := by
          rw [show m + 1 = (List.replicate m true).length + 1 by simp, ← List.drop_drop, List.drop_left]
          rfl
    have d2 : p.drop (2*m+1) = t.drop m := by
      rw [show 2*m+1 = m+1+m by omega, ← List.drop_drop, d1]
    rw [d1,d2] at valid
    rw [d2] at score
    refine ⟨t.take m,t.drop m,?_,(ok _).mp score,valid⟩
    rw [List.length_take, Nat.min_eq_left len, List.append_assoc, List.append_assoc,
      List.take_append_drop]
    exact eq
  · rintro ⟨x,c,eq,score,valid⟩
    have em : m = x.length := by
      unfold m
      rw [eq, List.append_assoc, List.append_assoc]
      simp only [List.singleton_append,read,List.length_replicate]
    rw [em,eq]
    have d1 : (List.replicate x.length true ++ [false] ++ x ++ c).drop (x.length+1) = x ++ c := by
      rw [List.append_assoc (_ ++ [false]) x c, List.drop_append_of_le_length (by simp)]
      simp
    have d2 : (List.replicate x.length true ++ [false] ++ x ++ c).drop (2*x.length+1) = c := by
      rw [show 2*x.length+1 = x.length+1+x.length by omega, ← List.drop_drop, d1]
      simp
    rw [d1, d2, List.take_left]
    exact ⟨by simp; omega,(ok _).mpr score,valid⟩
