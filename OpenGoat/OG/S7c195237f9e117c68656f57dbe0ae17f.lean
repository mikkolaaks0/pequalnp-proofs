import PEqualNP.Defs.Search

open PEqualNP.Search

/- The SAT language is defined by existence of an encoding.
   The following cancellation lemmas recover the exact formula. -/
private theorem unpack (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

private def digits (w tail : List Bool) :=
  w.flatMap (fun b => [true,b]) ++ false :: true :: tail

private theorem readDigits (x y r s : List Bool) (e : digits x r = digits y s) :
    x = y ∧ r = s := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa [digits] using e
    | cons => simp [digits] at e
  | cons a x ih =>
    cases y with
    | nil => simp [digits] at e
    | cons b y =>
      change true :: a :: digits x r = true :: b :: digits y s at e
      obtain ⟨ab,h⟩ := List.cons.inj (List.cons.inj e).2
      obtain ⟨xy,rs⟩ := ih y h
      exact ⟨by rw [ab,xy],rs⟩

private theorem readLit (l k : Literal) (r s : List Bool)
    (e : encodeLiteral l ++ r = encodeLiteral k ++ s) : l = k ∧ r = s := by
  obtain ⟨i,a⟩ := l
  obtain ⟨j,b⟩ := k
  have E : true :: a :: digits i.bits r = true :: b :: digits j.bits s := by
    simpa [encodeLiteral,digits,List.append_assoc] using e
  obtain ⟨ab,h⟩ := List.cons.inj (List.cons.inj E).2
  obtain ⟨bits,rs⟩ := readDigits _ _ _ _ h
  have ij : i = j := by rw [← unpack i, bits, unpack j]
  exact ⟨by rw [ij,ab],rs⟩

private theorem encodeCons (l : Literal) (c : Clause) :
    encodeClause (l :: c) = encodeLiteral l ++ encodeClause c := by
  simp [encodeClause,List.append_assoc]

private theorem readClause (c d : Clause) (r s : List Bool)
    (e : encodeClause c ++ r = encodeClause d ++ s) : c = d ∧ r = s := by
  induction c generalizing d with
  | nil =>
    cases d with
    | nil => simpa [encodeClause] using e
    | cons => simp [encodeClause,encodeLiteral] at e
  | cons l c ih =>
    cases d with
    | nil => simp [encodeClause,encodeLiteral] at e
    | cons k d =>
      rw [encodeCons, encodeCons, List.append_assoc, List.append_assoc] at e
      obtain ⟨lk,h⟩ := readLit _ _ _ _ e
      obtain ⟨cd,rs⟩ := ih d h
      exact ⟨by rw [lk,cd],rs⟩

private theorem readFormula (G H : CNF) (e : encodeCNF G = encodeCNF H) : G = H := by
  induction G generalizing H with
  | nil =>
    cases H with
    | nil => rfl
    | cons => simp [encodeCNF,encodeClause] at e
  | cons c G ih =>
    cases H with
    | nil => simp [encodeCNF,encodeClause] at e
    | cons d H =>
      change encodeClause c ++ encodeCNF G = encodeClause d ++ encodeCNF H at e
      obtain ⟨cd,h⟩ := readClause _ _ _ _ e
      rw [cd,ih H h]

theorem OG.S7c195237f9e117c68656f57dbe0ae17f : open PEqualNP.Search in
∀ (q : List Bool → Bool), (∀ w, q w = true ↔ w ∈ SAT) → let step := fun (G : CNF) (l : Literal) => [(l.1, q (encodeCNF ([(l.1,true)] :: G)))] :: G; ∀ (G : CNF) (xs : Clause), Satisfiable G → Satisfiable (xs.foldl step G) := by
  intro q spec step G xs
  have advance (F : CNF) (l : Literal) (h : Satisfiable F) : Satisfiable (step F l) := by
    by_cases yes : q (encodeCNF ([(l.1,true)] :: F)) = true
    · obtain ⟨H,enc,ok⟩ := (spec _).mp yes
      have eq := readFormula _ _ enc
      rw [eq] at ok
      simpa only [step,yes] using ok
    · obtain ⟨σ,hs⟩ := h
      have neg : σ l.1 = false := by
        cases e : σ l.1 with
        | false => rfl
        | true =>
          exfalso
          apply yes
          apply (spec _).mpr
          exact ⟨_,rfl,σ,by simpa [CNF.eval,Clause.eval,Literal.eval,e] using hs⟩
      have no : q (encodeCNF ([(l.1,true)] :: F)) = false := by
        cases e : q (encodeCNF ([(l.1,true)] :: F)) with
        | false => rfl
        | true => exact False.elim (yes e)
      refine ⟨σ,?_⟩
      simpa [step,no,CNF.eval,Clause.eval,Literal.eval,neg] using hs
  induction xs generalizing G with
  | nil => exact fun h => h
  | cons l xs ih => exact fun h => ih (step G l) (advance G l h)
