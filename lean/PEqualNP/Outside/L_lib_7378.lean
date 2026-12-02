import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7378_aux

def left (b : ℕ) {a : ℕ} (i : ZMod a) : ZMod (a + b) := (i.val : ZMod (a + b))

def right (a : ℕ) {b : ℕ} (i : ZMod b) : ZMod (a + b) := ((a + i.val : ℕ) : ZMod (a + b))

def sign {m : ℕ} (c : ZMod m → Fin 3) (i : ZMod m) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

def rename (a0 a1 b0 b1 x : Fin 3) : Fin 3 :=
  if x = b0 then a0 else if x = b1 then a1 else
    if a0 ≠ 0 ∧ a1 ≠ 0 then 0 else if a0 ≠ 1 ∧ a1 ≠ 1 then 1 else 2

theorem rename_eq : ∀ a0 a1 b0 b1 : Fin 3, a0 ≠ a1 → b0 ≠ b1 →
    ∀ x y, rename a0 a1 b0 b1 x = rename a0 a1 b0 b1 y ↔ x = y := by
  decide +kernel

def splice {a b : ℕ} (A : ZMod a → Fin 3) (B : ZMod b → Fin 3)
    (i : ZMod (a + b)) : Fin 3 :=
  if i.val < a then A (i.val : ZMod a) else
    rename (A 0) (A (-1)) (B 0) (B (-1)) (B ((i.val - a : ℕ) : ZMod b))

theorem succ_val {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : ZMod m) :
    (i + 1).val = if i.val + 1 < m then i.val + 1 else 0 := by
  have ho : (1 : ZMod m).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
  rw [ZMod.val_add, ho]
  split
  next h => exact Nat.mod_eq_of_lt h
  next h =>
    have hi := ZMod.val_lt i
    have he : i.val + 1 = m := by omega
    rw [he, Nat.mod_self]

theorem pred_val {m : ℕ} [NeZero m] (hm : 3 ≤ m) (i : ZMod m) :
    (i - 1).val = if i.val = 0 then m - 1 else i.val - 1 := by
  have h := succ_val hm (i - 1)
  have hlt := ZMod.val_lt (i - 1)
  rw [sub_add_cancel] at h
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    split at h <;> omega
  · rw [if_neg hi]
    split at h <;> omega

theorem last_val {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (-1 : ZMod m).val = m - 1 := by
  have h := pred_val hm (0 : ZMod m)
  simpa [ZMod.val_zero] using h

theorem left_val {a b : ℕ} [NeZero a] (i : ZMod a) : (left b i).val = i.val := by
  rw [left, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)

theorem right_val {a b : ℕ} [NeZero b] (i : ZMod b) :
    (right a i).val = a + i.val := by
  rw [right, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)

theorem position_cases {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (i : ZMod (a + b)) :
    (∃ x : ZMod a, i = left b x) ∨ ∃ y : ZMod b, i = right a y := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero (a + b) := ⟨by omega⟩
  have hi := ZMod.val_lt i
  by_cases hx : i.val < a
  · left
    refine ⟨(i.val : ZMod a), ZMod.val_injective _ ?_⟩
    rw [left_val, ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  · right
    refine ⟨((i.val - a : ℕ) : ZMod b), ZMod.val_injective _ ?_⟩
    rw [right_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val - a < b)]
    omega

theorem in_left {a b : ℕ} [NeZero a] (A : ZMod a → Fin 3) (B : ZMod b → Fin 3)
    (i : ZMod a) : splice A B (left b i) = A i := by
  rw [splice, left_val, if_pos (ZMod.val_lt i), ZMod.natCast_zmod_val]

theorem in_right {a b : ℕ} [NeZero b] (A : ZMod a → Fin 3) (B : ZMod b → Fin 3)
    (i : ZMod b) :
    splice A B (right a i) = rename (A 0) (A (-1)) (B 0) (B (-1)) (B i) := by
  rw [splice, right_val, if_neg (by omega : ¬ a + i.val < a)]
  have hh : a + i.val - a = i.val := by omega
  rw [hh, ZMod.natCast_zmod_val]

theorem endpoints_ne {m : ℕ} (c : ZMod m → Fin 3) (hc : ∀ i, c i ≠ c (i + 1)) :
    c 0 ≠ c (-1) := by
  have h := hc (-1)
  rw [neg_add_cancel] at h
  exact Ne.symm h

theorem left_neighbours {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (A : ZMod a → Fin 3) (B : ZMod b → Fin 3) (he : B 0 ≠ B (-1)) (i : ZMod a) :
    splice A B (left b i - 1) = A (i - 1) ∧ splice A B (left b i + 1) = A (i + 1) := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero (a + b) := ⟨by omega⟩
  have hab : 3 ≤ a + b := by omega
  have hi := ZMod.val_lt i
  constructor
  · by_cases hz : i.val = 0
    · have hpos : left b i - 1 = right a (-1 : ZMod b) := by
        apply ZMod.val_injective _
        rw [pred_val hab, left_val, if_pos hz, right_val, last_val hb]
        omega
      have hlocal : i - 1 = (-1 : ZMod a) := by
        apply ZMod.val_injective _
        rw [pred_val ha, if_pos hz, last_val ha]
      rw [hpos, in_right, hlocal]
      simp [rename, Ne.symm he]
    · have hpos : left b i - 1 = left b (i - 1) := by
        apply ZMod.val_injective _
        rw [pred_val hab, left_val, if_neg hz, left_val, pred_val ha, if_neg hz]
      rw [hpos, in_left]
  · have hwide : i.val + 1 < a + b := by omega
    by_cases hz : i.val + 1 < a
    · have hpos : left b i + 1 = left b (i + 1) := by
        apply ZMod.val_injective _
        rw [succ_val hab, left_val, if_pos hwide, left_val, succ_val ha, if_pos hz]
      rw [hpos, in_left]
    · have hpos : left b i + 1 = right a (0 : ZMod b) := by
        apply ZMod.val_injective _
        rw [succ_val hab, left_val, if_pos hwide, right_val, ZMod.val_zero]
        omega
      have hlocal : i + 1 = (0 : ZMod a) := by
        apply ZMod.val_injective _
        rw [succ_val ha, if_neg hz, ZMod.val_zero]
      rw [hpos, in_right, hlocal]
      simp [rename]

theorem right_neighbours {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (A : ZMod a → Fin 3) (B : ZMod b → Fin 3) (he : B 0 ≠ B (-1)) (i : ZMod b) :
    let f := rename (A 0) (A (-1)) (B 0) (B (-1))
    splice A B (right a i - 1) = f (B (i - 1)) ∧ splice A B (right a i + 1) = f (B (i + 1)) := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero (a + b) := ⟨by omega⟩
  have hab : 3 ≤ a + b := by omega
  have hi := ZMod.val_lt i
  have hn : a + i.val ≠ 0 := by omega
  constructor
  · by_cases hz : i.val = 0
    · have hpos : right a i - 1 = left b (-1 : ZMod a) := by
        apply ZMod.val_injective _
        rw [pred_val hab, right_val, if_neg hn, left_val, last_val ha, hz, Nat.add_zero]
      have hlocal : i - 1 = (-1 : ZMod b) := by
        apply ZMod.val_injective _
        rw [pred_val hb, if_pos hz, last_val hb]
      rw [hpos, in_left, hlocal]
      simp [rename, Ne.symm he]
    · have hpos : right a i - 1 = right a (i - 1) := by
        apply ZMod.val_injective _
        rw [pred_val hab, right_val, if_neg hn, right_val, pred_val hb, if_neg hz]
        omega
      rw [hpos, in_right]
  · by_cases hz : i.val + 1 < b
    · have hw : a + i.val + 1 < a + b := by omega
      have hpos : right a i + 1 = right a (i + 1) := by
        apply ZMod.val_injective _
        rw [succ_val hab, right_val, if_pos hw, right_val, succ_val hb, if_pos hz]
        omega
      rw [hpos, in_right]
    · have hw : ¬ a + i.val + 1 < a + b := by omega
      have hpos : right a i + 1 = left b (0 : ZMod a) := by
        apply ZMod.val_injective _
        rw [succ_val hab, right_val, if_neg hw, left_val, ZMod.val_zero]
      have hlocal : i + 1 = (0 : ZMod b) := by
        apply ZMod.val_injective _
        rw [succ_val hb, if_neg hz, ZMod.val_zero]
      rw [hpos, in_left, hlocal]
      simp [rename]

theorem splice_geometry {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (A : ZMod a → Fin 3) (B : ZMod b → Fin 3)
    (hA : ∀ i, A i ≠ A (i + 1)) (hB : ∀ i, B i ≠ B (i + 1)) :
    (∀ i, splice A B i ≠ splice A B (i + 1)) ∧
    (∀ x, sign (splice A B) (left b x) = sign A x) ∧
    (∀ y, sign (splice A B) (right a y) = sign B y) := by
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  have ea := endpoints_ne A hA
  have eb := endpoints_ne B hB
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases position_cases ha hb i with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [in_left, (left_neighbours ha hb A B eb x).2]
      exact hA x
    · rw [in_right, (right_neighbours ha hb A B eb y).2]
      intro h
      exact hB y ((rename_eq _ _ _ _ ea eb _ _).1 h)
  · intro x
    obtain ⟨h₁, h₂⟩ := left_neighbours ha hb A B eb x
    unfold sign
    rw [h₁, h₂]
  · intro y
    obtain ⟨h₁, h₂⟩ := right_neighbours ha hb A B eb y
    unfold sign
    rw [h₁, h₂]
    have he := rename_eq _ _ _ _ ea eb (B (y - 1)) (B (y + 1))
    by_cases h : B (y - 1) = B (y + 1)
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (he.mp hh)), if_neg h]

end PEqualNP.Outside.L_lib_7378_aux


namespace PEqualNP.Outside.L_lib_7378_aux

def Balanced (m : ℕ) : Prop :=
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)


def score {m : ℕ} (colors : ZMod m → Fin 3) (i : ZMod m) : ℤ :=
  if colors (i - 1) = colors (i + 1) then 1 else -1

def joinedScore {n k a b : ℕ} (left : Fin n → ZMod a → Fin 3)
    (right : Fin k → ZMod b → Fin 3) (p : Fin n × Fin k) : ZMod a ⊕ ZMod b → ℤ
  | .inl i => score (left p.1) i
  | .inr j => score (right p.2) j

theorem fromSplice {n k a b m : ℕ} (hn : 0 < n) (hk : 0 < k)
    (left : Fin n → ZMod a → Fin 3) (right : Fin k → ZMod b → Fin 3)
    (leftMean : ∀ i, ∑ x : Fin n, score (left x) i = 0)
    (rightMean : ∀ j, ∑ y : Fin k, score (right y) j = 0)
    (leftCov : ∀ i j, i ≠ j → (∑ x : Fin n, score (left x) i * score (left x) j) = 0)
    (rightCov : ∀ i j, i ≠ j → (∑ y : Fin k, score (right y) i * score (right y) j) = 0)
    (place : ZMod m → ZMod a ⊕ ZMod b) (place_inj : Function.Injective place)
    (colors : Fin n × Fin k → ZMod m → Fin 3)
    (proper : ∀ p i, colors p i ≠ colors p (i + 1))
    (spliceScore : ∀ p i, score (colors p) i = joinedScore left right p (place i)) :
    Balanced m := by
  let e : Fin (n * k) ≃ Fin n × Fin k := finProdFinEquiv.symm
  refine ⟨n * k, fun p => colors (e p), Nat.mul_pos hn hk, fun p => proper (e p), ?_, ?_⟩
  · intro i
    change (∑ p : Fin (n * k), score (colors (e p)) i) = 0
    simp only [spliceScore]
    suffices h : (∑ p : Fin n × Fin k, joinedScore left right p (place i)) = 0 from
      (Equiv.sum_comp e (fun p => joinedScore left right p (place i))).trans h
    cases hi : place i with
    | inl x =>
        rw [Fintype.sum_prod_type_right]
        simp only [joinedScore, leftMean, Finset.sum_const_zero]
    | inr y =>
        rw [Fintype.sum_prod_type]
        simp only [joinedScore, rightMean, Finset.sum_const_zero]
  · intro i j hij
    change (∑ p : Fin (n * k), score (colors (e p)) i * score (colors (e p)) j) = 0
    simp only [spliceScore]
    suffices h : (∑ p : Fin n × Fin k,
        joinedScore left right p (place i) * joinedScore left right p (place j)) = 0 from
      (Equiv.sum_comp e (fun p =>
        joinedScore left right p (place i) * joinedScore left right p (place j))).trans h
    have hdiff : place i ≠ place j := fun h => hij (place_inj h)
    cases hi : place i with
    | inl x =>
        cases hj : place j with
        | inl y =>
            have hxy : x ≠ y := by simpa [hi, hj] using hdiff
            rw [Fintype.sum_prod_type_right]
            simp only [joinedScore, leftCov x y hxy, Finset.sum_const_zero]
        | inr y =>
            rw [Fintype.sum_prod_type]
            simp only [joinedScore, ← Finset.mul_sum, rightMean, mul_zero, Finset.sum_const_zero]
    | inr x =>
        cases hj : place j with
        | inl y =>
            rw [Fintype.sum_prod_type]
            simp only [joinedScore, ← Finset.sum_mul, rightMean, zero_mul, Finset.sum_const_zero]
        | inr y =>
            have hxy : x ≠ y := by simpa [hi, hj] using hdiff
            rw [Fintype.sum_prod_type]
            simp only [joinedScore, rightCov x y hxy, Finset.sum_const_zero]


theorem glue {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hleft : Balanced a) (hright : Balanced b) : Balanced (a + b) := by
  obtain ⟨n, famA, hn, properA, meanA, covA⟩ := hleft
  obtain ⟨k, famB, hk, properB, meanB, covB⟩ := hright
  let project : ZMod a ⊕ ZMod b → ZMod (a + b) := Sum.elim (left b) (right a)
  have surjective : Function.Surjective project := by
    intro i
    rcases position_cases ha hb i with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨.inl x, hx.symm⟩
    · exact ⟨.inr y, hy.symm⟩
  let place (i : ZMod (a + b)) := Classical.choose (surjective i)
  have hplace (i : ZMod (a + b)) : project (place i) = i := Classical.choose_spec (surjective i)
  have place_inj : Function.Injective place := by
    intro i j h
    rw [← hplace i, ← hplace j, h]
  let colors (p : Fin n × Fin k) := splice (famA p.1) (famB p.2)
  have geo (p : Fin n × Fin k) :=
    splice_geometry ha hb (famA p.1) (famB p.2) (properA p.1) (properB p.2)
  refine fromSplice hn hk famA famB meanA meanB covA covB place place_inj colors
    (fun p => (geo p).1) ?_
  intro p i
  have hp := hplace i
  cases h : place i with
  | inl x =>
      rw [h] at hp
      change left b x = i at hp
      rw [← hp]
      exact (geo p).2.1 x
  | inr y =>
      rw [h] at hp
      change right a y = i at hp
      rw [← hp]
      exact (geo p).2.2 y


end PEqualNP.Outside.L_lib_7378_aux

theorem PEqualNP.Outside.L_lib_7378 :
    let balanced := fun (m : ℕ) =>
      ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
        0 < n ∧
        (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
        (∀ i : ZMod m,
          (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
        (∀ i j : ZMod m, i ≠ j →
          (Finset.univ : Finset (Fin n)).sum (fun k =>
            (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
            (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
    ∀ (a b : ℕ), 3 ≤ a → 3 ≤ b → balanced a → balanced b → balanced (a + b) := by
  exact fun a b ha hb hleft hright => PEqualNP.Outside.L_lib_7378_aux.glue ha hb hleft hright
