import Mathlib
import PEqualNP.Defs

/- The upper bound is a factored circuit verified on all 128 assignments.
   The six-input lower bound is foudress's L-meta-76578, PR #77796.
   The dual circuit construction follows ekrenzin's L-meta-75801, PR #77938.
   The restriction and relabeling arguments follow jorenham's L-meta-7280,
   PR #11994, which credits sanchan's L-meta-927, PR #1992.
   These sources are distributed by open-goat/pequalnp-proofs under Apache-2.0. -/

namespace PEqualNP.Outside.L_meta_114785
namespace Archive_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12297829382473034410 64) 12297829382473034410) 128) (Nat.lor (Nat.shiftLeft 12297829382473034410 64) 12297829382473034410)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757395258967641292 64) 14757395258967641292) 128) (Nat.lor (Nat.shiftLeft 14757395258967641292 64) 14757395258967641292)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17361641481138401520 64) 17361641481138401520) 128) (Nat.lor (Nat.shiftLeft 17361641481138401520 64) 17361641481138401520)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374966859414961920 64) 18374966859414961920) 128) (Nat.lor (Nat.shiftLeft 18374966859414961920 64) 18374966859414961920)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446462603027742720 64) 18446462603027742720) 128) (Nat.lor (Nat.shiftLeft 18446462603027742720 64) 18446462603027742720)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744069414584320 64) 18446744069414584320) 128) (Nat.lor (Nat.shiftLeft 18446744069414584320 64) 18446744069414584320)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709551615 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446744073709551615 64) 0)),
   (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709551615 64) 18446744073709551615) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16782911267981025504 64) 16782911267981025504) 128) (Nat.lor (Nat.shiftLeft 16782911267981025504 64) 16782911267981025504))
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16782920098299044064 64) 16782920098299044064) 128) (Nat.lor (Nat.shiftLeft 16782920098299044064 64) 16782920098299044064))
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16927037451206716128 64) 16927037451206716128) 128) (Nat.lor (Nat.shiftLeft 16927037451206716128 64) 16927037451206716128))
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16782920098433786080 64) 16782920098433786080) 128) (Nat.lor (Nat.shiftLeft 16782920098433786080 64) 16782920098433786080))
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17188175481812855296 64) 17188175481812855296) 128) (Nat.lor (Nat.shiftLeft 17188175481812855296 64) 17188175481812855296))
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16927037485565930208 64) 16927037485565930208) 128) (Nat.lor (Nat.shiftLeft 16927037485565930208 64) 16927037485565930208))
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17215267861718166240 64) 17215267861718166240) 128) (Nat.lor (Nat.shiftLeft 17215267861718166240 64) 17215267861718166240))
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 5), (2, 6), (3, 7), (3, 19), (4, 5), (4, 6), (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 17, 17, 18, 18, 20, 20]
def r2sG : List Nat := [5, 6, 7, 19, 5, 6, 19, 21, 19, 22, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22063550236165, 22003403916550]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16711680 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15728880 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 13369548) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 11141290)))
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4032 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3120 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 782) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 205)))
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4040 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3767 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 2926) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1501)))
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2459565876494606882 64) 2459565876494606882) 128) (Nat.lor (Nat.shiftLeft 2459565876494606882 64) 2459565876494606882)), 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

def isoMv_39 : List (Nat × Nat) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760) 128) (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760)), 16)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_23

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (3, 19), (3, 35), (8, 9), (10, 11), (17, 19), (17, 25), (18, 19), (24, 25), (26, 27), (26, 58), (33, 35), (33, 41), (34, 35), (40, 41), (42, 43), (42, 58), (49, 51), (49, 57), (50, 51), (50, 58), (56, 57), (56, 58)]
def r1sG : List Nat := [1, 3, 3, 3, 8, 10, 17, 17, 18, 24, 26, 26, 33, 33, 34, 40, 42, 42, 49, 49, 50, 50, 56, 56]
def r2sG : List Nat := [9, 11, 19, 35, 9, 11, 19, 25, 19, 25, 27, 58, 35, 41, 35, 41, 43, 58, 51, 57, 51, 58, 57, 58]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [53988581577481]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1085102592318504960 64) 0) 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 1085086035472220160)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 1080880403494997760))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 868082074056920076)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 723401728380766730))))
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16773120 64) 0) 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 16519104)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 12815920))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 3362094)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 798927))))
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16775176 64) 0) 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 16650180)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 15445683))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 12017006)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 6158335))))
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760) 128) (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760)), 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

def isoMv_47 : List (Nat × Nat) := [((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760) 128) (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760)), 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (2, 6), (3, 7), (3, 11), (3, 19), (3, 35), (4, 5), (4, 6), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14), (17, 19), (17, 21), (17, 25), (18, 19), (18, 22), (20, 21), (20, 22), (24, 25), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (33, 35), (33, 37), (33, 41), (34, 35), (34, 38), (36, 37), (36, 38), (40, 41), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54), (50, 58), (52, 53), (52, 54), (56, 57), (56, 58), (60, 61), (60, 62)]
def r1sG : List Nat := [1, 1, 2, 3, 3, 3, 3, 4, 4, 8, 10, 10, 12, 12, 17, 17, 17, 18, 18, 20, 20, 24, 26, 26, 26, 28, 28, 33, 33, 33, 34, 34, 36, 36, 40, 42, 42, 42, 44, 44, 49, 49, 49, 50, 50, 50, 52, 52, 56, 56, 60, 60]
def r2sG : List Nat := [5, 9, 6, 7, 11, 19, 35, 5, 6, 9, 11, 14, 13, 14, 19, 21, 25, 19, 22, 21, 22, 25, 27, 30, 58, 29, 30, 35, 37, 41, 35, 38, 37, 38, 41, 43, 46, 58, 45, 46, 51, 53, 57, 51, 54, 58, 53, 54, 57, 58, 61, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [46291210146618, 54134610469641, 53988745938195, 3479766176521, 3557057299718, 3419230766597, 3479363523363, 3410912486163, 55234102757690, 55156021594938, 48559723713286, 54057465414947, 57385495169285, 53988581577481, 13207462089477, 3479363520803]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 63
  | 6 => 538
  | 7 => 439
  | 8 => 36
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16829244898267279332 64) 12722725763228544623) 64) 1670374586093604874)
  | 5, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4284621774 64) 18149309857371263024) 128) (Nat.lor (Nat.shiftLeft 17798051621693446940 64) 15185658117520258998)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14783295505175977120 64) 13071015945084100637) 128) (Nat.lor (Nat.shiftLeft 12331778465907334102 64) 11247143565438037842))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11222268828544025252 64) 11041331996737652077) 128) (Nat.lor (Nat.shiftLeft 10322662347311168734 64) 10054673834131358221)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9722043752482521995 64) 9204047134205375575) 128) (Nat.lor (Nat.shiftLeft 7976196948496311007 64) 7734066414776046514)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7457664227983136943 64) 6475956109854729524) 128) (Nat.lor (Nat.shiftLeft 5471796282044347455 64) 5327638157169421844)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5277604833281081279 64) 5006458054563936648) 128) (Nat.lor (Nat.shiftLeft 4354344154646203137 64) 3985605518450445740))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3642747994313183037 64) 3298976788973290387) 128) (Nat.lor (Nat.shiftLeft 2998232321154760694 64) 2908801202096926328)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2586358774277076104 64) 2276567773855856327) 128) (Nat.lor (Nat.shiftLeft 946102190813197790 64) 526731430546889539)))))
  | 6, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 983384375269918010 64) 959426635368572986) 128) (Nat.lor (Nat.shiftLeft 926876521335097443 64) 898101971314763578)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 857967975816029809 64) 766089185001141397) 128) (Nat.lor (Nat.shiftLeft 722678498837573459 64) 704829078605572441))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 684338601382225363 64) 682061529978249891) 128) (Nat.lor (Nat.shiftLeft 670262808132915665 64) 623489970020408139)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 532609540057644230 64) 507620496904122285) 128) (Nat.lor (Nat.shiftLeft 474934352668598151 64) 432090975842947000)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 413852680683851055 64) 392703278164781612) 128) (Nat.lor (Nat.shiftLeft 317239955437052213 64) 287685795838212011)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 251230959527279594 64) 230670590303653703) 128) (Nat.lor (Nat.shiftLeft 212484685156018149 64) 209261187644471501))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 193772835489661742 64) 174212291699454137) 128) (Nat.lor (Nat.shiftLeft 154420103140981589 64) 101391155536100752)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 66069391734846023 64) 57512116072361503) 128) (Nat.lor (Nat.shiftLeft 35663243764080939 64) 5790376125269019)))))
  | 6, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2418578939151106468 64) 2389948412274777367) 128) (Nat.lor (Nat.shiftLeft 2383496104378197115 64) 2311675386355727595)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2239781984607017231 64) 2208988606686769002) 128) (Nat.lor (Nat.shiftLeft 2157224973622286324 64) 2084795890674738403))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2074725631177901920 64) 2049845555639036453) 128) (Nat.lor (Nat.shiftLeft 1992487998256299551 64) 1940232862030976053)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1914372271223907385 64) 1877159222868496639) 128) (Nat.lor (Nat.shiftLeft 1851590758565010800 64) 1843893782015213460)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1754962807642922551 64) 1694430346020053660) 128) (Nat.lor (Nat.shiftLeft 1654182108690440009 64) 1571074890931317915)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1544352059680846735 64) 1481661849428182054) 128) (Nat.lor (Nat.shiftLeft 1428970675209015351 64) 1299708274307244879))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1275631280347858665 64) 1258091149304696168) 128) (Nat.lor (Nat.shiftLeft 1230524352680361581 64) 1193032986145979136)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1168271267020568248 64) 1151363033039362054) 128) (Nat.lor (Nat.shiftLeft 1093831276077299520 64) 1060831272811609069)))))
  | 6, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4038197513278174515 64) 3886695153217150832) 128) (Nat.lor (Nat.shiftLeft 3867270463538767404 64) 3855698284041608675)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3800355165109212915 64) 3757219769163187549) 128) (Nat.lor (Nat.shiftLeft 3745114373770353474 64) 3730191600093982594))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3724746148482315764 64) 3645691043397870592) 128) (Nat.lor (Nat.shiftLeft 3632321716434274857 64) 3575275539891156411)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3498044889648783443 64) 3404865243438283243) 128) (Nat.lor (Nat.shiftLeft 3393142370716456955 64) 3365395331497230738)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3359430133011109552 64) 3278247335479878041) 128) (Nat.lor (Nat.shiftLeft 3241831634912006738 64) 3177010214624429273)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2993954928881388448 64) 2983463852765833182) 128) (Nat.lor (Nat.shiftLeft 2864165131744153311 64) 2856040470947364093))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2800844841201704453 64) 2754930708786281048) 128) (Nat.lor (Nat.shiftLeft 2717101848006678069 64) 2599054555883727367)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2533851076808831148 64) 2475421555722438683) 128) (Nat.lor (Nat.shiftLeft 2460442367647550688 64) 2445548688074801217)))))
  | 6, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5650500306378070953 64) 5538429598713367221) 128) (Nat.lor (Nat.shiftLeft 5469609005546575896 64) 5449493238441337018)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5405439642915394707 64) 5383024088325534489) 128) (Nat.lor (Nat.shiftLeft 5290316549214913891 64) 5280247707050823059))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5229949272018917358 64) 5165862119369435558) 128) (Nat.lor (Nat.shiftLeft 5162103211227739933 64) 5070487813570837656)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5027250205981382767 64) 4931891379269066596) 128) (Nat.lor (Nat.shiftLeft 4908485615682993091 64) 4886352966295192806)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4826731166568009137 64) 4718338540037017883) 128) (Nat.lor (Nat.shiftLeft 4635190060526408422 64) 4560783437179367894)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503940820620070441 64) 4490649833864354087) 128) (Nat.lor (Nat.shiftLeft 4439754076251490785 64) 4372975997740999373))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4308902017747222879 64) 4306227000436740236) 128) (Nat.lor (Nat.shiftLeft 4221293742973108035 64) 4212497890460064932)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4170157772138533211 64) 4144108340215783079) 128) (Nat.lor (Nat.shiftLeft 4127495080282912968 64) 4059039885767348266)))))
  | 6, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7677860844955563323 64) 7650500782286651976) 128) (Nat.lor (Nat.shiftLeft 7589141384823495286 64) 7527850504989250127)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7470360718429583381 64) 7345456171739424741) 128) (Nat.lor (Nat.shiftLeft 7299671408033860222 64) 7244108803387928389))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7210951947917775596 64) 7171826797287522805) 128) (Nat.lor (Nat.shiftLeft 7112612087461361336 64) 7045273361088313148)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6996060912839682962 64) 6971714847766181144) 128) (Nat.lor (Nat.shiftLeft 6943699132568118342 64) 6910254114856965329)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6862441362086092650 64) 6831179579322100238) 128) (Nat.lor (Nat.shiftLeft 6742273399789435372 64) 6640371018592044064)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6624540761260693426 64) 6478666947265484665) 128) (Nat.lor (Nat.shiftLeft 6389151191615490620 64) 6370324649145886105))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6349452838942524863 64) 6158537071540061995) 128) (Nat.lor (Nat.shiftLeft 6113606108676185142 64) 6032465135530326269)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5934449476398900141 64) 5842581650629506802) 128) (Nat.lor (Nat.shiftLeft 5831530583811195509 64) 5745369957810073187)))))
  | 6, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10008183291392990648 64) 9946855255795422971) 128) (Nat.lor (Nat.shiftLeft 9871044126591857262 64) 9765735531382480504)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9681963113381444468 64) 9617393597246393297) 128) (Nat.lor (Nat.shiftLeft 9537783887312079676 64) 9476147133758845028))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9407665606791469348 64) 9385033289495978269) 128) (Nat.lor (Nat.shiftLeft 9339140752179143724 64) 9259926827762347131)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9138800542325728254 64) 9031857089291090003) 128) (Nat.lor (Nat.shiftLeft 8994971012496387095 64) 8972799592444579706)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8962171863362825015 64) 8908227220119928561) 128) (Nat.lor (Nat.shiftLeft 8752445805638283311 64) 8681849445365794354)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8486424159848141686 64) 8425439317907714922) 128) (Nat.lor (Nat.shiftLeft 8393097179077090703 64) 8373448811798594302))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8355585935430034165 64) 8314022695082329138) 128) (Nat.lor (Nat.shiftLeft 8239682811235946075 64) 8178942473199773543)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8058563086827259120 64) 7927160812961235992) 128) (Nat.lor (Nat.shiftLeft 7916892465265222290 64) 7702222522230909732)))))
  | 6, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12490129250325855126 64) 12205493843353000805) 128) (Nat.lor (Nat.shiftLeft 12176666941976991463 64) 12148651226767972449)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12067124552688947021 64) 12039494525547894775) 128) (Nat.lor (Nat.shiftLeft 11950937406575907541 64) 11715826533072251074))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11645432994038759085 64) 11572712261329485144) 128) (Nat.lor (Nat.shiftLeft 11486372273215719225 64) 11446663316287320963)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11397975519763993067 64) 11359530485790296581) 128) (Nat.lor (Nat.shiftLeft 11213960691053653335 64) 11198646409632068184)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11174579650572186565 64) 11117916585113764618) 128) (Nat.lor (Nat.shiftLeft 11102781910626848721 64) 11047533744831415230)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11003957071052618074 64) 10796390213657558743) 128) (Nat.lor (Nat.shiftLeft 10766517346012123139 64) 10590687599674984059))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10469494497430176030 64) 10460089047325882241) 128) (Nat.lor (Nat.shiftLeft 10412831431951803917 64) 10339450743167822984)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10313655302729465210 64) 10272438193792411127) 128) (Nat.lor (Nat.shiftLeft 10152992297102050428 64) 10039708999893703792)))))
  | 6, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16860692567357094406 64) 16544846612282252805) 128) (Nat.lor (Nat.shiftLeft 16395240536127928236 64) 16349913207891131319)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16190656645165415763 64) 16070149724066534893) 128) (Nat.lor (Nat.shiftLeft 16018159217946397519 64) 15872521485301001489))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15291637539431448186 64) 15167522566584712951) 128) (Nat.lor (Nat.shiftLeft 14946012282529548958 64) 14663870031083485820)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14616425253877859634 64) 14317152009968838222) 128) (Nat.lor (Nat.shiftLeft 14167954982213873126 64) 14132034800613508086)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13973098496404804468 64) 13926130585168706188) 128) (Nat.lor (Nat.shiftLeft 13867321723988315271 64) 13787159603936227394)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13616767440849996619 64) 13598049273264241834) 128) (Nat.lor (Nat.shiftLeft 13390080363991861049 64) 13253506915109557514))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13132170485502485276 64) 13121373307049603975) 128) (Nat.lor (Nat.shiftLeft 12881752095126026718 64) 12851879227450671167)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12698632917420454964 64) 12615057625532340287) 128) (Nat.lor (Nat.shiftLeft 12588118057340766200 64) 12540901531930908435)))))
  | 6, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18434001979478098262 64) 18411921732990330126) 128) (Nat.lor (Nat.shiftLeft 18334065387624352115 64) 18279825379478916815)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18155511605538484734 64) 18124337397156282336) 64) 18055812542563178997)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17777322168598375753 64) 17539567558035462531) 64) 17401097988472316800) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17246227858631104302 64) 17049542309496388036) 64) 16978037168474464256)))
  | 7, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1556933367509229306 64) 1526785729328471015) 128) (Nat.lor (Nat.shiftLeft 1476890643274654074 64) 1460386810528373022)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1450035784724392727 64) 1445053163096508979) 128) (Nat.lor (Nat.shiftLeft 1419892420037992701 64) 1380364156672250217))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1294018147015851097 64) 1230524352673136290) 128) (Nat.lor (Nat.shiftLeft 1185461040404890322 64) 1113545734316503995)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1066647251239876416 64) 1036610436101841487) 128) (Nat.lor (Nat.shiftLeft 1000353404510711395 64) 964021541706711235)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 950725882011566093 64) 831969022653066537) 128) (Nat.lor (Nat.shiftLeft 788838084875727841 64) 741431515761800341)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 708923801643569807 64) 701904128567905128) 128) (Nat.lor (Nat.shiftLeft 687431703680890496 64) 576785628058421495))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 504518027280334708 64) 399849188919397878) 128) (Nat.lor (Nat.shiftLeft 372549281558147777 64) 311254811116059626)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 214974224291848646 64) 195092429821249387) 128) (Nat.lor (Nat.shiftLeft 126328590353083375 64) 68238775409395751)))))
  | 7, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3379380028480848274 64) 3291479008729735505) 128) (Nat.lor (Nat.shiftLeft 3239316987400894494 64) 3226565250968817822)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3168518420049393992 64) 3085715285978814929) 128) (Nat.lor (Nat.shiftLeft 3074076491537816853 64) 2950501439063309492))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2889186275468766320 64) 2824784091260865542) 128) (Nat.lor (Nat.shiftLeft 2730315821698111758 64) 2606023840403969438)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2528207047400534928 64) 2499263060918806477) 128) (Nat.lor (Nat.shiftLeft 2446594654330491060 64) 2337550726076169687)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2276467129947528273 64) 2124977573183881198) 128) (Nat.lor (Nat.shiftLeft 2085493784205632739 64) 2074386689538354938)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2022504111655806181 64) 1989191232904164239) 128) (Nat.lor (Nat.shiftLeft 1943165560189965365 64) 1886720206617834801))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1851590758565502568 64) 1833672185066628799) 128) (Nat.lor (Nat.shiftLeft 1823121894245406894 64) 1781609197080823486)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1751180985859579447 64) 1693397462220595184) 128) (Nat.lor (Nat.shiftLeft 1652016551825167580 64) 1622168483323767894)))))
  | 7, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5572644510781828342 64) 5516206905339453683) 128) (Nat.lor (Nat.shiftLeft 5498445428861366564 64) 5419735394298181597)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5273241537352709865 64) 5234043995056436593) 128) (Nat.lor (Nat.shiftLeft 5188173082904269672 64) 5165862119365842150))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5120255991944271834 64) 5101905821450944692) 128) (Nat.lor (Nat.shiftLeft 4939138457982791670 64) 4886352966297309985)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4821806715998046718 64) 4698176486078227816) 128) (Nat.lor (Nat.shiftLeft 4612937873616314159 64) 4535908983760062325)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4490649833856393151 64) 4430167893925238647) 128) (Nat.lor (Nat.shiftLeft 4369790751205019793 64) 4339586556895185806)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4297651617199302137 64) 4269526500587134234) 128) (Nat.lor (Nat.shiftLeft 4190909233026267336 64) 4066124245328613225))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3976074599478705957 64) 3857714629446279711) 128) (Nat.lor (Nat.shiftLeft 3810005260840047331 64) 3581220955745095114)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3516618900936728991 64) 3512629301519415835) 128) (Nat.lor (Nat.shiftLeft 3500036753747610780 64) 3406775786623666233)))))
  | 7, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8584868503977362112 64) 8551156665709051317) 128) (Nat.lor (Nat.shiftLeft 8476679428785515321 64) 8311172305673894980)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8206679067060921913 64) 8186504377296572486) 128) (Nat.lor (Nat.shiftLeft 8095977186900925299 64) 7932541359003241692))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7809881989272577948 64) 7764042473314926338) 128) (Nat.lor (Nat.shiftLeft 7698132214409217413 64) 7606666397593623464)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7569158138951681294 64) 7521048719901349081) 128) (Nat.lor (Nat.shiftLeft 7485948786861030072 64) 7465597226054757632)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7426592270101528261 64) 7370754650082581096) 128) (Nat.lor (Nat.shiftLeft 7227456205864059486 64) 7194510778725605367)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6971714847768207403 64) 6923145699716900737) 128) (Nat.lor (Nat.shiftLeft 6832712015051989599 64) 6563820673981961905))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6477533200418890568 64) 6228829000246392874) 128) (Nat.lor (Nat.shiftLeft 6196325804425508874 64) 6021796952159363918)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5972057034683725076 64) 5887457234176468537) 128) (Nat.lor (Nat.shiftLeft 5809516677372940410 64) 5702410419320944037)))))
  | 7, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10969068287205576818 64) 10917983121529823176) 128) (Nat.lor (Nat.shiftLeft 10818239085961721883 64) 10796390213655130340)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10766517346015407056 64) 10730425692139080018) 128) (Nat.lor (Nat.shiftLeft 10698241023971366207 64) 10568036513395039875))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10539116059043817659 64) 10469494497424098210) 128) (Nat.lor (Nat.shiftLeft 10389060024928094134 64) 10343472769584943274)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10292040948525134571 64) 10197316170628747121) 128) (Nat.lor (Nat.shiftLeft 10091305060506696844 64) 10031246831985480488)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9898306843847614128 64) 9756387582308700079) 128) (Nat.lor (Nat.shiftLeft 9663137661840510129 64) 9628017357775386487)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9582758207862038165 64) 9511954151562746493) 128) (Nat.lor (Nat.shiftLeft 9416442810544890102 64) 9309137566645679091))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9273339490963289881 64) 9214339572441111037) 128) (Nat.lor (Nat.shiftLeft 9067925236804006971 64) 8951557392852357040)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8846161519603793649 64) 8744571249388484002) 128) (Nat.lor (Nat.shiftLeft 8651444860765327746 64) 8625058527309347660)))))
  | 7, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13856042298051686878 64) 13796196532969177634) 128) (Nat.lor (Nat.shiftLeft 13744190822670573336 64) 13718543412553144073)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13585511061152142384 64) 13550917929960218514) 128) (Nat.lor (Nat.shiftLeft 13422874479414706733 64) 13220681704131908874))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13105752502435238763 64) 13087952560181292359) 128) (Nat.lor (Nat.shiftLeft 12753566090315311379 64) 12731799260475628639)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12625155566091410378 64) 12542665337561445368) 128) (Nat.lor (Nat.shiftLeft 12523682170515044082 64) 12468345571345559979)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12455157315910342535 64) 12369018040215480480) 128) (Nat.lor (Nat.shiftLeft 12293741282272717451 64) 12221926091875642765)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12176666941972845099 64) 12127604302174640225) 128) (Nat.lor (Nat.shiftLeft 12069005744050965302 64) 11956812745751120965))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11793886081935251301 64) 11650021028411270148) 128) (Nat.lor (Nat.shiftLeft 11442788499867457819 64) 11304747945999908284)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11255028614292997400 64) 11190459098155193596) 128) (Nat.lor (Nat.shiftLeft 11144081242414230182 64) 11084578314500851680)))))
  | 7, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4289984115 64) 18379809452216505246) 128) (Nat.lor (Nat.shiftLeft 18212156000763490742 64) 18029489877689422233)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17732441817634925018 64) 17234883316714878851) 64) 17126322610924177089)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17000326747373399793 64) 16912213096697523047) 128) (Nat.lor (Nat.shiftLeft 16887660881782235076 64) 16732784004573710930)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16574650704635444317 64) 16445006231984440633) 64) 16318240577175985117))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16248129470828178415 64) 15793003228209511784) 128) (Nat.lor (Nat.shiftLeft 15445981501401286239 64) 15419150166358918815)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15264667790494647683 64) 15093156706816398030) 64) 15064913878045178391)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14839221184898455501 64) 14661684403824490835) 128) (Nat.lor (Nat.shiftLeft 14583465382826100735 64) 14423427037243948517)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14232878695718211604 64) 14163550308566657456) 64) 13914846108349145233))))
  | 8, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17955237748584892897 64) 16912213096326137503) 64) 14306475661788266866) 128) (Nat.lor (Nat.shiftLeft 13846442255810391636 64) 13555012652971303224)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13207321624142458127 64) 12698774771402491440) 128) (Nat.lor (Nat.shiftLeft 11592695992334882204 64) 10374440823827424686))) 576) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9440305502636200322 64) 7606666397479378935) 64) 6477533200258237470) 128) (Nat.lor (Nat.shiftLeft 5195734986961956598 64) 4939138457889065264)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4490649833845574887 64) 4297651616807023840) 128) (Nat.lor (Nat.shiftLeft 1831037325708560401 64) 1703633481671556125))))
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18229723554993205488 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18229710309516177648 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757395258765525184 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12297829382473034410 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18442521884633399280) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 16927600444109941482) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 14757395255531667456 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 14757170082422194176))))
  | 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13889313184910721216 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757382013288497344 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17940362863843014904 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744069414584320 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446462603027742720) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17213020425657839328) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 14468034567615334600 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18374966859414961920))))
  | 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446727516610621680 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757395258967641292 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 252645135 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 71777214294589695 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14757226376558555955) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14106333703424951235) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17361641481138401520 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 6148914691236517205))))
  | 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18442521884381737200 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073456906480 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18442516387075259120 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4294967295 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14756269341880667336) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 12295014589755599520) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3689348814944026431 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18432107379212156928))))
  | 0, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446738554423931120 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446462598732840960 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757395258967638208 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16204198715729174752 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17361641477348724495) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 9838263505978427528) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 14714328930390887475 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446744073692839680))))
  | 0, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446462602977214464 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3689573991287357439 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11936128518282651045 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446727512315658240 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446687775278235648) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18085043209519168250) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17216398176918761196 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4222189076152335))))
  | 0, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446462598732906495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709486080 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446727516357980400 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1519143629599610133 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18229445395933298688) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14754017507706719424) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 12297266423929547432 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 12297735558912431445))))
  | 0, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17298308644996116495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1085102592571150095 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446650248717314730 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12297829382472990720 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17072196900484849824) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14757390843741257920) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17216961135462248174 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446687779320545472))))
  | 0, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17361641477096079360 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 281470681808895 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17149969068787297792 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7378697629483820646 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446650248717271040) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 12273903644374837845) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3689348814741910323 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 11068046444225730969))))
  | 0, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17216698429492559872 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18420003542893920160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446650250148904960 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 361700864190383365 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446727516560093424) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3689348818177884159) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18082228416801733360 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446518897164104499))))
  | 0, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17361641481391046655 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18445320141726740720 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69539815505727 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 104861626556255 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17733194119839807) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 11574427654092267680) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446742978492890880 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18442505391958978800))))
  | 0, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17216961131453612032 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374967890207113200 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17216945682169913568 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446515585744318512 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18374966857988876800) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18374686483949813760) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 281470681795788 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 281251638476748))))
  | 0, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18370463191067066096 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13889326430589865164 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446674533894045888 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18429010879589711808 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 71776849222369450) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744073708568560) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18442521880339415040 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18229723555195321596))))
  | 0, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18445899635894321148 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446462822071074867 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446500132451983906 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18445899635641872624 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18422818335611355050) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 12249977906276641280) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18445899631599550464 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1080880403494997760))))
  | 0, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17072280789786094828 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18229723550950883328 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374961361856821760 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446687779573189836 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17207390840222969548) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744072277895850) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 12297829379609722880 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18442428082547632800))))
  | 0, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 93823560602965 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 217033764193373967 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18442521884617670400 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446738511726902000 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18374966859163299840) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 225176545447116) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17072020291429597184 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1085102592318504960))))
  | 1, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18445055228143861760 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744072266754560 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744072648442048 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446730828030407667 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446462602168762368) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446740762289765628) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 868068828377776128 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 12297641735351828480))))
  | 1, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744069700915473 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757320200119123968 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744072109465760 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744070846240085 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 6148914689804861440) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446649520004508160) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18422537230001766400 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446744072850558156))))
  | 1, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 281105609588650 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17578661999652631539 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17365863670214553855 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18432388626559008768 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3435973836) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744073456844800) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18422818331321958400 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 16557098929935))))
  | 1, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374873400926579200 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 281470681787050 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1374463283923456787 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17361658038237331455 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 12288259087233755784) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744072277852160) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446744072277893280 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446639212082995360))))
  | 1, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744069420154965 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757395258967588864 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5787213827046133840 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744070273577779 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18374966859420532565) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18432388630850633676) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446650250148946080 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 868082074056920076))))
  | 1, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1085086035472220160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14699973487531969536 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744009285042160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17216886076041068544 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446462601596108800) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 23925738098196565) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446744073624681200 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 14757395258765475840))))
  | 1, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446727516610560000 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744072277240480 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374966855136706560 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 364515656907818255 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446463633819894000) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744069414646000) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 262705969688302 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17723342345328784885))))
  | 1, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446650245854003200 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744069465113347 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446518678120772352 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18445336677350834170 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 14757311369666396288) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18422801799987261600) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18432372086636605632 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 15986934255957377024))))
  | 1, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446726485818470400 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073441177600 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073625336570 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12297829382304604320 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446462602943528960) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18229670572276580352) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 217020518514230019 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18446650250148948650))))
  | 1, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18085043209350738160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17294086455919964160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446738554676572400 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18379752007034601233 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446744069414597427) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18442520853841248000) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17361641481340517628 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 16557098991615))))
  | 1, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 65535 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17216698428347252736 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446740757994799104 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 93823560646655 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446462603027764565) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3689292520605548544) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 26740530815631455 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4244438268))))
  | 1, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12153149036796881064 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18389322302273879859 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3674993371882992384 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446727515178967200 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18388477864458649392) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 66992066674950382) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446744073507435507 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 12948890938015724467))))
  | 1, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14757390843741259976 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1239353233486582067 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18374403900635672816 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709547760 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18398892597513158485) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 6124988953138320640) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 14757395258900269256 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 202116108))))
  | 1, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744070273564672 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3472328296227680304 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18397485201154441040 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14355442858917939 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 15987178197214944733) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4919131752989213764) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 13527612320720337851 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 2459565876494606882))))
  | 1, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1229782938247303441 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13489331139763223347 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8608480567731124087 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17433981653976478193 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18062524867779689130) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446550907555369040) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 56294136361779 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17577817561837401072))))
  | 1, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 57421771435671756 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446738554676574970 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2863311530 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18085043208171727530 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3689348813882916864) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1431655765) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 15408456814510331349 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1012762419733073422))))
  | 2, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18413248040372076424 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18432388629994982604 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14738254668489084040 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744072850505728 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17361376567555522560) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18374403900871474942) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 12297829381900372104 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18229723554386857164))))
  | 2, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 281470681743360 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446743708637331370 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18441958926089912302 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709551360 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18422818334185269930) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18446612720724707464) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 17216961134316923562 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17197820544983690922))))
  | 2, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12297818344407081120 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709538508 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 187647121205930 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073709529770 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 67555025218437360) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 47851476196393130) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 18446744073423220462 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 723401728380766730))))
  | 2, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446687778714209484 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4042322160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073706209228 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 18446744073659022588 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 18216212550151634124) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 17216961134889585868) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 14757320200119158920 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 18226345803934399728))))
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1654665528326 64) 198616484916937024) 128) (Nat.lor (Nat.shiftLeft 10665651742739530113 64) 9268482806370017284))
  | 5, 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1028 64) 4656722163003384272) 128) (Nat.lor (Nat.shiftLeft 12686993506658441272 64) 11565296911871397984)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2313176761035132934 64) 324562741644265155) 64) 5334523104477680908)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 144713666577940577 64) 6926629969389973520) 64) 2927481079529078864) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6926573691931734038 64) 578995212774343296) 64) 146938748968493125)))
  | 5, 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6018 64) 153210496470884432) 128) (Nat.lor (Nat.shiftLeft 2357987900873791578 64) 11727444091716522328)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2315428560848819715 64) 1516116841624961285) 64) 731559515052328211)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 144715865600951424 64) 1152940477096466520) 64) 621708233908953680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17319724958655983638 64) 1229624622246727557) 64) 9262227684715470917)))
  | 5, 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1538 64) 154142882423398496) 128) (Nat.lor (Nat.shiftLeft 12686993649469240434 64) 11781487286003454392)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2315437356939477504 64) 540735523757557125) 64) 723673816584164635)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 954870186526163488 64) 5764626496063805528) 64) 7539237157731571280) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4669144318582749190 64) 1587238579485739148) 64) 9667552761495077637)))
  | 5, 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 33693776 64) 8075307627818005618) 64) 11583356185241342048) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3172225326813025800 64) 617296717424165506) 64) 14574497235447334150)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 198267854980841825 64) 1202752762097440784) 64) 9412734705933107280) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6930052559606915082 64) 580080330344581) 64) 9766631953402388837)))
  | 6, 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 101992961 64) 1202480348412283108) 128) (Nat.lor (Nat.shiftLeft 11394775977870628354 64) 1267829313114424000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045581903182176517 64) 9332813130460038240) 128) (Nat.lor (Nat.shiftLeft 13267619968595335192 64) 793061796423796242))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907415472690790768 64) 17879338917968748588) 128) (Nat.lor (Nat.shiftLeft 298662096202826130 64) 4809921391501516866)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 646690410410825758 64) 315358764251488399) 64) 10969651741024355430)))
  | 6, 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 92324544 64) 1162203038466889796) 128) (Nat.lor (Nat.shiftLeft 3175143708176945419 64) 295012211183862467)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1589491401635143941 64) 9331599750992517472) 128) (Nat.lor (Nat.shiftLeft 6926573704815450136 64) 793061802266463106))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 783926158533165104 64) 9824611685466462224) 128) (Nat.lor (Nat.shiftLeft 1228076526382614661 64) 9260902792560779616)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2400842466082707464 64) 6007907645109175425) 64) 1736149841266491718)))
  | 6, 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 67388097 64) 157750787981865028) 128) (Nat.lor (Nat.shiftLeft 594862591963825183 64) 727357762601813444)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1586842678146893841 64) 9439686142049393760) 128) (Nat.lor (Nat.shiftLeft 6929951404536158404 64) 806289755527841152))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13988567642798276784 64) 4691633988696023232) 128) (Nat.lor (Nat.shiftLeft 1081446205827319959 64) 14033293430864617824)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2385079866581677100 64) 315359107849716240) 64) 6347832507387528294)))
  | 6, 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 92324544 64) 1186717749823422532) 128) (Nat.lor (Nat.shiftLeft 3171766010324717835 64) 78863605516566561)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 433923367726264337 64) 9331652217977192800) 128) (Nat.lor (Nat.shiftLeft 6930149296009402390 64) 7566474271187666309))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9260495124725596339 64) 4054413961848692770) 128) (Nat.lor (Nat.shiftLeft 1599623495640875396 64) 4648864921860957424)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687066492119308296 64) 1468280767075385872) 64) 6357960109074677830)))
  | 6, 0, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843776 64) 15026512501100556352) 128) (Nat.lor (Nat.shiftLeft 2902112975859119872 64) 78839429187485826)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9657267916253474833 64) 9322596021738147936) 128) (Nat.lor (Nat.shiftLeft 6943462405431171094 64) 578857722578339333))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14889200191457560384 64) 1748522574123379718) 128) (Nat.lor (Nat.shiftLeft 1241165116222212229 64) 9225366576764420368)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687064014992196722 64) 2477085540874262785) 64) 1736140991485739750)))
  | 6, 0, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100794913 64) 7206319609279983616) 128) (Nat.lor (Nat.shiftLeft 584449462744651266 64) 1123674529810710663)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16574377232157376529 64) 9333658036759709280) 128) (Nat.lor (Nat.shiftLeft 6344483453077493784 64) 793764129264764418))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 324646201557354432 64) 4630874714197208310) 128) (Nat.lor (Nat.shiftLeft 1228076526382614657 64) 587620821128849267)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14416446275123679362 64) 4494662900511015431) 64) 1733904595479988102)))
  | 6, 0, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1115816481 64) 6917548275008571480) 128) (Nat.lor (Nat.shiftLeft 2311859953990635787 64) 295012730874904708)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1589525206803722257 64) 9376881486909163104) 128) (Nat.lor (Nat.shiftLeft 7063913680848623640 64) 579558109918665730))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907415472690790528 64) 12686777045412223010) 128) (Nat.lor (Nat.shiftLeft 1585835621841635457 64) 585967194307961184)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2328784869897295880 64) 8818154946627502607) 64) 10959521824408871238)))
  | 6, 0, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 251789856 64) 4758362534954708992) 128) (Nat.lor (Nat.shiftLeft 594022668157587723 64) 78839416260760000)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045726803580203025 64) 10493528454853559396) 128) (Nat.lor (Nat.shiftLeft 6929931592003672088 64) 9945078552281351554))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 198246486159493264 64) 4630835393791659024) 128) (Nat.lor (Nat.shiftLeft 1225121039135474052 64) 4809921655654646032)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12700574813935649800 64) 4710870902497149456) 64) 6347269557517820166)))
  | 6, 0, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100712993 64) 6927171210970171480) 128) (Nat.lor (Nat.shiftLeft 596272028229703168 64) 9302211453778706912)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5064582283924611333 64) 9333886253808747616) 128) (Nat.lor (Nat.shiftLeft 6921208066746685462 64) 1228076444404828290))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 153509415717421424 64) 1738437853472900098) 128) (Nat.lor (Nat.shiftLeft 297383913935018372 64) 4809921612981797136)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687064014992183426 64) 4494699218753298565) 64) 1736146488968882438)))
  | 6, 0, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100794919 64) 8079767260143556676) 128) (Nat.lor (Nat.shiftLeft 594862557402763295 64) 511224576899039936)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5060077864500824345 64) 9430682412795036768) 128) (Nat.lor (Nat.shiftLeft 6998611486134310998 64) 578859336924005890))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907415644489827280 64) 4630874714152119510) 128) (Nat.lor (Nat.shiftLeft 1600202388488324100 64) 4810132500334575616)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2376072668127546376 64) 4494689323317206814) 64) 1733904595479988534)))
  | 6, 0, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843777 64) 1162620852882432068) 128) (Nat.lor (Nat.shiftLeft 594862591764338178 64) 1267763329607221248)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4976199141237573769 64) 9331599754820063328) 128) (Nat.lor (Nat.shiftLeft 6929920579705313304 64) 579558109973186050))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907416685416235184 64) 4630835393800461328) 128) (Nat.lor (Nat.shiftLeft 1228076526392050692 64) 4648864930412503392)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2476277211698565360 64) 5071158922624502529) 64) 1736162962370117894)))
  | 6, 0, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100717441 64) 1202480430083752004) 128) (Nat.lor (Nat.shiftLeft 3171765969188160544 64) 11391881694324998848)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045764967048966161 64) 9334291045886461024) 128) (Nat.lor (Nat.shiftLeft 6929962374367877144 64) 793061796511876100))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4809917177861865600 64) 9824633443770719266) 128) (Nat.lor (Nat.shiftLeft 297383917358089220 64) 5630649649243349264)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687064014989600812 64) 1900624647976649232) 64) 6347832507471268326)))
  | 6, 0, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 92406304 64) 4758177805199636568) 128) (Nat.lor (Nat.shiftLeft 145347062610793986 64) 1124015391224644288)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045159415857020945 64) 9565786931636995168) 128) (Nat.lor (Nat.shiftLeft 6930149295304120586 64) 578859339140695554))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 459754331709735088 64) 4652227492020509712) 128) (Nat.lor (Nat.shiftLeft 1228076529805361540 64) 4811838941940441440)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9409570897201223682 64) 315454422066266629) 64) 6347832507618034214)))
  | 6, 0, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 254460161 64) 1202480404246857728) 128) (Nat.lor (Nat.shiftLeft 584448017824880181 64) 3069227408507879553)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5064440726639616281 64) 9295729454244174944) 128) (Nat.lor (Nat.shiftLeft 6365840290011748376 64) 579558109996257026))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 198230887375110416 64) 12683293255704521744) 128) (Nat.lor (Nat.shiftLeft 1228079829246019717 64) 9260639246937556112)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687063876752660816 64) 315359898124026383) 64) 10957353587503530054)))
  | 6, 0, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 102318625 64) 6926625843007490136) 128) (Nat.lor (Nat.shiftLeft 582477697080365323 64) 78839429072683722)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6203007007434219801 64) 9295816693622026080) 128) (Nat.lor (Nat.shiftLeft 4630874699650570264 64) 815480838499468832))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907414858309143250 64) 15007168255613739042) 128) (Nat.lor (Nat.shiftLeft 12397003602261454852 64) 4737863791059058754)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3624697213420061740 64) 315357716581458053) 64) 1746289494455255366)))
  | 6, 0, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100794923 64) 9272983657221652540) 128) (Nat.lor (Nat.shiftLeft 582196217828087298 64) 2600855959131931329)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 433895884750604305 64) 10862876091285767264) 128) (Nat.lor (Nat.shiftLeft 6929951318786512960 64) 818111694949975584))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13862379476417085616 64) 4636465387181973516) 128) (Nat.lor (Nat.shiftLeft 3029516382432068612 64) 4809921394366357856)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2328807686105749512 64) 5071158871546266156) 64) 6347848980797628486)))
  | 6, 1, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843617 64) 1202678260508698692) 128) (Nat.lor (Nat.shiftLeft 594862591761856785 64) 1267790482315166400)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045581916621769033 64) 9495016075086791776) 128) (Nat.lor (Nat.shiftLeft 4669144391595005976 64) 1228076433765959214))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4684043435836162416 64) 4630874765691739180) 128) (Nat.lor (Nat.shiftLeft 296961704893023237 64) 10242282891027554370)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 655697610552656996 64) 315357669707088399) 64) 10959521794452799750)))
  | 6, 1, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1602404609 64) 1202533124973543484) 128) (Nat.lor (Nat.shiftLeft 630891354419761410 64) 1178114335428592328)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 459088714984894481 64) 9295731963707541088) 128) (Nat.lor (Nat.shiftLeft 6929962374369253400 64) 798550558431905327))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4684042821454366416 64) 4630835393726524792) 128) (Nat.lor (Nat.shiftLeft 1228082573567527045 64) 9260638909770113381)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15569367776509314122 64) 315322635456366599) 64) 1735578095219384390)))
  | 6, 1, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 92406309 64) 17303117296556849220) 128) (Nat.lor (Nat.shiftLeft 3171765866713579784 64) 1267816106165633056)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045756445839073529 64) 9331599372702191712) 128) (Nat.lor (Nat.shiftLeft 6929920597179275554 64) 9873020967843139376))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 72357425730276400 64) 4630874714152119340) 128) (Nat.lor (Nat.shiftLeft 296961701470866177 64) 182683921450975296)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11608451766090220588 64) 315357665043023617) 64) 1751349416972959814)))
  | 6, 1, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 25445056 64) 9132000278513680) 128) (Nat.lor (Nat.shiftLeft 9396866592774557960 64) 1177717789646553792)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045580528887050257 64) 9331599307209197152) 128) (Nat.lor (Nat.shiftLeft 6929920597044566080 64) 818113069336363015))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9430591152477225136 64) 4630835393726011394) 128) (Nat.lor (Nat.shiftLeft 296984791087450245 64) 9223449019919892546)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 608426856814756866 64) 1180048844567085317) 64) 11063667546468305990)))
  | 6, 1, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 604111392 64) 1162216232606271576) 128) (Nat.lor (Nat.shiftLeft 2317207974254351874 64) 3609662344382399169)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 434081419838402577 64) 9295729454036812896) 128) (Nat.lor (Nat.shiftLeft 4630874695389239320 64) 7208157990630065536))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13988567506165596544 64) 4630874714152263714) 128) (Nat.lor (Nat.shiftLeft 1585835619828566161 64) 4648864930391572545)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17373059470220870664 64) 4710862105263605778) 64) 10958955575857251350)))
  | 6, 1, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 101040385 64) 1189237829830457432) 128) (Nat.lor (Nat.shiftLeft 594024729741889803 64) 78839429028545216)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045723460527001849 64) 9331654624839205984) 128) (Nat.lor (Nat.shiftLeft 6930133901990975512 64) 797706133480801792))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14033480463838970038 64) 5783796270298573830) 128) (Nat.lor (Nat.shiftLeft 297395458807631492 64) 4809921393661716336)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2328784733828831240 64) 1540336819656589839) 64) 10958955971061399622)))
  | 6, 1, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843780 64) 10425905159687119108) 128) (Nat.lor (Nat.shiftLeft 10096050294128378911 64) 511185044795310785)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 439955838272057409 64) 9322595231797362276) 128) (Nat.lor (Nat.shiftLeft 4637599381493717374 64) 578859339201512882))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9376881486931787954 64) 15583589687491052588) 128) (Nat.lor (Nat.shiftLeft 72631642602931204 64) 4809921393661599984)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2379450367950734380 64) 315357716112543105) 64) 1736149758050862102)))
  | 6, 1, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100845729 64) 6926810561507238148) 128) (Nat.lor (Nat.shiftLeft 2902112986796660226 64) 1123674993591599552)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045581903200002881 64) 9250693457973615712) 128) (Nat.lor (Nat.shiftLeft 6350123857534228526 64) 578859339144889858))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13865721991766770816 64) 4630835393726524422) 128) (Nat.lor (Nat.shiftLeft 14846965098085877893 64) 9368725300839473184)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687064032708936748 64) 1180207123172558593) 64) 1736348779835212742)))
  | 6, 1, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843617 64) 1202533124973832280) 128) (Nat.lor (Nat.shiftLeft 587825717544237330 64) 619271770901594817)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 434037479638609985 64) 9331599750455632483) 128) (Nat.lor (Nat.shiftLeft 10388696105825147306 64) 1658455247519352325))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13988567610854310016 64) 9824612295351946256) 128) (Nat.lor (Nat.shiftLeft 1228076526986789905 64) 14033504537004802320)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2542705854340154400 64) 4710870901355511809) 64) 1736149787578764566)))
  | 6, 1, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 92324385 64) 6919800075426207812) 128) (Nat.lor (Nat.shiftLeft 3171765973885785600 64) 9302202695718813826)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16574377316468131857 64) 9295816800601130592) 128) (Nat.lor (Nat.shiftLeft 6943442412309026838 64) 578854663999587714))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 856318004107182448 64) 4630835393725997090) 128) (Nat.lor (Nat.shiftLeft 72638514537890820 64) 4810765818847625488)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2379450367848054814 64) 1180048851379552778) 64) 1736149768231346438)))
  | 6, 1, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 67387424 64) 33796244719550532) 128) (Nat.lor (Nat.shiftLeft 594862557400416543 64) 2168843894895509636)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7351006541302083697 64) 9322595264749241445) 128) (Nat.lor (Nat.shiftLeft 12694528119919417368 64) 795032121223025410))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 153509567316197744 64) 4693925108934778914) 128) (Nat.lor (Nat.shiftLeft 147211792592208900 64) 4809921616987430928)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4927463516297248 64) 8818153815541154319) 64) 10959521824580583750)))
  | 6, 1, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 101040385 64) 1411897731088156760) 128) (Nat.lor (Nat.shiftLeft 637928229443469576 64) 367043421262626881)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7279508875666030841 64) 11178128065201701984) 128) (Nat.lor (Nat.shiftLeft 17302867246377441304 64) 1658455237919639042))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907422138480034144 64) 2375693086167146530) 128) (Nat.lor (Nat.shiftLeft 1585836994184038916 64) 4809921394190123280)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12700596665867327496 64) 2044739975238650625) 64) 1734015708502868038)))
  | 6, 1, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1913225473 64) 1202480348563259460) 128) (Nat.lor (Nat.shiftLeft 3175143703497281803 64) 4078429510528499712)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5045581905862336761 64) 9331652218006406240) 128) (Nat.lor (Nat.shiftLeft 6998611507643652118 64) 578859339302176258))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13907416689978474677 64) 1172444503406042326) 128) (Nat.lor (Nat.shiftLeft 1228104564533102721 64) 4611763010059092240)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2555090753313375356 64) 1468282811479821057) 64) 1736150221349487638)))
  | 6, 1, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1913323777 64) 1202480348415410244) 128) (Nat.lor (Nat.shiftLeft 641306135655617571 64) 511184993297957569)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 436570999764332561 64) 9331512649055749728) 128) (Nat.lor (Nat.shiftLeft 4630828515901593622 64) 10665655867047019906))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 153509973257715841 64) 5789557943156354064) 128) (Nat.lor (Nat.shiftLeft 1241731361288947845 64) 9367845691525923088)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12700574813073763372 64) 315348876063214337) 64) 1736149768230437910)))
  | 6, 1, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 101843489 64) 6926625853208037464) 128) (Nat.lor (Nat.shiftLeft 596274846733701387 64) 78839429070085486)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11963252488126548897 64) 9333763280305131616) 128) (Nat.lor (Nat.shiftLeft 6943781041739995196 64) 1658455237919639042))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13988568021828993200 64) 1776679129880469538) 128) (Nat.lor (Nat.shiftLeft 1585863657375074446 64) 5233787524216611984)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12687062779659551744 64) 315357922438771585) 64) 1736149768335934486)))
  | 6, 1, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 195313921 64) 1202480348479363140) 128) (Nat.lor (Nat.shiftLeft 594862591962050562 64) 1177708967942652033)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14301042907196432645 64) 9331652217984387424) 128) (Nat.lor (Nat.shiftLeft 17302985993497942040 64) 793770991034959362))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13909754630662873440 64) 2375912773744864262) 128) (Nat.lor (Nat.shiftLeft 1227248869005031044 64) 4810132499895329040)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12700574813879187464 64) 17032684537450070543) 64) 10959521796697081478)))
  | 6, 2, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 100843780 64) 10385588269461028932) 128) (Nat.lor (Nat.shiftLeft 8283634500711223554 64) 1177774899943800963)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14269095497338849529 64) 9331652530707107936) 128) (Nat.lor (Nat.shiftLeft 6977225925029074968 64) 793826516349093378))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13988568027466137776 64) 9811140185535032326) 128) (Nat.lor (Nat.shiftLeft 3034447137225769404 64) 14033293431485301008)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12700574813879013506 64) 2909431050406986300) 64) 6357965606632851366)))
  | 6, 2, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 64) 12724927417404168216) 64) 793764240952788482) 128) (Nat.lor (Nat.shiftLeft 14736077804932268208 64) 4636465679239752710)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14844445292481609856 64) 36387263625625954) 64) 10462285799071171652) 128) (Nat.lor (Nat.shiftLeft 17825353067329357839 64) 10959521805087195206)))
  | 7, 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17605094027400 64) 6343567193478799894) 64) 149071892291781122) 128) (Nat.lor (Nat.shiftLeft 2404961246587531328 64) 4912306174250717226)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 616503651728720386 64) 2324433473458188312) 128) (Nat.lor (Nat.shiftLeft 4912305735490082819 64) 614038230341649089))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1094524621138649184 64) 2315437356563136523) 128) (Nat.lor (Nat.shiftLeft 289429668730471169 64) 6953707736349176064)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3464965795925732864 64) 1550013432087974273) 128) (Nat.lor (Nat.shiftLeft 9259551347446129466 64) 10383061052781790231))))
  | 7, 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773744 64) 1443650797289087510) 64) 161949369942410624) 128) (Nat.lor (Nat.shiftLeft 2324406626689255392 64) 4912306174293186051)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038273492648641 64) 76754990519074904) 128) (Nat.lor (Nat.shiftLeft 2315437357207132171 64) 109283227014464257))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707429156667480 64) 2315437356521101335) 128) (Nat.lor (Nat.shiftLeft 289429669542068994 64) 16312108511876378624)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3465120827140246540 64) 1910301402277614017) 128) (Nat.lor (Nat.shiftLeft 9272982295470678200 64) 3471721352187265095))))
  | 7, 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773602 64) 36838863689228822) 64) 580854400952828354) 128) (Nat.lor (Nat.shiftLeft 2404960696830822400 64) 4912306179888218120)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038271781345985 64) 76754990168850496) 128) (Nat.lor (Nat.shiftLeft 4912301303097989131 64) 109285684556469313))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953751409521066080 64) 3175056551544625163) 128) (Nat.lor (Nat.shiftLeft 289450560288688001 64) 7647182828815544416)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6635499933594562060 64) 397516060601089473) 128) (Nat.lor (Nat.shiftLeft 10367488790357213752 64) 3464960298589536327))))
  | 7, 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773744 64) 1284898912044322833) 64) 792945900090917378) 128) (Nat.lor (Nat.shiftLeft 2404961246586635688 64) 4902240145301667848)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038271764464736 64) 7016643892393062464) 128) (Nat.lor (Nat.shiftLeft 5015888623559590920 64) 614037662885872321))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1162078615549452376 64) 2315437349843768840) 128) (Nat.lor (Nat.shiftLeft 1514408768193135361 64) 6953707736349634657)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14994180842069298700 64) 396530215900156352) 128) (Nat.lor (Nat.shiftLeft 49611459865739824 64) 3471724463891071047))))
  | 7, 0, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 32235393200 64) 1164392436020027926) 64) 541588744780907586) 128) (Nat.lor (Nat.shiftLeft 15010536603596652680 64) 6343338149987225617)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 795028331073733122 64) 2405001442111815816) 128) (Nat.lor (Nat.shiftLeft 6343410296177131528 64) 614038245927301505))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736345346112 64) 4912301302263316492) 128) (Nat.lor (Nat.shiftLeft 829260883986416385 64) 6931189738204328032)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476255915532 64) 396889754780570080) 128) (Nat.lor (Nat.shiftLeft 9277512127417287224 64) 6201282486517830))))
  | 7, 0, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12920643584 64) 1164391611563249681) 64) 792942394290209858) 128) (Nat.lor (Nat.shiftLeft 13839600700474024072 64) 6341073158449926161)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792634144302924290 64) 2404931278492184641) 128) (Nat.lor (Nat.shiftLeft 9232966384848214027 64) 614038239468454597))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4688440795544469592 64) 2318232439465187339) 128) (Nat.lor (Nat.shiftLeft 289429672769585857 64) 76754725029966064)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476256898560 64) 432911538944285057) 128) (Nat.lor (Nat.shiftLeft 7399484849309942328 64) 3464960650609082439))))
  | 7, 0, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6605695643824 64) 2500304745271313) 64) 792945795921182914) 128) (Nat.lor (Nat.shiftLeft 13853621168101175360 64) 6343388741212581384)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038271781339655 64) 2404958458081968216) 128) (Nat.lor (Nat.shiftLeft 2315437357210013713 64) 792705965937230338))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2404931066983923800 64) 2315437590412269576) 128) (Nat.lor (Nat.shiftLeft 3459963806130864908 64) 11578825303509987328)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3464965768264272908 64) 397516060633354691) 128) (Nat.lor (Nat.shiftLeft 13884670133623194168 64) 6767530865770566))))
  | 7, 0, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897794082 64) 35149189333389329) 64) 793785917227188802) 128) (Nat.lor (Nat.shiftLeft 13839600700480323724 64) 2318232788885311505)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792931837277487553 64) 76754783972669488) 128) (Nat.lor (Nat.shiftLeft 2315437357214996488 64) 614038230358427085))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736347492440 64) 2318419232064018455) 128) (Nat.lor (Nat.shiftLeft 396882741925478401 64) 9273791534854332512)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476306763276 64) 829227623759626689) 128) (Nat.lor (Nat.shiftLeft 9272982294296294457 64) 4906117676759286215))))
  | 7, 0, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6621782675632 64) 1168931220019487254) 64) 1801752215523000834) 128) (Nat.lor (Nat.shiftLeft 2404961246586613824 64) 12118065578046656529)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792919742448141378 64) 13853688667807199298) 128) (Nat.lor (Nat.shiftLeft 15288599367149241352 64) 614038230359016129))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 76754793760628832 64) 3175056476257124364) 128) (Nat.lor (Nat.shiftLeft 402722665298853889 64) 9588955547840045152)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476257299980 64) 9584435167316939201) 128) (Nat.lor (Nat.shiftLeft 9327975313085694520 64) 6767500603809862))))
  | 7, 0, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12908003464 64) 6350287406935917585) 64) 792945795927114242) 128) (Nat.lor (Nat.shiftLeft 2406051399482806448 64) 1164257883419578425)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1298585417289171649 64) 76754990105931841) 128) (Nat.lor (Nat.shiftLeft 15574034660051654152 64) 612779965448323789))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736348000344 64) 2315437349843778571) 128) (Nat.lor (Nat.shiftLeft 294565905497834241 64) 9272982294296293472)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476256472576 64) 829227623757910401) 128) (Nat.lor (Nat.shiftLeft 9274336737835098296 64) 3464965796000826391))))
  | 7, 0, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773568 64) 1189760368296116241) 64) 148720046037306946) 128) (Nat.lor (Nat.shiftLeft 13853252430501818432 64) 4912306174250717201)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792919742649565714 64) 13911812839229669464) 128) (Nat.lor (Nat.shiftLeft 4902239706406721027 64) 3495992604339077634))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2404922270286921816 64) 2318232439817508360) 128) (Nat.lor (Nat.shiftLeft 614037800241300233 64) 36178708695971872)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3463286852390260236 64) 294988117962725825) 128) (Nat.lor (Nat.shiftLeft 9745886488663818808 64) 3471721195441784599))))
  | 7, 0, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 74779723858056 64) 6343567193479586326) 64) 145553452548850178) 128) (Nat.lor (Nat.shiftLeft 2405066799702900873 64) 2019936383781307921)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792634144504250572 64) 76754783972667456) 128) (Nat.lor (Nat.shiftLeft 4912306036140938760 64) 614060477751763329))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736345391168 64) 4912305966598089740) 128) (Nat.lor (Nat.shiftLeft 397516060601057281 64) 6953707736232386560)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476255464460 64) 5477152307155046848) 128) (Nat.lor (Nat.shiftLeft 54676652236866096 64) 3464965787389968455))))
  | 7, 0, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12933169288 64) 6343532007496098326) 64) 3820209273506628674) 128) (Nat.lor (Nat.shiftLeft 13855468851201867912 64) 6341636105986646550)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 149078306455922817 64) 99115448842368160) 128) (Nat.lor (Nat.shiftLeft 2315437357076065800 64) 614038229015855809))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 99115445365295216 64) 3175056476257130507) 128) (Nat.lor (Nat.shiftLeft 109285684452492033 64) 6953927638663721056)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3321976507831717388 64) 396903910992789953) 128) (Nat.lor (Nat.shiftLeft 9272982302451171896 64) 3464965796000827991))))
  | 7, 0, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608960651400 64) 1189760299176325727) 64) 792945898983523394) 128) (Nat.lor (Nat.shiftLeft 13854439709408788620 64) 877094102266286122)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614039921048781314 64) 2324430363901866049) 128) (Nat.lor (Nat.shiftLeft 9235761467963217416 64) 614038229015855873))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7016644469652000864 64) 3175056476257130504) 128) (Nat.lor (Nat.shiftLeft 614038215782006785 64) 9259550745882288224)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2359942316434689548 64) 411939732502614465) 128) (Nat.lor (Nat.shiftLeft 9274565436254847544 64) 3464965796000727687))))
  | 7, 0, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608887287984 64) 1162175820586288657) 64) 792945898983528450) 128) (Nat.lor (Nat.shiftLeft 13902651378733461568 64) 4912306174298165265)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792924690451890688 64) 16217655848443363416) 128) (Nat.lor (Nat.shiftLeft 2315437357076059651 64) 614038230358426306))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2404957738227515480 64) 2315437523840276491) 128) (Nat.lor (Nat.shiftLeft 289442456190288642 64) 16154482524918411360)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476257537548 64) 396882054732298705) 128) (Nat.lor (Nat.shiftLeft 9277512127417287224 64) 3464965795925328919))))
  | 7, 0, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6803251277960 64) 6343567191886532625) 64) 792945898983523392) 128) (Nat.lor (Nat.shiftLeft 9518150554530918464 64) 12118151271231000593)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792706162515772482 64) 13853690283788693568) 128) (Nat.lor (Nat.shiftLeft 4912305920176558097 64) 792704475046752257))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707429156741208 64) 2315437356743393288) 128) (Nat.lor (Nat.shiftLeft 614037799135544065 64) 6994592784758108256)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2315437347694677516 64) 396882054732281281) 128) (Nat.lor (Nat.shiftLeft 6953927553363018296 64) 3464965796000730903))))
  | 7, 1, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773744 64) 1310249937844047889) 64) 792945899184851586) 128) (Nat.lor (Nat.shiftLeft 2404961246586634379 64) 12406309148199756310)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 285383397934529 64) 76754783112839232) 128) (Nat.lor (Nat.shiftLeft 4912305842867408913 64) 792924704595116737))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792783446104604768 64) 3172269214280456203) 128) (Nat.lor (Nat.shiftLeft 1117457999911420682 64) 2355453266655997952)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3561793187989195788 64) 396528977527706049) 128) (Nat.lor (Nat.shiftLeft 9259550745412516024 64) 3465135120791404871))))
  | 7, 1, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6609105354888 64) 1189760368294765078) 64) 1801752112452175232) 128) (Nat.lor (Nat.shiftLeft 9503513318869573768 64) 6439026447929315345)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 793762243434354690 64) 2404957736527151168) 128) (Nat.lor (Nat.shiftLeft 4912305842867410440 64) 614039921501405953))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 76754984951136344 64) 2318232340857100299) 128) (Nat.lor (Nat.shiftLeft 1369660261437506305 64) 76754778516255368)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476242742796 64) 3855646573352524225) 128) (Nat.lor (Nat.shiftLeft 9272982294296297400 64) 3464965806663124071))))
  | 7, 1, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608898318472 64) 1189760382389716497) 64) 792945795921182914) 128) (Nat.lor (Nat.shiftLeft 2405066295046352960 64) 4912319366812407304)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 612560519563683969 64) 77062647228444736) 128) (Nat.lor (Nat.shiftLeft 12115270146368476680 64) 616503595810304001))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953751409521115224 64) 924945512432146440) 128) (Nat.lor (Nat.shiftLeft 614038230255502094 64) 9272982293696311296)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3464965795976064012 64) 289429672488409537) 128) (Nat.lor (Nat.shiftLeft 9259550745548694328 64) 3464965795925730279))))
  | 7, 1, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897773748 64) 7208258320323322390) 64) 157727245291586626) 128) (Nat.lor (Nat.shiftLeft 13853375382153101448 64) 6472240493570560017)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792925231619408577 64) 76754783947501632) 128) (Nat.lor (Nat.shiftLeft 4900483882973926920 64) 614061580484608777))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 36178401513840736 64) 3175056476257130519) 128) (Nat.lor (Nat.shiftLeft 396882059538432769 64) 6956021023502528609)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4912873076200345100 64) 396882085579592129) 128) (Nat.lor (Nat.shiftLeft 9272982294061392056 64) 3464965795925476375))))
  | 7, 1, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 74779692437680 64) 1192575130981896209) 64) 792945899184849986) 128) (Nat.lor (Nat.shiftLeft 13853252223967999568 64) 4912306103920891409)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792920558693351948 64) 77062647228444740) 128) (Nat.lor (Nat.shiftLeft 7791814504092800520 64) 632336560029041345))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 932395034553139288 64) 2407755689794213899) 128) (Nat.lor (Nat.shiftLeft 289454963141345281 64) 6931189738095534512)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476242742796 64) 396882054172643777) 128) (Nat.lor (Nat.shiftLeft 9273853107505476920 64) 3175056551492722759))))
  | 7, 1, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 58061783176 64) 6343534893852266513) 64) 792945898983523712) 128) (Nat.lor (Nat.shiftLeft 9503654606113988672 64) 4902240145301573649)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2055190152539898370 64) 3364382511953559640) 128) (Nat.lor (Nat.shiftLeft 2318232440322134033 64) 792923961833816833))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953751615677448281 64) 13551350017718753453) 128) (Nat.lor (Nat.shiftLeft 829227623759708161 64) 9327025489224753248)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476257316364 64) 403847328254982593) 128) (Nat.lor (Nat.shiftLeft 9273061544429619768 64) 9230152742314623047))))
  | 7, 1, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897794080 64) 17960617274215501841) 64) 792945898983359554) 128) (Nat.lor (Nat.shiftLeft 13853648048151888048 64) 290550759619825681)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 804878305789870784 64) 7845464140113772632) 128) (Nat.lor (Nat.shiftLeft 4912305735490082824 64) 614038230341649089))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 99114962384846945 64) 3751517228560291851) 128) (Nat.lor (Nat.shiftLeft 6773627288167875337 64) 49610257441517568)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3464965916259814412 64) 396882059532131777) 128) (Nat.lor (Nat.shiftLeft 9272938313831158840 64) 6780694722428998))))
  | 7, 1, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6736704471176 64) 6343567193479581713) 64) 792945898988569090) 128) (Nat.lor (Nat.shiftLeft 2405066786820108352 64) 4901066896061765227)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614052281964397058 64) 2404958595520180288) 128) (Nat.lor (Nat.shiftLeft 4912306057612630027 64) 289442451456787201))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6931189738208714848 64) 3175056476257124364) 128) (Nat.lor (Nat.shiftLeft 3639473791238864897 64) 9273598020807843936)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056551492750860 64) 396882068936624611) 128) (Nat.lor (Nat.shiftLeft 9277512127417287224 64) 6767511320167446))))
  | 7, 1, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608916668448 64) 9811338904943469060) 64) 3823657341971339266) 128) (Nat.lor (Nat.shiftLeft 2405066799702900912 64) 1189581903977518609)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792917818302923458 64) 2405063288569233544) 128) (Nat.lor (Nat.shiftLeft 6341631234823689745 64) 792923536095576781))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6994283804758114400 64) 2315437356780886027) 128) (Nat.lor (Nat.shiftLeft 108651678580586753 64) 9272982294296293376)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3471721206104181790 64) 396882059530342849) 128) (Nat.lor (Nat.shiftLeft 9272982379595466808 64) 6767511651606598))))
  | 7, 1, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897775432 64) 1189760368294777873) 64) 792945898983358978) 128) (Nat.lor (Nat.shiftLeft 13853621672757723272 64) 1199155350082760712)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038263191405061 64) 4688283520672514138) 128) (Nat.lor (Nat.shiftLeft 9809594262787987171 64) 289429672875920065))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736347566176 64) 6633820990077671435) 128) (Nat.lor (Nat.shiftLeft 109285684494434305 64) 9272982379595456512)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8651433623138389277 64) 433120724500091329) 128) (Nat.lor (Nat.shiftLeft 9273061544797932088 64) 6906049785413702))))
  | 7, 1, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12908040368 64) 1164392436022389764) 64) 739887865873859968) 128) (Nat.lor (Nat.shiftLeft 9516285795693125696 64) 4912319368390250518)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 151582856505033218 64) 2404961447353303128) 128) (Nat.lor (Nat.shiftLeft 2326133406190800913 64) 792918934574990036))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4647864727133798488 64) 869218949569189899) 128) (Nat.lor (Nat.shiftLeft 289429672877589249 64) 6953708337630441472)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476256275456 64) 433120724550947201) 128) (Nat.lor (Nat.shiftLeft 9273791380068893240 64) 3464965796000730615))))
  | 7, 1, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 51448 64) 3175056476257130507) 128) (Nat.lor (Nat.shiftLeft 289427212017566465 64) 6953707736334496656)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3465057055465836044 64) 404128114704126401) 128) (Nat.lor (Nat.shiftLeft 9272982723793002296 64) 3464965965631111239)))
  | 8, 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12908003464 64) 6343532007496098326) 64) 148719942975062530) 128) (Nat.lor (Nat.shiftLeft 2404960696830820488 64) 6343444801004507153)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 792704504658493954 64) 2405054218672058432) 128) (Nat.lor (Nat.shiftLeft 4912305765558052875 64) 289429669650891521))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6953707736748048472 64) 2315437356529489931) 128) (Nat.lor (Nat.shiftLeft 3855646573352682264 64) 49610257441517664)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056476255424012 64) 398991883573924289) 128) (Nat.lor (Nat.shiftLeft 9272983548260123192 64) 3464965796000728167))))
  | 8, 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6608897775216 64) 6343567191868187158) 64) 6269323046067470850) 128) (Nat.lor (Nat.shiftLeft 2404961233703841816 64) 4912306111168648712)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 614038271781339650 64) 2562741778256019544) 128) (Nat.lor (Nat.shiftLeft 2315417696863262216 64) 614038216936260353))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 76754778792706696 64) 3175056476257130507) 128) (Nat.lor (Nat.shiftLeft 289429668730471169 64) 6953707736338165856)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3175056985284447756 64) 396885494173012417) 128) (Nat.lor (Nat.shiftLeft 9272982294296278328 64) 3464960279094411335))))
  | 8, 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 96 64) 3175143327011999232) 64) 433121962783428993) 128) (Nat.lor (Nat.shiftLeft 9274336737836270136 64) 6767511341138918))
  | 9, 0, 0 => 0x180b040442c046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3651459964481920 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3651216254841216 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61816390549504 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7697521033339 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4434326233563008) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 7697521033339) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61816390549504 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 61572680908800))))
  | 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61572680908800 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589643573932536 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599493152768) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502500249944064))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 240547531776 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 120) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4223207114554880))))
  | 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337768579456 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61816420306044 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 31968895 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 280392512815615 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 62428318937987) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 852139633132035) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3589643573932416 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4495902106337156))))
  | 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434326202102144 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599595401600 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434068535521664 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 134217727 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 240547531896) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4441783236820991 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4283697434329088))))
  | 0, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503338676138368 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502500115742720 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61816420302848 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3589643503652479) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 120) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 219057187573123 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503599625289216))))
  | 0, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502500247732224 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4442026946461695 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 906258532404740 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337634365440 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502743855136768) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3597341094965755) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61816420306044 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 69273393807487))))
  | 0, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502500115759103 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627354112 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337736614272 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4495902106337156 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3650378736205824) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 240547531776) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 120 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 8795019411332))))
  | 0, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3447797848731775 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 913956053438079 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502501055381627 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7697521033216 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 61572680908800) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 61572680908800) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 69513941339263 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502743957372928))))
  | 0, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589643471683584 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099377426431 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 240547531776 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69513941339143 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502501055381504) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 272694991782276) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4441783207064451 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4434085686031352))))
  | 0, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69269262417920 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4223207114554880 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502501189468160 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 906258532404740 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503337766367616) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4441783236820991) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3589643573932416 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503355887973251))))
  | 0, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589643605901311 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4441765117030784 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099377426431 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099377426431 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 280392512815615) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503582581718528 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4434068535521664))))
  | 0, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69513911468032 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4223219999457152 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69269262417920 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337768579456 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4223206982418432) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4222124782780416) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1099377413244 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1085553000060))))
  | 0, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589884121464192 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 243739397244 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502500249944064 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4223207114554880 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 280376406687867) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599626862464) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4434326099853312 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3651459994238460))))
  | 0, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4495902106337276 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502514074370435 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502501189468163 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4495902074483072 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4230904635588219) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4495901972234240 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 844682659630592))))
  | 0, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61816420306044 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3651459862233088 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4222949416513536 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502743989341308 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 61816420306044) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599493267579) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 7697520918528 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4433231016886272))))
  | 0, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1098437902212 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 852383372529279 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434326231989760 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337768579456 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4223207083094016) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 243739397244) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61572680908800 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 913956021469184))))
  | 1, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4440927598395392 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599493152768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599493152768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503355887973251 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500145496064) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503581507976700) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61572680908800 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 7696581509120))))
  | 1, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599597499264 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61572680908800 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599493152768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627255684 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4495901972234240) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500249944064) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4229821364289536 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503599522909308))))
  | 1, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1083271298683 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4441783207064451 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3658916967739903 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4284782854799360 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 29756540) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599595388928) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4230904503336960 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 261858791039))))
  | 1, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4222124782780416 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099377410171 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4441783207064451 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589905432723455 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 120) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599493267456) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599493267456 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502500249944064))))
  | 1, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599495119236 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61816420302848 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589643573932416 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599597613955 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4223207116521348) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4284782987329148) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4502501189468160 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 61816420306044))))
  | 1, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 913694194647040 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 240547531776 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503595466620800 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69270201827328 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500115857408) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 272694991782276) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599595401600 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 61816390549504))))
  | 1, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337768566784 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599493152768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4223206982418432 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 913956053438079 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502513134846336) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599493165440) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 244678921343 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4495902106337156))))
  | 1, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502501055266816 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599495365123 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503342063546880 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4442023754596347 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 61572680908800) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4230645998022656) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4284522068062208 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4494803668434944))))
  | 1, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503324883677184 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599593828352 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599595516411 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7697520918528 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500218093568) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3650622445846528) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 852139633132035 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502501189468283))))
  | 1, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3597341094850944 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3378524454924288 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503338708103552 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434326233563008 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599493165955) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4434313348660736) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3589643603688956 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 261858803711))))
  | 1, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16383 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 69269232664576 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503581373759488 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1098437902335 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500249960324) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4440927569035264) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 280392512815615 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 132005372))))
  | 1, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 120 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4442023754596227 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4222966567023104 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503337634480128 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4434326233563008) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 69273393807487) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599597613955 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4441783207064451))))
  | 1, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61572680908920 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4441783207064451 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3659157485400448 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627366784 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4495902106337156) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4223207114554880) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61816390549624 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 29756540))))
  | 1, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599597600768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3589643573932416 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434326233563008 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 218816640041347 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4495902106337276) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 61816420305924) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4441783207064571 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 7697521033219))))
  | 1, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434085686031232 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4441783207064451 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370375 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4434085686031232 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3386221975957627) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503337768579456) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 855638029187 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4434085686031232))))
  | 1, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 61575872774268 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503338708103675 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 114811 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3597340992716923 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4441783102603264) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 134102916) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4495902106337156 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 69513941339263))))
  | 2, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4223207114555000 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4284782884555900 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 240547531896 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599522906112 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3588806055297024) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3659157515271679) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 7697520918648 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3651459891989628))))
  | 2, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099377410048 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503583521242747 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4292480508362367 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627369984 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4230904503451771) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502500249944184) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 69513911582843 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 7938068565115))))
  | 2, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7696581509120 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627357308 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 939524219 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627354235 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 211119119008128) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 7697521033339) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599523023999 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 7697521033339))))
  | 2, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502743884893308 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 102248832 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599625682556 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599625158140 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3440340875230332) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 69513941224572) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 61572680908920 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3589884121464192))))
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4217708880902605 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4217673317546413 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018961731201356 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1494569068517115 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4493702814613407) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3905327846129663) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3018961654382656 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3018296955125792))))
  | 0, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2410758777612556 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018926167845164 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3619437104004605 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599509930048 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502637688897568) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4493702814613407) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 2420689954303356 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4262790070091282))))
  | 0, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546342930861 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018961735544188 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6506034 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 240809557279213 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3018594113180323) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 2696649519737614) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3609505927313805 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3009030558853380))))
  | 0, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493702808254861 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599620864461 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493702814613407 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 117440447 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3018961735544188) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1484672255760027) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1484637896169139 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4430069920907296))))
  | 0, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599620864461 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637571473408 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018961735543148 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3609505927313805 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3609505822885426) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 9931176690808) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 2923296841051281 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503599625354834))))
  | 0, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637686734880 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1485302672244703 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1797018930942089 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546225491968 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503302351880256) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3905327846129663) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 9896812757088))))
  | 0, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637571489695 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627354208 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546336426381 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 598271781240832 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4216764663513120) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3009064922787100) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1494569068517115 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1494865555482916))))
  | 0, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3388489995548768 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 894093700056690 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502970337842939 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1494569068511328 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4217044104827049) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3018961735543148) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503302462810444))))
  | 0, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3609505816379392 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 961938472927 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262790070091282 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493668450679687 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502970337837152) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1570440337495830) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1484637891826307 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 9931176690808))))
  | 0, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637688897568 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4335362401484443 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502970414645344 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 598271781240832 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503546340768173) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1484637972987839) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3895431033372575 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502934846952099))))
  | 0, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3609505933819839 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546342930861 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 332725753555 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 682497158998 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 82469144150241) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1198747149701257) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503583118589490 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4493650738133389))))
  | 0, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599509930048 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262805370912671 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546342930861 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502917130211489 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4262789994583570) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4261844640399360) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 961938468188 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 957375070046))))
  | 0, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493702814613407 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2410794345311580 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503266901616940 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4421130483220254 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 240798819860713) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599627223007) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4493702697320448 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4217708885245437))))
  | 0, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502642252300449 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502934846952099 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599620864461 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4345259214241531) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1412099924366866) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599509930048 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 884196887299602))))
  | 0, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4217708885245437 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4217708769968192 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262790070091282 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503302469315964 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4431027295977342) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599550551803) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1494569027895360 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4493073601894043))))
  | 0, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 629212719364 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 285926309824082 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493702812745234 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503598419410879 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4262790063732736) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 664780418396) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4216764663513120 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 894093693550656))))
  | 1, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637688897568 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599549847122 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599586748748 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503564059671471 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502637652623392) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503581910629885) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 608167390232608 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1494236342763552))))
  | 1, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599509930048 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018332522823776 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599544045769 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599586748740 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3009030482034688) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502964643288626) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4344308013187104 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4503599591091580))))
  | 1, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 951201054427 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3895396669438863 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3619402740070893 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4431027179094080 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 81161532) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599620849728) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4345259098112064 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 53284439634))))
  | 1, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262171594790418 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 961938462427 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 285890742125058 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3609559211753439 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1421996737123962) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599550546016) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599550550249 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502917130211497))))
  | 1, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599511241028 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018961735532640 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2410758777612548 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599546208963 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4262790071402262) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4431027295977342) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4502970414649577 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 608202957931632))))
  | 1, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 894040415617056 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2850724509658128 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503598419410879 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502970378371168 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502637612089376) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 158340413128964) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599627223007 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3018961731190848))))
  | 1, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546342916128 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599550404315 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262789954666496 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 608168593997920 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502652989718957) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599509944781) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 961938472927 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4207777708554637))))
  | 1, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502970297221184 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599512093250 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502930283549218 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3018296955125800) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4345205929801897) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4430974011537708 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3018296955125792))))
  | 1, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503531042109472 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599618996288 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1494569062011081 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502637688897568) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4217429439578176) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 285890742125058 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4502970414651131))))
  | 1, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3905327839623629 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3378593182791680 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627368941 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4262790070091282 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599509934787) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4493687513792018) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3609505931656637 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 53284454367))))
  | 1, 10 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16287 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4502637612089376 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503581793189952 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 629212725151 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502637688908068) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1484340733771776) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 168237225886052 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 115277245))))
  | 1, 11 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1208678326392057 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4335362401484435 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1412065560433154 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503546266112169 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4335362401484435) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 240809557279213) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599623027663 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1484637891826315))))
  | 1, 12 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3018961735544188 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 72572331393153 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599620864461 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627368941 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4421130483220246) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 2850690145724416) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3018961735544188 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4342832))))
  | 1, 13 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599546204224 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1198747149701249 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4421130483220246 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 72572331393153 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3018961735544188) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3009030558853380) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1494569068517115 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 1484637891826307))))
  | 1, 14 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1484672255760019 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4493668450679687 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3609505927313805) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3746987433000699))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503266901616932 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 297158054531) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 3895396669438863))))
  | 1, 15 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 168237225886060 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 40621755 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3905327769310971 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 1484637855547392) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 76818692) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3009030558853388 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 894093700056690))))
  | 2, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4272686882848378 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4431027260255612 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2860621322415224 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599591080032 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3608597273280512) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599627370495) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 1494569032238200 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4217708851129724))))
  | 2, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 961938456640 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503588889951995 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627370098 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4345259138733819) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4502673256596600) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599550551803 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4345259214241531))))
  | 2, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1494515784077481 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627365756 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 332725753563 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599627359995 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 230912744522125) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 82469144150249) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 4503599627370495 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 295821918815858))))
  | 2, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503302433041788 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 110934413 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599626813310 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4503599625207293 64) 0) 64) 0))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4145136553852284) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 4503599591091580) 64) 0)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 128) (Nat.lor (Nat.shiftLeft 3018332522824824 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4207812072488349))))
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 288 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 288 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 288 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 288 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 314
  | 7 => 199
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => (Nat.lor (Nat.shiftLeft 16930809427823811429 64) 6490513256326961306)
  | 6, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1947923507760973928 64) 1812223397557703070) 128) (Nat.lor (Nat.shiftLeft 1751180985865872896 64) 1697749067255785857)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1693397462217168309 64) 1619986244800408662) 128) (Nat.lor (Nat.shiftLeft 1579307621679471254 64) 1472068464444804281))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1434547960852658796 64) 1418981938506088476) 128) (Nat.lor (Nat.shiftLeft 1380364156667877847 64) 1310042794556105133)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1229628186278401637 64) 1179204441281586182) 128) (Nat.lor (Nat.shiftLeft 1119475688291304549 64) 1097788431314429850)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 974615095718965841 64) 939445515494955411) 128) (Nat.lor (Nat.shiftLeft 891244403181138684 64) 833214777910303706)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 766071747421814654 64) 636006548407186731) 128) (Nat.lor (Nat.shiftLeft 522313146232650073 64) 479029556734075500))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 426930392250677560 64) 389555118675645893) 128) (Nat.lor (Nat.shiftLeft 337028540515358299 64) 311842259580025469)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 264626743479939923 64) 214462517578932640) 128) (Nat.lor (Nat.shiftLeft 107216011663928705 64) 69994837214047293)))))
  | 6, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4430167893934389506 64) 4409597392874182519) 128) (Nat.lor (Nat.shiftLeft 4339586556889306850 64) 4264884590137211149)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4259290481129515485 64) 4202713512568395438) 128) (Nat.lor (Nat.shiftLeft 4038779116263046961 64) 3950001549517299607))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3780230056437084290 64) 3678201093975691822) 128) (Nat.lor (Nat.shiftLeft 3663740639160272152 64) 3561339715330203069)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3407136589646334009 64) 3337652720349076875) 128) (Nat.lor (Nat.shiftLeft 3147677615231952000 64) 3095291284932434385)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3075764860362264832 64) 3024713792442644984) 128) (Nat.lor (Nat.shiftLeft 2942020059745461802 64) 2824483314701219945)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2791308016643260389 64) 2768121025802891456) 128) (Nat.lor (Nat.shiftLeft 2569543917186566980 64) 2497270428019422463))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2438367524229282490 64) 2322166183280903472) 128) (Nat.lor (Nat.shiftLeft 2286608591414076107 64) 2267273718091713424)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2260838147672136977 64) 2093897609272585978) 128) (Nat.lor (Nat.shiftLeft 2068091366981768681 64) 2007514976425024808)))))
  | 6, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7647302010895617737 64) 7598860406182815416) 128) (Nat.lor (Nat.shiftLeft 7414274557294710946 64) 7395404322114253849)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7301141802973151076 64) 7246039099134844790) 128) (Nat.lor (Nat.shiftLeft 7162478848205218481 64) 6877924749256318573))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6812734309688381991 64) 6745985312379522740) 128) (Nat.lor (Nat.shiftLeft 6609916084076536887 64) 6497783816636387872)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6401838851407724019 64) 6257848934627552558) 128) (Nat.lor (Nat.shiftLeft 6233049273729321015 64) 6059306804235581548)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5972057034682434088 64) 5808392418158793470) 128) (Nat.lor (Nat.shiftLeft 5779540077692793411 64) 5678223392548268928)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5312935573577768463 64) 5298293789539848509) 128) (Nat.lor (Nat.shiftLeft 5195734986996074318 64) 5098552826401703908))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5038175159693499976 64) 4909389852324698717) 128) (Nat.lor (Nat.shiftLeft 4871306291403130258 64) 4802463729470851774)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4718749048725012083 64) 4672361606617715647) 128) (Nat.lor (Nat.shiftLeft 4625024147806757317 64) 4553486004281305765)))))
  | 6, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12604620751914735753 64) 12550608965472161428) 128) (Nat.lor (Nat.shiftLeft 12456377864018303894 64) 12399714798525981278)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12036693811731658745 64) 11950901698208807429) 128) (Nat.lor (Nat.shiftLeft 11736072141308341354 64) 11549731952887474481))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11432546037941457872 64) 11333259412068105566) 128) (Nat.lor (Nat.shiftLeft 11208331036863069585 64) 10950827513825336097)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10767211326781735484 64) 10420598755764409778) 128) (Nat.lor (Nat.shiftLeft 10389060024919142854 64) 10322478750353569084)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9966355944908919282 64) 9867981385431909650) 128) (Nat.lor (Nat.shiftLeft 9756387582298253495 64) 9558111284639094340)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9338567318219975577 64) 9291914137887630496) 128) (Nat.lor (Nat.shiftLeft 9177078282988860475 64) 8928262314815134531))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8627254385177144147 64) 8587608748934905269) 128) (Nat.lor (Nat.shiftLeft 8411815346623415831 64) 8275498680974289447)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8219428982421396332 64) 8185128269758350026) 128) (Nat.lor (Nat.shiftLeft 7840802412320169318 64) 7730025649419667107)))))
  | 6, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17732441817661514837 64) 17631936958668862977) 128) (Nat.lor (Nat.shiftLeft 17000326747389392236 64) 16732784004577291281)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16714065837006113809 64) 16511999011639051900) 128) (Nat.lor (Nat.shiftLeft 16248129470868384298 64) 16011564123844706418))) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15793003228167440816 64) 15292683505698070607) 128) (Nat.lor (Nat.shiftLeft 15066953970326557638 64) 15000367747988656658)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14863830767663394683 64) 14503382182818315151) 64) 14446719117341373484))) 896) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14305249272607370853 64) 14163550308564974356) 128) (Nat.lor (Nat.shiftLeft 14061516784816171883 64) 13862256200897697034)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13770461896379280571 64) 13619262447474536020) 64) 13550917929960218514)) 448) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13528724188965788330 64) 13360311945645929567) 128) (Nat.lor (Nat.shiftLeft 13296085326770782926 64) 12792408657848838419)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12733123003755994207 64) 12688463882268025211) 64) 12641328699236940783))))
  | 7, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3853049719442125389 64) 3697800953864718246) 128) (Nat.lor (Nat.shiftLeft 3506405563139850925 64) 3268716395021183686)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2967422287360633392 64) 2910132770832779561) 128) (Nat.lor (Nat.shiftLeft 2698219767325785625 64) 2682130544952737286))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2666865054355587420 64) 2601420215287725857) 128) (Nat.lor (Nat.shiftLeft 2547057079029529805 64) 2439328256867685682)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2222881906754530937 64) 2058691165342885390) 128) (Nat.lor (Nat.shiftLeft 2025866027364444257 64) 1884907760481776759)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1838576247444683218 64) 1825937043428100189) 128) (Nat.lor (Nat.shiftLeft 1703633481671556125 64) 1592823132126939080)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1340684164989175977 64) 1119336844884113383) 128) (Nat.lor (Nat.shiftLeft 990468588818375484 64) 951839957890557740))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 874747798875821950 64) 794727082048785915) 128) (Nat.lor (Nat.shiftLeft 541885896326385416 64) 488833528258549905)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 441909107870412218 64) 318898495706763341) 128) (Nat.lor (Nat.shiftLeft 283070681670141676 64) 213355674428659021)))))
  | 7, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 9570924868594800883 64) 9446741356698579926) 128) (Nat.lor (Nat.shiftLeft 8816577144923590633 64) 8789909327889198894)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 8450990250105217647 64) 8007257726760966866) 128) (Nat.lor (Nat.shiftLeft 7780122568853723533 64) 7584433993253189741))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 7352341979254545820 64) 7106880642579847915) 128) (Nat.lor (Nat.shiftLeft 7039353324202449534 64) 6935490728512574887)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6912180669668666660 64) 6596444360810015665) 128) (Nat.lor (Nat.shiftLeft 6495582847758188051 64) 6379100225075506333)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 6198089648718717142 64) 6105492833837174974) 128) (Nat.lor (Nat.shiftLeft 5985507003925019197 64) 5859919531657802487)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5819138340396532766 64) 5561730629520768793) 128) (Nat.lor (Nat.shiftLeft 5443528319144006922 64) 5428261905076937239))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5112695904592326049 64) 4967381286742339992) 128) (Nat.lor (Nat.shiftLeft 4816706433718804106 64) 4683000932074066240)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4397849592169024430 64) 4325111258678630361) 128) (Nat.lor (Nat.shiftLeft 4073997835224831592 64) 3989118947723781011)))))
  | 7, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17030538857319350507 64) 16658873467128964709) 128) (Nat.lor (Nat.shiftLeft 16279903767763813373 64) 15910895231508484641)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 15878314773519819013 64) 15791790505544545102) 128) (Nat.lor (Nat.shiftLeft 15673310637188829736 64) 15547447767309990934))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 14597572267311725125 64) 14357321275738345424) 128) (Nat.lor (Nat.shiftLeft 14252283379424469676 64) 14055768752749363570)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 13876830609785676402 64) 13523967199150040831) 128) (Nat.lor (Nat.shiftLeft 13365210214114606503 64) 13177342464691096849)))) 1024) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12798713012720020751 64) 12735484879275943628) 128) (Nat.lor (Nat.shiftLeft 12612933626722011792 64) 12282188936901028089)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11951712463509354104 64) 11827374221126547780) 128) (Nat.lor (Nat.shiftLeft 11746715169049380757 64) 11563672175506515980))) 512) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 11471767876879191698 64) 11412390125790073343) 128) (Nat.lor (Nat.shiftLeft 11131176785501802113 64) 10911632819108079600)) 256) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 10680028803550539670 64) 10520370279129795425) 128) (Nat.lor (Nat.shiftLeft 10376694255735892726 64) 10368222814823234575)))))
  | 7, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4276178290 64) 17672907639539090420) 128) (Nat.lor (Nat.shiftLeft 17332717315928845592 64) 17272892123733698802))
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 268435456 64) 0) 64) 4503599627370498)
  | 6, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16384 64) 0) 128) (Nat.lor (Nat.shiftLeft 343597383680 64) 1407374883553280)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1280 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17592186044416 64) 288230376151711744) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 0) 64) 13510798882111488))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12288 64) 50331648) 128) (Nat.lor (Nat.shiftLeft 68719476736 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1152921504606847488 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17592186044416 64) 216172782113783872) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 3298534883328) 64) 13510798882111488))))
  | 6, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 20480 64) 83886080) 128) (Nat.lor (Nat.shiftLeft 343597383680 64) 844424930131968)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1024 64) 1048576) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 144115188075855872) 64) 196608) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3298534883328) 64) 5))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4096 64) 67108864) 128) (Nat.lor (Nat.shiftLeft 274877906944 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3458764513820540928 64) 4194304) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17592186044416 64) 72057594037928000) 64) 327680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 2199023255552) 64) 9007199254740992))))
  | 6, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16384 64) 16777216) 128) (Nat.lor (Nat.shiftLeft 343597383680 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5764607523034234880 64) 4194304) 64) 12884901888)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 52776558133248 64) 0) 64) 65536) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 2199023255552) 64) 9007199254740994))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4096 64) 0) 128) (Nat.lor (Nat.shiftLeft 274877906944 64) 1125899906842624)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3458764513820541184 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 87960930222080 64) 360287970189639744) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 536870912 64) 3298534883328) 64) 18014398509481984))))
  | 6, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 20480 64) 50331648) 128) (Nat.lor (Nat.shiftLeft 343597383680 64) 281474976710656)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3458764513820541440 64) 0) 64) 21474836480)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 64) 64) 65536) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 268435456 64) 3298534883328) 64) 2))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 33554432) 128) (Nat.lor (Nat.shiftLeft 68719476736 64) 844424930131968)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 512 64) 3145728) 64) 17179869184)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 17592186044416 64) 0) 64) 262144) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 805306368 64) 1099511627776) 64) 0))))
  | 6, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 206158430208 64) 1407374883553280) 64) 1152921504606848000) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17592186044416)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 288230376151711808 64) 262144) 64) 805306368) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5497558138880 64) 13510798882111489) 64) 8192))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 33554432 64) 68719476736) 64) 844424930131968) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4294967296)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 70368744177664 64) 48) 64) 262144) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0))))
  | 6, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4096 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 1407374883553280)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1152921504606848256 64) 0) 64) 12884901888)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 52776558133248 64) 216172782113783840) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 268435456 64) 1099511627776) 64) 0))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 16384 64) 83886080) 128) (Nat.lor (Nat.shiftLeft 68719476736 64) 844424930131968)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1152921504606846976 64) 4194304) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 70368744177664 64) 288230376151711744) 64) 131072) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 268435456 64) 3298534883328) 64) 22517998136852483))))
  | 6, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4096 64) 50331648) 128) (Nat.lor (Nat.shiftLeft 343597383680 64) 1407374883553280)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 4294967296)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 327680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1073741824 64) 0) 64) 9007199254740992))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 16777216) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2305843009213694976 64) 2097152) 64) 4294967296)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 360287970189639696) 64) 196608) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 4398046511104) 64) 0))))
  | 6, 7 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12288 64) 67108864) 128) (Nat.lor (Nat.shiftLeft 206158430208 64) 1125899906842624)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1280 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 52776558133248 64) 360287970189639680) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 536870912 64) 0) 64) 3))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4096 64) 67108864) 128) (Nat.lor (Nat.shiftLeft 137438953472 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2305843009213694976 64) 5242880) 64) 12884901888)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 327680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 805306368 64) 1099511627776) 64) 9007199254740994))))
  | 6, 8 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 83886080 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 512)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 21474836480) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 288230376151711744 64) 0) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4398046511104 64) 18014398509481984) 64) 0))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 68719476736) 64) 1407374883553280) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3458764513820541952 64) 3145728) 64) 21474836480)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 52776558133248 64) 0) 64) 327680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1073741824 64) 0) 64) 4))))
  | 6, 9 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4194304 64) 17179869184) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 288230376151711744 64) 327680) 64) 0)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 16384) 128) (Nat.lor (Nat.shiftLeft 83886080 64) 0))) 640) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 3458764513820540928) 64) 4194304) 128) (Nat.lor (Nat.shiftLeft 21474836480 64) 0)) 320) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 360287970189639760 64) 0) 64) 0) 128) (Nat.lor (Nat.shiftLeft 5497558138880 64) 13510798882111488))))
  | 7, 0 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 33554432 64) 343597383680) 128) (Nat.lor (Nat.shiftLeft 0 64) 4611686018427389184)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5242880 64) 21474836480) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 216172782113783872 64) 196608) 64) 1342177280) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1099511627776 64) 4503599627370496) 64) 0))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 83886080 64) 68719476736) 64) 1407374883553280) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2305843009213694208 64) 0) 64) 4294967296)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 216172782113783824) 64) 262144) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 536870912 64) 4398046511104) 64) 4503599627370496))))
  | 7, 1 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 20480 64) 0) 128) (Nat.lor (Nat.shiftLeft 274877906944 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1152921504606847488 64) 0) 64) 12884901888)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 360287970189639712) 64) 131072) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 268435456 64) 3298534883328) 64) 18014398509481989))) 832) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 12288 64) 67108864) 128) (Nat.lor (Nat.shiftLeft 137438953472 64) 1125899906842624)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5764607523034234880 64) 5242880) 64) 17179869184)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 70368744177664 64) 360287970189639728) 64) 65536) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 1099511627776) 64) 0))))
  | 7, 2 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 50331648 64) 0) 128) (Nat.lor (Nat.shiftLeft 1125899906842624 64) 4611686018427387904)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4194304 64) 21474836480) 64) 17592186044416)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 216172782113783872 64) 196608) 64) 805306368) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5497558138880 64) 22517998136852484) 64) 0))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 844424930131968) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5764607523034236160 64) 3145728) 64) 12884901888)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 360287970189639728) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 536870912 64) 1099511627776) 64) 22517998136852482))))
  | 7, 3 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 206158430208 64) 1125899906842624) 64) 1024) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1048576 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 144115188075855920 64) 262144) 64) 1073741824) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5497558138880 64) 0) 64) 16384))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 274877906944) 64) 1125899906842624) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 5764607523034235392 64) 5242880) 64) 21474836480)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 16) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 3298534883328) 64) 22517998136852483))))
  | 7, 4 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 67108864 64) 274877906944) 128) (Nat.lor (Nat.shiftLeft 0 64) 4611686018427388672)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17592186044416)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 144115188075855888 64) 262144) 64) 268435456) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 3298534883328 64) 22517998136852484) 64) 8192))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 50331648 64) 68719476736) 64) 1125899906842624) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 17179869184)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 144115188075855952) 64) 327680) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 9007199254740997))))
  | 7, 5 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 67108864 64) 0) 128) (Nat.lor (Nat.shiftLeft 0 64) 0)) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 0) 64) 0)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 288230376151711744 64) 0) 64) 1073741824) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4398046511104 64) 4) 64) 16384))) 768) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0 64) 274877906944) 64) 0) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1024 64) 3145728) 64) 17179869184)) 384) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 87960930222080 64) 360287970189639680) 64) 262144) 192) (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1342177280 64) 4398046511104) 64) 0))))
  | 7, 6 => (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 262144 64) 268435456) 128) (Nat.lor (Nat.shiftLeft 0 64) 18014398509481988))
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760) 128) (Nat.lor (Nat.shiftLeft 4294901760 64) 4294901760)), 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 538 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 528 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 538 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))) (range_split (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)) (range_split (range_split z6_464 z6_480) (range_split z6_496 (range_split z6_512 z6_528))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 439 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 439 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 36 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 36 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [11, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end Archive_aux

theorem Archive :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267861718166240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨Archive_aux.upper, Archive_aux.lower⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace DualTransfer
def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

def dualGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < L)) then ⟨GateOp.or, g.inputs⟩ else ⟨GateOp.and, []⟩
  | GateOp.or =>
      ⟨GateOp.and, g.inputs.filter (fun i => decide (i < L))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < L then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | op => ⟨op, g.inputs⟩

def dualGates (L : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGate L g :: dualGates (L + 1) gs

theorem dualGates_length (L : ℕ) (gs : List Gate) : (dualGates L gs).length = gs.length := by
  induction gs generalizing L with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dualGate_ok (L : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate L g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGate L g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr (Or.inl rfl), hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => exact ⟨Or.inr (Or.inl rfl), by simp⟩
    | cons i rest =>
      dsimp only
      split
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩

theorem dualGates_ok (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok L g (hgs g (by simp))
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

theorem getD_map_not (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (w.map (!·)).getD i false = !(w.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
  simp

theorem dualGate_and_all (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = true) :
    (l.map fun i => (w.map (!·)).getD i false).any id = !(l.map fun i => w.getD i false).all id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [getD_map_not w i hall.1, ih hall.2]
    cases w.getD i false <;> cases (l.map fun k => w.getD k false).all id <;> rfl

theorem dualGate_and_oob (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = false) :
    (l.map fun i => w.getD i false).all id = false := by
  induction l with
  | nil => simp at hall
  | cons i l ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    by_cases hlt : i < w.length
    · simp only [List.all_cons, decide_eq_true hlt, Bool.true_and] at hall
      rw [ih hall, Bool.and_false]
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      rw [hwi, Bool.false_and]

theorem dualGate_or_aux (w : List Bool) (l : List ℕ) :
    ((l.filter (fun i => decide (i < w.length))).map fun i => (w.map (!·)).getD i false).all id =
      !(l.map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hlt : i < w.length
    · simp only [List.filter_cons, decide_eq_true hlt, ite_true, List.map_cons, List.all_cons, List.any_cons, id_eq]
      rw [getD_map_not w i hlt, ih]
      cases w.getD i false <;> cases (l.map fun k => w.getD k false).any id <;> rfl
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      simp only [List.filter_cons, decide_eq_false hlt, List.map_cons, List.any_cons, id_eq]
      rw [hwi, Bool.false_or]
      exact ih

theorem dualGate_eval (w : List Bool) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · rename_i hall
      exact dualGate_and_all w g.inputs hall
    · rename_i hall
      have hfalse : g.inputs.all (fun i => decide (i < w.length)) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [GateOp.eval, List.map_nil, List.all_nil, dualGate_and_oob w g.inputs hfalse, Bool.not_false]
  · unfold dualGate; rw [h]; dsimp only
    exact dualGate_or_aux w g.inputs
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i rest =>
      dsimp only
      split
      · rename_i hlt
        simp only [GateOp.eval, List.map_cons, List.headD_cons, getD_map_not w i hlt, Bool.not_not]
      · rename_i hlt
        have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
        simp only [GateOp.eval, List.map_cons, List.headD_cons]
        rw [hwi]; rfl

theorem dualGates_wires (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    ∀ w : List Bool,
      wiresFrom (dualGates w.length gs) (w.map (!·)) = (wiresFrom gs w).map (!·) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g' hx => hgs g' (by simp [hx])
    change wiresFrom (dualGates (w.length + 1) gs)
      (w.map (!·) ++ [(dualGate w.length g).op.eval
        ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)]) =
      (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).map (!·)
    rw [dualGate_eval w g hg]
    have hstep : w.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => w.getD i false))] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by simp
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    rw [← hlen]
    exact ih hrest _

theorem wiresFrom_length (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]; simp; omega

theorem dual_size {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have he := hev x0
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    rw [hdef] at he
    exact Bool.noConfusion (he.trans hx0)
  refine ⟨⟨dualGates n C.gates, C.output⟩, dualGates_ok n C.gates hfan, ?_, ?_⟩
  · simpa [Circuit.size, dualGates_length] using hsz
  · intro x
    let y : Fin n → Bool := fun i => !x i
    have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [y]
    have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
        (C.wires (List.ofFn y)).map (!·) := by
      change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
      rw [hxy]
      have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
      rw [hdg]
      exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
    have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn y)).length = _
      rw [wiresFrom_length]; simp
    change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
    rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
    exact congrArg (!·) (hev y)


end DualTransfer

namespace Restrict
abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg; subst hg; simp [Ok]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg; subst hg; simp [Ok]
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg; subst hg; simp [Ok]
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

theorem simplify_const (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (b : Bool)
    (hand : op = GateOp.and → b = false) (hor : op = GateOp.or → b = true)
    (hc : Sum.inl b ∈ ins) : ∃ c, (simplify op m ins).2 = Sum.inl c := by
  rcases hop with rfl | rfl | rfl
  · have := hand rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpAnd]
  · have := hor rfl
    subst this
    rcases ins with _ | ⟨a, _ | ⟨d, _ | ⟨e, l⟩⟩⟩ <;> (try cases a) <;> (try cases d) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨d, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem elimStep_none (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (c : Bool) (hc : acc.1.getD k (Sum.inl false) = Sum.inl c) :
    (elimStep n acc g).2.length = acc.2.length := by
  have hnone : (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
    apply simplify_count
    · exact hg.1.1
    · simpa using hg.1.2
    · intro h; simpa using hg.2 h
    · exact ⟨c, List.mem_map.2 ⟨k, hk, hc⟩⟩
  show (acc.2 ++ (simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
  rw [hnone]; simp

def fixBit (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem elimStep_const (n : ℕ) (acc : List Stat × List Gate) (g : Gate) (hg : NOk g) (k : ℕ)
    (hk : k ∈ g.inputs) (hc : acc.1.getD k (Sum.inl false) = Sum.inl (fixBit g)) :
    ∃ c, (elimStep n acc g).1.getD acc.1.length (Sum.inl false) = Sum.inl c := by
  have e : (elimStep n acc g).1.getD acc.1.length (Sum.inl false)
      = (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2 := getD_snoc_eq _ _ _
  rw [e]
  apply simplify_const _ _ _ hg.1.1 (by simpa using hg.1.2) (fun h => by simpa using hg.2 h)
    (fixBit g)
  · intro h; simp [fixBit, h]
  · intro h; simp [fixBit, h]
  · exact List.mem_map.2 ⟨k, hk, hc⟩

theorem suppsFrom_append {n : ℕ} (pre post : List Gate) (L : List (Finset (Fin n))) :
    suppsFrom (pre ++ post) L = suppsFrom post (suppsFrom pre L) := by
  simp [suppsFrom, List.foldl_append]

theorem length_suppsFrom {n : ℕ} (gs : List Gate) : ∀ L : List (Finset (Fin n)),
    (suppsFrom gs L).length = L.length + gs.length := by
  induction gs with
  | nil => intro L; rfl
  | cons g gs ih =>
    intro L
    have h : suppsFrom (g :: gs) L = suppsFrom gs (L ++ [gateSupp L g]) := rfl
    rw [h, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem supp_noreadD (n : ℕ) (D : ℕ → Prop) (gs : List Gate) :
    ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, ∀ a ∈ g.inputs, ¬ D a) → (∀ j : ℕ, ¬ D j → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, ¬ D j → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (hno g List.mem_cons_self a ha) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem two_saved (n : ℕ) (gs : List Gate) (hnok : ∀ g ∈ gs, NOk g) (o : ℕ)
    (hdep : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD o ∅)
    (hout : ∀ b c, (elim n gs (initStats n b, [])).1.getD o (Sum.inl false) ≠ Sum.inl c) :
    ∃ b, (elim n gs (initStats n b, [])).2.length + 2 ≤ gs.length := by
  have hon : o ≠ n := by
    intro e
    apply hout false false
    rw [e, elim_getD n n _ gs _ (by simp [initStats])]
    exact initStats_last n false
  by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
  swap
  · exfalso
    push Not at hread
    exact supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) o hon hdep
  obtain ⟨g, hg, hng⟩ := hread
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have hgn : NOk g := hnok g hg
  have hpren : ∀ g' ∈ pre, NOk g' := fun g' h => hnok g' (List.mem_append_left _ h)
  have hpostn : ∀ g' ∈ post, NOk g' :=
    fun g' h => hnok g' (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hsplit : ∀ b, elim n (pre ++ g :: post) (initStats n b, [])
      = elim n post (elimStep n (elim n pre (initStats n b, [])) g) :=
    fun b => by rw [elim_append, elim_cons]
  have hAn : ∀ b, (elim n pre (initStats n b, [])).1.getD n (Sum.inl false) = Sum.inl b := by
    intro b
    rw [elim_getD n n _ pre _ (by simp [initStats])]
    exact initStats_last n b
  have hAl : ∀ b, (elim n pre (initStats n b, [])).1.length = n + 1 + pre.length := by
    intro b
    rw [elim_fst_len]
    simp [initStats]
  have hA2 : ∀ b, (elim n pre (initStats n b, [])).2.length ≤ 0 + pre.length :=
    fun b => elim_len n pre (initStats n b, [])
  have hB2 := fun b => elimStep_none n (elim n pre (initStats n b, [])) g hgn n hng b (hAn b)
  have hBl : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.length
      = n + 1 + pre.length + 1 := by
    intro b
    simp [elimStep, hAl b]
  have hBn : ∀ b, (elimStep n (elim n pre (initStats n b, [])) g).1.getD n (Sum.inl false)
      = Sum.inl b := by
    intro b
    show ((elim n pre (initStats n b, [])).1 ++ [_]).getD n _ = _
    rw [getD_snoc_ne _ _ _ _ (by rw [hAl b]; omega)]
    exact hAn b
  have hF := fun b => elim_len n post (elimStep n (elim n pre (initStats n b, [])) g)
  have hlen : (pre ++ g :: post).length = pre.length + post.length + 1 := by
    simp only [List.length_append, List.length_cons]; omega
  by_cases h1 : ∃ g' ∈ pre, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 : (elim n pre (initStats n false, [])).2.length + 1 ≤ 0 + pre.length :=
      elim_len_lt n n pre (initStats n false, []) hpren (by simp [initStats])
        ⟨false, initStats_last n false⟩ h1
    have := hF false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  by_cases h2 : ∃ g' ∈ post, n ∈ g'.inputs
  · refine ⟨false, ?_⟩
    have a1 := elim_len_lt n n post (elimStep n (elim n pre (initStats n false, [])) g) hpostn
      (by rw [hBl]; omega) ⟨false, hBn false⟩ h2
    have := hA2 false
    have := hB2 false
    rw [hsplit, hlen]
    omega
  obtain ⟨c, hc⟩ := elimStep_const n (elim n pre (initStats n (fixBit g), [])) g hgn n hng
    (hAn (fixBit g))
  rw [hAl (fixBit g)] at hc
  refine ⟨fixBit g, ?_⟩
  by_cases h3 : ∃ g' ∈ post, (n + 1 + pre.length) ∈ g'.inputs
  · have a1 := elim_len_lt n (n + 1 + pre.length) post
      (elimStep n (elim n pre (initStats n (fixBit g), [])) g) hpostn
      (by rw [hBl]; omega) ⟨c, hc⟩ h3
    have := hA2 (fixBit g)
    have := hB2 (fixBit g)
    rw [hsplit, hlen]
    omega
  · exfalso
    have hom : o ≠ n + 1 + pre.length := by
      intro e
      apply hout (fixBit g) c
      rw [hsplit, e, elim_getD n _ _ post _ (by rw [hBl]; omega)]
      exact hc
    push Not at h1 h2 h3
    have hs : suppsFrom (pre ++ g :: post) (inputSupps (n + 1))
        = suppsFrom post (suppsFrom pre (inputSupps (n + 1))
          ++ [gateSupp (suppsFrom pre (inputSupps (n + 1))) g]) := by
      rw [suppsFrom_append]; rfl
    rw [hs] at hdep
    have hL := supp_noread n pre (inputSupps (n + 1)) h1 (inputSupps_noread n)
    have hLl : (suppsFrom pre (inputSupps (n + 1))).length = n + 1 + pre.length := by
      rw [length_suppsFrom]
      simp [inputSupps]
    refine supp_noreadD n (fun j => j = n ∨ j = n + 1 + pre.length) post _ ?_ ?_ o
      (by simp [hon, hom]) hdep
    · intro g' hg' a ha hD
      rcases hD with rfl | rfl
      · exact h2 g' hg' ha
      · exact h3 g' hg' ha
    · intro j hj
      have hj' : j ≠ n ∧ j ≠ n + 1 + pre.length := by
        constructor
        · exact fun e => hj (Or.inl e)
        · exact fun e => hj (Or.inr e)
      rw [getD_snoc_ne _ _ _ _ (by rw [hLl]; exact hj'.2)]
      exact hL j hj'.1

theorem gate_elim_two (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∀ b : Bool, ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ (b : Bool) (s' : ℕ), s' + 2 ≤ s ∧
      HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hl : gs.length = C.gates.length := by simp [hgs]
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  have hinv : ∀ (b : Bool) (y : Fin n → Bool),
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool)))
        (elim n gs (initStats n b, [])) := by
    intro b y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ (b : Bool) (y : Fin n → Bool),
      statVal (wiresFrom (elim n gs (initStats n b, [])).2 (List.ofFn y))
        ((elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro b y
    rw [((hinv b y).2 C.output).2, hevg]
  have hout : ∀ b c,
      (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) ≠ Sum.inl c := by
    intro b c hst
    obtain ⟨y, y', hne⟩ := hnc b
    apply hne
    rw [← hval b y, ← hval b y', hst]; rfl
  have hsupp : Fin.last n ∈ (suppsFrom gs (inputSupps (n + 1))).getD C.output ∅ := by
    by_contra hns
    obtain ⟨x, hx⟩ := hdep
    apply hx
    have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hevg, ← hevg]
    exact hag
  obtain ⟨b, hb⟩ := two_saved n gs hnok C.output hsupp hout
  cases hst : (elim n gs (initStats n b, [])).1.getD C.output (Sum.inl false) with
  | inl c => exact absurd hst (hout b c)
  | inr j =>
    refine ⟨b, (elim n gs (initStats n b, [])).2.length, by omega,
      ⟨(elim n gs (initStats n b, [])).2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval b y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

theorem snoc_swap (n : ℕ) (p : Fin (n + 1)) (x : Fin (n + 1) → Bool) (b : Bool) :
    (Fin.snoc (fun j : Fin n => x (Equiv.swap p (Fin.last n) j.castSucc)) b :
        Fin (n + 1) → Bool) ∘ (Equiv.swap p (Fin.last n))
      = Function.update x p b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j = p
  · subst hj
    rw [Equiv.swap_apply_left, Fin.snoc_last, Function.update_self]
  · have hl : Equiv.swap p (Fin.last n) j ≠ Fin.last n := by
      intro e
      apply hj
      have := congrArg (Equiv.swap p (Fin.last n)) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hl
    rw [← ht, Fin.snoc_castSucc, ht, Equiv.swap_apply_self, Function.update_of_ne hj]

theorem one_gate_at (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (p : Fin (n + 1)) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ x y : Fin (n + 1) → Bool,
      f (Function.update x p b) ≠ f (Function.update y p b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s' : ℕ, s' + 1 ≤ s ∧
      HasCircuitSize (n + 1) (fun x => f (Function.update x p b)) s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := relabel_size (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n)))
        ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨x, y, hxy⟩ := hnc
    refine ⟨fun j => x (σ j.castSucc), fun j => y (σ j.castSucc), ?_⟩
    simp only
    rw [snoc_swap, snoc_swap]
    exact hxy
  obtain ⟨s', hs, h'⟩ := gate_elim_one n _ b s hdep' hnc' hg
  refine ⟨s', hs, ?_⟩
  have h'' := relabel_size (fun j : Fin n => σ j.castSucc) _ s' h'
  have e : (fun x : Fin (n + 1) → Bool =>
      (fun y : Fin n → Bool => (fun x => f (x ∘ σ)) (Fin.snoc y b))
        (x ∘ fun j : Fin n => σ j.castSucc))
      = fun x => f (Function.update x p b) := by
    funext x
    simp only
    exact congrArg f (snoc_swap n p x b)
  rw [e] at h''
  exact h''


end Restrict

def seven (x : Fin 7 → Bool) := ((16918027949813852352 * 2 ^ 64 + 16918027915454113984) : Nat).testBit (tableIndex x)
def six (x : Fin 6 → Bool) := (17917826929649051784 : Nat).testBit (tableIndex x)
def index : Fin 7 → Fin 6 := ![2, 0, 1, 3, 4, 5, 0]
def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : HasCircuitSize 7 seven 11 :=
  ⟨witness, by simp [witness,FanInTwo], by decide, by decide +kernel⟩

theorem lower (s : Nat) (h : HasCircuitSize 7 seven s) : 11 ≤ s := by
  have dep : ∃ x : Fin 7 → Bool,
      seven (Function.update x 6 (!(x 6))) ≠ seven x :=
    ⟨![true, true, false, false, false, true, false], by decide +kernel⟩
  have varies : ∃ x y : Fin 7 → Bool,
      seven (Function.update x 6 true) ≠ seven (Function.update y 6 true) :=
    ⟨fun _ => false, fun _ => true, by decide +kernel⟩
  obtain ⟨q, hq, smaller⟩ := Restrict.one_gate_at 6 seven 6 true s dep varies h
  have bound := Restrict.relabel_size index _ q smaller
  change HasCircuitSize 6 (fun x => seven (Function.update (x ∘ index) 6 true)) q at bound
  have recover : (fun x : Fin 6 → Bool => seven (Function.update (x ∘ index) 6 true)) = six := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 6 → Bool,
      seven (Function.update (y ∘ index) 6 true) = six y) x
  rw [recover] at bound
  let originalSix : (Fin 6 → Bool) → Bool := fun x => (17215267861718166240 : Nat).testBit (tableIndex x)
  have restore : (fun x : Fin 6 → Bool => !(six (fun j => !x j))) = originalSix := by
    funext x
    exact (by decide +kernel : ∀ y : Fin 6 → Bool, (!(six (fun j => !y j))) = originalSix y) x
  have dualBound := DualTransfer.dual_size six ⟨fun _ => true, by decide +kernel⟩ q bound
  rw [restore] at dualBound
  have low := Archive.2 q dualBound
  omega
end PEqualNP.Outside.L_meta_114785

theorem PEqualNP.Outside.L_meta_114785 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit (Nat.lor (Nat.shiftLeft 16918027949813852352 64) 16918027915454113984) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit (Nat.lor (Nat.shiftLeft 16918027949813852352 64) 16918027915454113984) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  change PEqualNP.MetaComplexity.HasCircuitSize 7 PEqualNP.Outside.L_meta_114785.seven s at h
  have lower := PEqualNP.Outside.L_meta_114785.lower s h
  refine ⟨PEqualNP.Outside.L_meta_114785.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_114785.witness]
  · have size : PEqualNP.Outside.L_meta_114785.witness.size = 11 := by decide
    exact size.le.trans lower
  · change ∀ x : Fin 7 → Bool, PEqualNP.Outside.L_meta_114785.witness.eval (List.ofFn x) = PEqualNP.Outside.L_meta_114785.seven x
    decide +kernel
