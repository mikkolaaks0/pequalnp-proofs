import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127193__k13.Free
-- Live-state verification engine adapted from MiguelTorresPerez, L-meta-127618, PR 141911.
-- Apache-2.0. All state, projection and hint data here are new.
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def readStateTail (dict : List (List Nat)) (scale : Nat) : List Nat → List Nat × List Nat
  | [] => ([],[])
  | a :: as => if a = 0 then ([],as) else
    let t := readStateTail dict scale as
    ((get16D dict (a-1) * scale) :: t.1,t.2)
def readStates (dict : List (List Nat)) (scale : Nat) : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, prev, a :: as =>
    let hit := readStateTail dict scale as
    let row := prev.take a ++ hit.1
    row :: readStates dict scale n row hit.2


def chooseCode (sym : List (List Nat)) (bits first start offset : Nat) :
    List Nat → Nat × Nat
  | [] => (0,0)
  | c :: cs =>
    let t := 2*start + bits % 2
    if Nat.ble first t && Nat.blt t (first+c) then
      (get16D sym (offset+t-first),bits / 2)
    else chooseCode sym (bits/2) (2*(first+c)) t (offset+c) cs
def decodeHuff (counts : List Nat) (sym : List (List Nat)) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, bits =>
    let result := chooseCode sym bits 0 0 0 counts
    result.1 :: decodeHuff counts sym k result.2
def huffFrames (counts : List Nat) (sym : List (List Nat)) (data : List (Nat × Nat)) : List Nat :=
  data.flatMap (fun p => decodeHuff counts sym p.1 p.2)

def groups (k : Nat) (xs : List α) : List (List α) :=
  match k with
  | 0 => []
  | n+1 => xs.take 16 :: groups n (xs.drop 16)


def a4w61442_T : Nat := 0xf002f002f002f002
def a4w61442_R : List Nat := [0,1,2,3]
def a4w61442_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
theorem a4w61442_B : baseOK a4w61442_T a4w61442_R a4w61442_E = true := by decide +kernel
def a4w61442_Z : List SliceD := []
theorem a4w61442_Z_ok : ∀ s ∈ a4w61442_Z, SliceProp true a4w61442_R a4w61442_T s := fun _ h => by cases h
def a4w61442_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w61442_t : Tabs := (a4w61442_C.map (mkCut true a4w61442_Z),[],[[],[2]],[1,12,13,14,15],[0,2,3,4,5,6,7,8,9,10,11])
set_option maxHeartbeats 0 in
theorem a4w61442_tp : TabsP true a4w61442_R a4w61442_T a4w61442_t := mkTabsP (cutsGood a4w61442_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w61442_PM : List Nat := [2,4096,8192,0x4000,0x8000]
def a4w61442_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,2048]
def a4w61442_C16 := toC16 a4w61442_t.cuts
def a4w61442_K16 := toC16 (a4w61442_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w61442_cfg : DagCfg true a4w61442_R a4w61442_T a4w61442_E a4w61442_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff a4w61442_PM a4w61442_QM a4w61442_C16 a4w61442_K16 := mkDagCfg a4w61442_B a4w61442_tp (by decide +kernel)
def a4w61442_dict : List (List Nat) := [[0xf0f0,0xff00,0xcccc,0xaaaa,8738,242,34,250,0x3232,0xa2a2,0xff0c,0xf2f2,170,204,0x8888,0xfcfc],[0xeeee,0xfafa]]
def a4w61442_palS : List (List Nat) := [[0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15],[16,17,18]]
def a4w61442_palH : List (List Nat) := [[0,7,2,6,3,1,11,12,13,5,4,8,9,17,10,15]]
def a4w61442_d1_0 : List (List Nat) := readStates a4w61442_dict 281479271743489 1 [] (decHints a4w61442_palS 4 [352])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w61442_l1_0 : LevelN true a4w61442_T 1 a4w61442_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w61442_palH 0 []) a4w61442_cfg (LevelN_nil true a4w61442_T 0) rfl rfl (by decide +kernel)
def a4w61442_d1 : List (List Nat) := a4w61442_d1_0
theorem a4w61442_l1 : LevelN true a4w61442_T 1 a4w61442_d1 := a4w61442_l1_0
def a4w61442_x1 := toC16 a4w61442_d1
theorem a4w61442_n1 : 1 = a4w61442_d1.length := by decide +kernel
def a4w61442_d2_0 : List (List Nat) := readStates a4w61442_dict 281479271743489 7 [] (decHints a4w61442_palS 35 [0x21500148002170,0xb130021a00219,8625])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w61442_l2_0 : LevelN true a4w61442_T 2 a4w61442_d2_0 :=
  levelStep_fast (nl := 1) (nx := a4w61442_x1) (decHints a4w61442_palH 1 [0]) a4w61442_cfg a4w61442_l1 a4w61442_n1 rfl (by decide +kernel)
def a4w61442_d2 : List (List Nat) := a4w61442_d2_0
theorem a4w61442_l2 : LevelN true a4w61442_T 2 a4w61442_d2 := a4w61442_l2_0
def a4w61442_x2 := toC16 a4w61442_d2
theorem a4w61442_n2 : 7 = a4w61442_d2.length := by decide +kernel
def a4w61442_d3_0 : List (List Nat) := readStates a4w61442_dict 281479271743489 9 [] (decHints a4w61442_palS 50 [0x5002133b002142b0,0x4b00211021410213,0x16b40025b1300213,0x27b1102])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w61442_l3_0 : LevelN true a4w61442_T 3 a4w61442_d3_0 :=
  levelStep_fast (nl := 7) (nx := a4w61442_x2) (decHints a4w61442_palH 12 [0x542120813760]) a4w61442_cfg a4w61442_l2 a4w61442_n2 rfl (by decide +kernel)
def a4w61442_d3 : List (List Nat) := a4w61442_d3_0
theorem a4w61442_l3 : LevelN true a4w61442_T 3 a4w61442_d3 := a4w61442_l3_0
def a4w61442_x3 := toC16 a4w61442_d3
theorem a4w61442_n3 : 9 = a4w61442_d3.length := by decide +kernel
def a4w61442_d4_0 : List (List Nat) := readStates a4w61442_dict 281479271743489 1 [] (decHints a4w61442_palS 6 [0x21430])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w61442_l4_0 : LevelN true a4w61442_T 4 a4w61442_d4_0 :=
  levelStep_fast (nl := 9) (nx := a4w61442_x3) (decHints a4w61442_palH 13 [0xb3b302b1b0ba4219,84]) a4w61442_cfg a4w61442_l3 a4w61442_n3 rfl (by decide +kernel)
def a4w61442_d4 : List (List Nat) := a4w61442_d4_0
theorem a4w61442_l4 : LevelN true a4w61442_T 4 a4w61442_d4 := a4w61442_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w61442_L : LowN true a4w61442_R a4w61442_T 5 := lowSearch a4w61442_B a4w61442_l4 (by decide +kernel)

def a4w35066_T : Nat := 0x88fa88fa88fa88fa
def a4w35066_R : List Nat := [0,1,2,3]
def a4w35066_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem a4w35066_B : baseOK a4w35066_T a4w35066_R a4w35066_E = true := by decide +kernel
def a4w35066_Z : List SliceD := []
theorem a4w35066_Z_ok : ∀ s ∈ a4w35066_Z, SliceProp true a4w35066_R a4w35066_T s := fun _ h => by cases h
def a4w35066_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w35066_t : Tabs := (a4w35066_C.map (mkCut true a4w35066_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem a4w35066_tp : TabsP true a4w35066_R a4w35066_T a4w35066_t := mkTabsP (cutsGood a4w35066_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w35066_PM : List Nat := [2,8,16,32,64,128,2048,0x8000]
def a4w35066_QM : List Nat := [1,4,256,512,1024,4096,8192,0x4000]
def a4w35066_C16 := toC16 a4w35066_t.cuts
def a4w35066_K16 := toC16 (a4w35066_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w35066_cfg : DagCfg true a4w35066_R a4w35066_T a4w35066_E a4w35066_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff a4w35066_PM a4w35066_QM a4w35066_C16 a4w35066_K16 := mkDagCfg a4w35066_B a4w35066_tp (by decide +kernel)
def a4w35066_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00]]
def a4w35066_palS : List (List Nat) := [[0,1,2,3,4]]
def a4w35066_palH : List (List Nat) := []
def a4w35066_d3_0 : List (List Nat) := readStates a4w35066_dict 281479271743489 1 [] (decHints a4w35066_palS 6 [0x43210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w35066_l3_0 : LevelN true a4w35066_T 3 a4w35066_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w35066_palH 0 []) a4w35066_cfg (LevelN_nil true a4w35066_T 2) rfl rfl (by decide +kernel)
def a4w35066_d3 : List (List Nat) := a4w35066_d3_0
theorem a4w35066_l3 : LevelN true a4w35066_T 3 a4w35066_d3 := a4w35066_l3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w35066_L : LowN true a4w35066_R a4w35066_T 4 := lowSearch a4w35066_B a4w35066_l3 (by decide +kernel)

def a4w36350_T : Nat := 0x8dfe8dfe8dfe8dfe
def a4w36350_R : List Nat := [0,1,2,3]
def a4w36350_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem a4w36350_B : baseOK a4w36350_T a4w36350_R a4w36350_E = true := by decide +kernel
def a4w36350_Z : List SliceD := []
theorem a4w36350_Z_ok : ∀ s ∈ a4w36350_Z, SliceProp true a4w36350_R a4w36350_T s := fun _ h => by cases h
def a4w36350_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w36350_t : Tabs := (a4w36350_C.map (mkCut true a4w36350_Z),[],[[]],[1,2,3,4,5,6,7,8,10,11,15],[0,9,12,13,14])
set_option maxHeartbeats 0 in
theorem a4w36350_tp : TabsP true a4w36350_R a4w36350_T a4w36350_t := mkTabsP (cutsGood a4w36350_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w36350_PM : List Nat := [2,4,8,16,32,64,128,256,1024,2048,0x8000]
def a4w36350_QM : List Nat := [1,512,4096,8192,0x4000]
def a4w36350_C16 := toC16 a4w36350_t.cuts
def a4w36350_K16 := toC16 (a4w36350_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w36350_cfg : DagCfg true a4w36350_R a4w36350_T a4w36350_E a4w36350_t 0 0 31 11 5 32 0x4210842108421 0x7fffffffffffff a4w36350_PM a4w36350_QM a4w36350_C16 a4w36350_K16 := mkDagCfg a4w36350_B a4w36350_tp (by decide +kernel)
def a4w36350_dict : List (List Nat) := [[0xff00,0xcccc,0xaaaa,0xf0f0,0xfafa,0x5050,8738,0x7700,0x8888,0x5500,0xeeee,0x8c8c,0x3300,0xffcc,0xfcfc,0x88cc],[3084,0xdcdc,0xaa00,0x4444,204,0xaeae,0x7272,0xaaee,0xf000,0xcc00,0xf2f2,2570,3840,0x3030,240,0x7300],[0xccee,0xff0c,170,0x7070,0xaafa,0xf300,0xbaba,0xffaa,0xf0fc,0xfefe,0xff88,0xccfc,0x50f0,0xcc0c,0xaa22,0xa0a0],[0xfff0,0xc0c0,0x8a8a,0xf030,0xa2a2,0xcc44,0xaa0a,0xf0fa,0xff8c,0xddcc,0xd0d0,0x5000,0xf8f8,0xf050,0xfafe,0xfa00],[1028,0x50fa,0xccfe,250,0x3232,0x4040,0xff50,0xaf00,0xfaf0,0x7232,0x55aa,0xf8fc,0xff04,0x8c0c,0x8ccc,0xc8c8],[0xfffa,0x7704,0x50dc,8942,0x7744,0x888c,0xfaba,4080,8874,0x2a2a,0x33cc,0x3c3c,0x4400,0x44cc,0x5010,0xcc8c],[0xccdc,0xdccc,0xeaea,0xeeaa,0xfaaa,0x50d0,0xdcfc,0x5454,0x5544,0x5550,0x5a5a,0x6666,0x7030,0x8800,0x88aa,0xa8a8],[0xff0a,0xfaf2,0xaa88,0xaaa0,0xc8cc,0xcc04,0xfb00,0xcdcc,0xafaa,0xbb00,0xbbaa,80,1280,4112,0x72fe,0x72f2],[0x72fa,0x7676,0x8c04,0xd8dc,0xbebe,0x4e4e,0x5054,0x5070,0x7050,0x70f0,0x7f00,0x8a0a,0x8aaa,0xa222,0xa2aa,0xaa02],[0xaa2a,0xaa8a,0xaaa2,0xcc4c,0xccc4,0xd050,0xd0f0,0xd8d8,0xf010,0xf070,0xf0b0,0xf0d0,0xf700,0xff08,0xff80,0xf0f2],[0xf0f4,0xf0f8,0xf0fe,0xf2f0,0xf2fa,0xf8f0,0xf8fa,0xfa32,0xfa50,0xfaf8,0xccce,0xccec,0xdddc,0xaaae,0xaaba,0xaaea],[0xaafe,0xaeaa,0xaeee,0xbaaa,0xbafa,10,12,34,48,68,136,160,192,238,252,514],[768,2056,2560,2730,3072,3276,3598,3850,3852,4352,8224,8704,0x3000,0x30f0,0x3322,0x3330],[0x3f00,0x4c4c,0x5f00,0x8080,0xa000,0xa0aa,0xa0f0,0xb0b0,0xc000,0xc0cc,0xc0f0,0xc4c4,0xcc88,0xccc0,0xcece,0xcf00],[0xcfcc,0xdd00,0xe0e0,0xecec,0xee00,0xeecc,0xf0a0,0xf0c0,0xf3f0,0xf4f4,0xf500,0xf5f0,0xfc00,0xfccc,0xfcf0,0xff22],[0xff30,0xff44,0xffa0,0xffc0,0xffee,0xfffc]]
def a4w36350_palS : List (List Nat) := [[0,1,2,4,3,5,11,14,6,15,18,9,8,10,27,22],[12,34,25,16,26,19,40,41,24,42,43,38,20,33,39,49],[44,37,56,57,7,46,23,13,52,58,48,50,32,63,51,59],[30,47,61,62,21,17,36,29,71,53,54,55,64,72,73,65],[76,77,78,79,35,28,45,81,74,82,83,84,75,66,67,85],[86,87,68,89,90,69,70,93,80,94,60,96,97,98,99,100],[101,103,104,105,106,110,111,112,113,114,115,116,119,121,122,123],[31,127,128,129,130,131,132,133,88,91,92,134,95,135,136,102],[107,108,109,137,138,139,140,141,142,143,144,145,146,147,117,118],[148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163],[164,165,166,167,168,169,170,171,172,120,173,174,175,176,177,178],[179,180,181,182,183,184,185,186,124,187,188,189,190,191,192,193],[125,194,195,196,197,198,199,200,201,126,202,203,204,205,206,207],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223],[224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],[240,241,242,243,244,245,246]]
def a4w36350_palH : List (List Nat) := [[287,99,319,3,4,59,24,53,65,61,40,1,0,12,239,195],[2,5,67,19,7,30,44,8,6,38,18,22,23,25,27,41],[55,262,119,78,120,9,49,66,51,57,54,20,35,16,360,266],[243,131,301,231,306,72,212,218,107,345,273,116,178,14,48,64],[21,26,58,46,62,29,28,10,11,60,42,15,297,298,290,328],[333,353,247,292,280,278,203,362,368,315,145,284,111,342,163,114],[93,122,134,140,165,36,13,47,39,34,32,50,52,17,31,33],[37,43,141,192,332,153,379,68,217,89,146,149,185,186,199,63],[45,147,240,359,244,92,100,98,304,194,380,86,70,69,83,90],[220,113,343,221,138,346,210,150,183,190,197,198,200,174,126,77],[56,110,97,136,104,151,152,237,265,327,329,331,79,109,193,246],[351,259,279,354,323,105,245,242,361,264,370,74,154,232,230,303],[371,229,112,155,71,171,117,173,275,214,213,211,73,118,75,108],[101,223,225,226,115,341,276,344,133,139,204,148,347,160,167,161],[166,179,176,184,180,307,159,233,263,103,96,142,267,330,268,313],[350,94,248,352,355,356,250,277,95,358,334,363,375,236,191,366],[367,369,321,300,274,156,170,143,228,238,302]]
def a4w36350_d1_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 6 [] (decHints a4w36350_palS 24 [0x63f008cbc007d0f0,0xf002d1b00eb1d001,1504])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l1_0 : LevelN true a4w36350_T 1 a4w36350_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w36350_palH 0 []) a4w36350_cfg (LevelN_nil true a4w36350_T 0) rfl rfl (by decide +kernel)
def a4w36350_d1 : List (List Nat) := a4w36350_d1_0
theorem a4w36350_l1 : LevelN true a4w36350_T 1 a4w36350_d1 := a4w36350_l1_0
def a4w36350_x1 := toC16 a4w36350_d1
theorem a4w36350_n1 : 6 = a4w36350_d1.length := by decide +kernel
def a4w36350_d2_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 68 [] (decHints a4w36350_palS 290 [0x40f0051b101bc9d0,0xc89c0051bad0051b,0x1801f001f0f108,0x1f102c2b80051b1c,0x21f006204b1d1021,0x520331f2b0022b,0x1bbc00121018bd0f,0x10fb20121015b102,0x1eb10191016101a,0x283f001273f00711,0x920a41055b1d001,0x3f003610521034b1,0xcb41058b1b00159,0x203b2103db1050f2,0x720eb20951056105,0x1541f0034e0f00,0x12d106b2060f50b,0xf1013b8b001551f0,0x12d107201510161,0xb001570f0015a3f0,0xeb108c20151013b5,0x1b3f4001580f001,0xc23c001a4b000ca1,0x12c3f000])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l2_0 : LevelN true a4w36350_T 2 a4w36350_d2_0 :=
  levelStep_fast (nl := 6) (nx := a4w36350_x1) (decHints a4w36350_palH 23 [0xb1b335b5b0b6b45b,0x46b6b6b1e43e30b1,0x30b41b]) a4w36350_cfg a4w36350_l1 a4w36350_n1 rfl (by decide +kernel)
def a4w36350_d2 : List (List Nat) := a4w36350_d2_0
theorem a4w36350_l2 : LevelN true a4w36350_T 2 a4w36350_d2 := a4w36350_l2_0
def a4w36350_x2 := toC16 a4w36350_d2
theorem a4w36350_n2 : 68 = a4w36350_d2.length := by decide +kernel
def a4w36350_d3_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 128 [] (decHints a4w36350_palS 615 [0x189c9d0022b890f0,0x1f00150b10341b10,0x50b40f00540322b7,0x321b1012bda0f001,0xad00135b10138b10,0x133d10150b10341b,0x123c101a2014d410,0x6c101a2015c4cd00,0x324d3f00123c1012,0x122015b89c00140,0x7120192016201a2,0xbd10732b1012b0f1,0x10321b1012bc1012,0x6b3410135b10138b,0x34b1013db101cb20,0x3401f0012881f001,0xc245d0012891f001,0x151ca1f00124b100,0x810151ccc0012810,0xc4103620522b1016,0xb32097b20dc2203a,0x132032db101cb206,0x3f00134b10326c10,0x124f3f001320324e,0x210123cb1f001320,0x1b1c00152c1f0015,0x15d1f10150b1034,0x152013b210159b1,0x13204f00152e1f0,0x6c101a20dd24f1f0,0x12414f001521012,0x1d1012bc80012db1,0xb10241b10242045b,0xb208c40145b10148,0x480f101520162014,0x10bb2ab1012ed101,0x1fd201ac410126d,0xb401400c220102f2,0x112f208c40fb406,0x122f2015c2012c2,0x1012db101ec201a2,0x123c10124b10126c,0xf20132f210169b10,0x2f2013b201620142,0x16a101eb20152015,0x2424f001eb201520,0x6d44f0012434f001,0x1241012])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l3_0 : LevelN true a4w36350_T 3 a4w36350_d3_0 :=
  levelStep_fast (nl := 68) (nx := a4w36350_x2) (decHints a4w36350_palH 89 [0x2feb1b6bdbcbac2b,0x20fb2f0b1bbc70ba,0x8330f5357a5bc2f5,0xc50f8b4fbcc7b40f,0xcd2f0c8b60f2c1c0,0xbe2f7bccdb3c70fd,0x90f9b9b757ba80f8,0x2fc0fb0fa0ffb50f,0xe0f5744fad0fa0ff,0xfac90fd0f9c0f984,0x9589570fdb8cb440,8]) a4w36350_cfg a4w36350_l2 a4w36350_n2 rfl (by decide +kernel)
def a4w36350_d3_1 : List (List Nat) := readStates a4w36350_dict 281479271743489 128 [] (decHints a4w36350_palS 626 [0x470fb0f00124f0f0,0xf20124101200f101,0x1f00152016210162,0x152101241012ab2,0x158b2b0015272f0,0x7c21032c41052ab1,0x1520510f2013b201,0x15ec10132c10740,0x15292f0015282f0,0x4f001321032411f0,0x3464f00132101245,0x148b74f00132101,0xbd0012484f001241,0x145b10123d10241b,0x2101920fb4012410,0x12494f00152016,0x1321012410120bbc,0x345b1d001201520,0x8b10520b1b003241,0x205407d403241034,0x2036210740932036,0x13441f0014052053,0x152a2f00324a4f00,0xb101cb206b340b00,0xb40152013b21013d,0x1eb201951015610f,0x2f0013451f007120,0x207401348b00152b,0x1013db101520150f,0x4f00151015310152,0x15201323d00132b,0xf00132c4f001931,0x13201a45b001347,0x34b10192015208c4,0x1531013610152101,0xfc0013480f001510,0xed00132d4f0013b2,0x13b206b401400c32,0x152c2f00132e4f00,0x2017c20d2f32ab00,0xf00132c10152013b,0x1013ac00f00132f4,0xd00135c101520132,0x201cb2013201dc26,0x13205f0015201e2f,0x13215f00152f2f00,0x13225f0015203f00,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l3_1 : LevelN true a4w36350_T 3 a4w36350_d3_1 :=
  levelStep_fast (nl := 68) (nx := a4w36350_x2) (decHints a4w36350_palH 115 [0xb2b56f2b2becec6b,0xa13fac03f7fc7dcc,0xfb6651c0c23f0d55,0xf43fb0fab33f1b2c,0x1d53feb23f9babf2,0xf0fbbf0f4c9b4caa,0xf0bbb75b63f1dbb3,0xbca2f30f54fa3c80,0xca0da8bd2f8bbceb,0xc63fe2f6f0f1c4c0,0x53ffc7a03f80fbb2,0x1f5cfca2d5ceb5c,0xbe0f59a0f8ec1dfc,0x943f9f2f8b933f9a,0x90fb0fe0ffb9]) a4w36350_cfg a4w36350_l2 a4w36350_n2 rfl (by decide +kernel)
def a4w36350_d3_2 : List (List Nat) := readStates a4w36350_dict 281479271743489 128 [] (decHints a4w36350_palS 550 [0x201335f101a20f40,0x1345f101cb9b1015,0x206b4013ac101520,0xc20132018dfd1015,0xf101355f10152017,0x5f2101365f101302,0xf20185f2014d2017,0x1a5f20dd7b20195,0x5f2018d207401dc2,0x201d5f201c5f201b,0x14013f40e5f400c3,0x406b40f5f4060f40,0x16f208c40fb4006f,0xc20136f20126f201,0xf20146f201cb2017,0x20166f2013b20156,0x7d20176f2094050c,0x50f20186f20fb401,0xf20c0f404c10f201,0x161f201a6f20196,0xb6f201e2f20130f2,0x60f4014013f5201,0x6f1012d20fb406b4,0x3d6f101312f1013c,0xbb40132018d2c101,0x17b5c10152017c20,0x1331f1015201320,0x10152013e6f10152,0x7ba101322f101a4d,0x1362f10152013201,0x3f6f10152013ec10,0x3217f0013207f001,0x39bdb0013227f001,0x2074013201dc2101,0x6c0012d2015201cb,0x40132017b21013ac,0x37f00135c1015207,0xb4b0013247f00132,0x6b401400c3210139,0xf001eb2019201520,0xf0015220f0013257,0xc0013267f0015223,0x132017b210120d3,0x33f0013277f00152,0x15243f00152])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l3_2 : LevelN true a4w36350_T 3 a4w36350_d3_2 :=
  levelStep_fast (nl := 68) (nx := a4w36350_x2) (decHints a4w36350_palH 9 [0xc720fb2fbc30fc2f,2389]) a4w36350_cfg a4w36350_l2 a4w36350_n2 rfl (by decide +kernel)
def a4w36350_d3 : List (List Nat) := ((a4w36350_d3_0 ++ a4w36350_d3_1) ++ a4w36350_d3_2)
theorem a4w36350_l3 : LevelN true a4w36350_T 3 a4w36350_d3 := (LevelN_append (LevelN_append a4w36350_l3_0 a4w36350_l3_1) a4w36350_l3_2)
def a4w36350_x3 := toC16 a4w36350_d3
theorem a4w36350_n3 : 384 = a4w36350_d3.length := by decide +kernel
def a4w36350_d4_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 128 [] (decHints a4w36350_palS 716 [0x32497f00132487f0,0x4b7f001324a7f001,0x7f001324c7f00132,0xe7f001324101248d,0xf001324f7f001324,0x2203242b10124890,0x13fd410132ab1013,0x40bb30134018d220,0xf00132c20154017c,0x1349c9d00132408,0x1248101340324cc1,0x101326d101340b10,0x13401dc220139b4,0x2db1015401cb4073,0x53f00132418f0013,0x324cc10130324cd,0x41013200f1012481,0x30134017b22013ac,0x135c2015404c307,0x132471f001326c1,0x8f00132428f00154,0x132448f0013243,0x58f001540132440f,0x32468f0015401324,0xca0f00132478f001,0x132201248101321,0xc101320b101322b1,0x32410132ab10132f,0x132488f0015401,0x1349cad00132498f,0x4cc1013401245d10,0x1340b1012481013,0xb20130d410132ed1,0x6b301300c3220139,0x1324b1019401540,0x324b8f001324a8f0,0x1248101245dcd001,0x1540134037b2410,0x324c8f004c140194,0x8e8f001324d8f001,0x24f8f00132410124,0x19f00132409f0013,0x2201341c9c001324,0x1401322012481013,0x101320b101322b10,0x2410132ab10132fc,0x154013b40134014d,0x71401932013620,0x132491f00132481f,0x2485d00132429f00,0x120d4101323d101,0x3201540134017b22,0x1323c1019])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l4_0 : LevelN true a4w36350_T 4 a4w36350_d4_0 :=
  levelStep_fast (nl := 384) (nx := a4w36350_x3) (decHints a4w36350_palH 366 [0x1df11ff01df441df,0x41f31f21fff0dfc5,0xfd51dfb11df621df,0xf721df61f51fdf0d,0xf3d76feaf66fa11d,0xdf4d71fe01df541d,0x1df5d81f911df821,0x96f86f91fd01df64,0xb6f1b73fa6f1bfaf,0x41fc6f74f00bf64f,0xf11fd6fe6fd6f1bf,0x6f0f6f91f11f4d41,0xf07f3b91f1bf2bfc,0xe6f2bf4d74f4bf3b,0xa1f6cbf0df5bff6f,0xf56fe0f0b53feb4c,0xf17f080df5cec913,0x83f37fb1f0b6bf27,0x57f47f7bf61f35b,0xf77f21f47f8bf67f,0x7f87fa1f21f71f61,0xbfa1f67f7bf9bf07,0x71f3831df97fbbfa,0xf61f87f8bf9bf57f,0xb0c50fcbfb21df41,0x7f66f6ddc70f23f8,0xfebfc7fb7f3ddbfa,0x5d3d093f84f51fc7,0xfc1f031fd7f6c51f,0x6cb7f0cfe7ffbf94,0x3d84febf0cf5d93f,0x1f411f401dff41df,0xf6b501df051df3bc,0xd21f51f1f0dfc61d,0x7fe11df021dfd1f7,0x1dfdbe31df041dff,0xf251df1cf101df15,0x1df121df9d8d201d,0x18fa3fad08fe1fd1,0x9b4bbdacf1fc0f7c,0x91f2022cf3b5d0cb,0xd2f02fae0dfd61df,0x2d63fbb90f20fa2f,0xfa4f12ffc5b2f44f,0xd0f3cfcd01fc4fb4,0xc4cf038f28fd1f2b,0xd1f31fd4f38f5cf6,0x2f28f6cf02f31f8d,0x8f2b48f7cf7df7f0,0x5cf6cf58f8dd4f05,0x1f02fa1f68f571df,0x21f11f1cf0fb0dd,0xed22fb3fdd78f31f,0xacf88f9cf8cffdbd,0xdb8fa8f60fbcf98f,0xfc8f150dff2f3c1,0xccf0bb0f1c2c00f6,0xd43f33fe4f0abe2f,0x7da0fecf71f6dcf8,0x8f4b6fde4f6fd7d6,0xb0fed3c22f60f06d,0xfd2a011dffcf4dab,0x32f7d0df871dff0f,0xf0971dfe8fb3f78f,0xff4fbdb3fa1fa71d,0x971dfbd0e8ff8]) a4w36350_cfg a4w36350_l3 a4w36350_n3 rfl (by decide +kernel)
def a4w36350_d4_1 : List (List Nat) := readStates a4w36350_dict 281479271743489 128 [] (decHints a4w36350_palS 687 [0x324a1f00132439f0,0x101341ccc0015401,0x9b4103242b101248,0xbb30134037b22032,0x4019320136201540,0x59f00132449f0071,0xf00132469f001324,0x1f001324101248b1,0xb1012481c001324c,0x13220139b4101340,0x153201362101540,0x9f001324e1f00152,0x101248f1f0013247,0xb101242b8001324,0x4013401245b10124,0x124ab10124fc101,0xb20120d201220f41,0x7b4016401a220129,0x1401940154013401,0x4c30730bb30dd30,0x14013621014013a2,0xabb0f00152015320,0x2f00140132410124,0x101348b2b0013247,0x40730132410324ab,0x2013621013ec2015,0x2f001520bb140153,0x132492f0013248,0x1240bbd00132489f,0x40b1b00140132410,0x499f001303241032,0xb001324a2f00132,0x54017d40fb301324,0x714019320136201,0x15201532013621,0x13248b001324b2f,0x1321013243d00132,0x9f00132013245b00,0x5401324fc001324a,0x9f00153201362101,0x1324c9f001324b,0xc2f00132101324ed,0xbb301324ab001324,0x1362101540130f40,0x1520bb14015320,0x6d0013210132400f,0x24f2f00132101324,0xdb400132403f0013,0x324b101326c10132,1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l4_1 : LevelN true a4w36350_T 4 a4w36350_d4_1 :=
  levelStep_fast (nl := 384) (nx := a4w36350_x3) (decHints a4w36350_palH 445 [0xf7db3f6c09fd71df,0xdf80f54f4bf4f80,0xbc03f10f30fc2fcb,0xfac0dff71df702f0,0x51f03f30f41fbcc2,0xcb1f8cd805f42f07,0x5f4dc3f7b0ad00fc,0x4bc3fb3f80c3fad1,0x4f25fe71dfccf4f8,0xf8d19f71fc2f15f5,0xdf8cb50dfa60df29,0x3e0df451df39fc40,0xf1b550df49ff1f8c,0x69f450df59f64bd8,0xf35f660df612fd3f,0xfdd45f79f22f1ce3,0x850df89f55f45fd3,0x4bf0250df750df1c,0xd001df671df52f3b,0x3f65fa99ff0f42ff,0x9f60f69c2c970dfd,0xccd22f29fb9f91fa,0x7c9c3c85f55f75f7,0x52f39f600f05fdd2,0x5f75f62f62fcdb0f,0xdf001dfc40dfd3f0,0xf9cd1f0e0df2cb70,0x60f612f9ce3f970d,0x5f62f8079f30f65f,0x671df8c2189f69f4,0xfc9f5d3be1f80f9c,0x80df1272f72f8d0d,0xfd9f180df480df2,0x2f0e9fed95f122fa,0x3fabf9ff1fb1fed8,0xfb1f82fec0dfa5ff,0xd8c1d0df03f61f0a,0xd0dfe9f0afcc043,0xf3f3b82fc1f8cb5f,0xaf04fed6b090dfbc,0x3f4b9dc5f19c0df1,0x3afcdbd2af4a0df3,0x92f4af123af92f9b,0x3f81f33f5af2a0df,0xfd5f7af2af6af7b4,0xb43f8af5b0df1b0d,0x50dfcb24f14f9af7,0xb0dfb1fd0f6b0df4,0xdf321df32f5bd5fb,0x10f8a0df131dfdb0,0x4b10f81f32f9de5f,0x4c0df10f4a0dfaaf,0xdfbcf4b6afaaf32f,0xf88fc3ff5f9af241,0xf6b0df92ff5f5b0d,0xacf16fcb0dfd5f06,0xf14fa8f3af8af5af,0xdf9a0dfadc3f2b06,0xaf4c0dfe5fc8fca0,0x6fdb34f24fbb0df7,0x10fbaf431df41f31,0xdf531df61fac0df,0xf9f0d0dfe2f10fe9,0xdfdc0dfe2ffc0df,0xfec0df1b0dff9fd9,0xf2550dfacb5f1d0d,0x2fe8f4aff8ff8f32,0xa0df521df32fd1fb,0xdf85f69f1d0e0dff,0xdf2a0df85f1ded0,0xf89f79f55f26fbd,0xf08fa3f16d05fc,0x4f17d3d111f18f7c,0xfbe0df19da4fcafa,0x3b6d52fa6f3b6de1,0xfb6f72fd9f82f86f,0xf980df780df19fe5,0xdf94f94f6d2f1f82,0xbbff70dfc31df280,0xd31df36f9f0df6bf,0xe1fcf0df81fd70df,0x7fabfeb37fef0df1,0x66fc1f17f97fb1f2,0x1cd12ff7fd2f2]) a4w36350_cfg a4w36350_l3 a4w36350_n3 rfl (by decide +kernel)
def a4w36350_d4_2 : List (List Nat) := readStates a4w36350_dict 281479271743489 116 [] (decHints a4w36350_palS 510 [0x13223f1013220f40,0x1323c10132d9f10,0x13243f1013233f1,0x401320d10132e9f1,0xf9f1019320194015,0x1af101320af10132,0x1540132d1f10132,0x62015407301329b1,0x2ac1071401932013,0x320132fd10132013,0x323af101322af101,0x20135c20132c2101,0xaf20135af20134af,0x3a20140134d20136,0x2013ec20137af201,0xaf201332f20138af,0x342f2013aaf20139,0x5401362013baf201,0x404c30730137b201,0x3dc204c140194015,0xf20140138d201401,0x7c32013daf2013ca,0xc4013b401cb401,0x401faf401eaf4013,0x17d4011bf4010bf,0x30f40152f40110f4,0x3bf4012bf4015401,0x1eb40194014bf401,0x5bf306b30d2f140,0xb30dd307bf306bf3,0x9bf30bb308bf30f,0xc0f304c30abf3073,0xb40fb406b40bbf30,0x3b201cb2017c207b,0xf201510f2017d201,0x1401eb4019520130,0xc0f304c30730bb30,0x3a10135c10132c10,0x132db0013ec101,0x3c001324b001326c,306])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l4_2 : LevelN true a4w36350_T 4 a4w36350_d4_2 :=
  levelStep_fast (nl := 384) (nx := a4w36350_x3) (decHints a4w36350_palH 190 [0x4fb3f11cf6d671df,0x8f71dfe71df278ff,0x4b9d51f21f44f90f,0xf15fcce5fe0f25f8,0xdbfe7fdc31f94c65,0xbd81ffaf3bfdcdaf,0x20f351df1220f22f,0xf99f242fedfd01f,0xc78c50f00fadf5f0,0x213f77f17fa31df0,0xfc4f48f8db8fdcf1,0x631dfe1f02f63fd4,0xcfc5d2cf9c7c229f,0xf91fb9f4da1f71f6,0xfcdafb4f7cfa2f3c,0xc6f1281f59f241df,0x70df97f53f83f0bf,0x2caf98fe4f5c67fc,0x8c3b12ccfecfb8f1,0xf06f12731df090df,0x5f9c34f9d95fbe0d,0xf1ff1f3b7c1ad4b9,0xdf04fcf0dff3f16f,0x5fe1f631dfc5fef0,0xf74f96f07f731dfc,0x3fa7ffbf64f73ff6,0x1f351dfdd75f23f9,0xc0df49fa5ffba9f0,0x57f050df561dfebf,0x7f46fc1fec56f87f,0x2fed0df8b84f70fd,0xcfbb58f12f471dfd,0xf2d971df40ff4f54,0xda71d]) a4w36350_cfg a4w36350_l3 a4w36350_n3 rfl (by decide +kernel)
def a4w36350_d4 : List (List Nat) := ((a4w36350_d4_0 ++ a4w36350_d4_1) ++ a4w36350_d4_2)
theorem a4w36350_l4 : LevelN true a4w36350_T 4 a4w36350_d4 := (LevelN_append (LevelN_append a4w36350_l4_0 a4w36350_l4_1) a4w36350_l4_2)
def a4w36350_x4 := toC16 a4w36350_d4
theorem a4w36350_n4 : 372 = a4w36350_d4.length := by decide +kernel
def a4w36350_d5_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 26 [] (decHints a4w36350_palS 155 [0x13249d00132490f0,0x24a0f00132453f00,0x24cd001324ad0013,0x245d0013249c0013,0x241c001324cc0013,0x2b00140132480013,0xfc0013240b001324,0xd4001324ab001324,0x362101329b101320,0x194015320137b201,0x15204c30730bb140,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l5_0 : LevelN true a4w36350_T 5 a4w36350_d5_0 :=
  levelStep_fast (nl := 372) (nx := a4w36350_x4) (decHints a4w36350_palH 654 [0xc61df02f8b9b3b2b,0xfcb911df91fb2f5b,0xf20f1b57fa31df23,0xfba9f2d731df631d,0x3f9bd0fc0f2d2bac,0xdf60f4d1fdf0df4,0x3f0d011df3cbbf9f,0x31dfb0f0b8bfe1f3,0x50f2c75fab531df4,0x2fcb1c0cab3c6f2f,0x1fd2fdb6cfef0dfc,0xdfd11df80f0d7bf7,0xfcf4c77fa1fa3d61,0xc53f63feb54fedbb,0xec38f40fa2f1dbb4,0x6f7bd01dfdce11df,0xf7cf1b51f70f84fe,0x90f89e0f7b40f544,0x7f7fff0df450dfec,0xaf46fc6f2cfc40df,0xf150df25f07f35fd,0x31df17f0bc51dffb,0x50df15f39fd31dfe,0xcad98f35f46f08f2,0xdf5c101df70f19f8,0xbf13f021df25fae0,0x50dffcfe3fed52f1,0x3f750dfa4f850dfb,0x42fbddda2f1d52fe,0xc61fc31df78f18cf,0xfb4f31f121df66fd,0x9f42fdd81f5bf41d,0xfeaf65f49f660df5,0x99fa60df27fa7f96,0xff70df150f00f15f,0x79f970df76f58f67,0xcdaf62f07f36f89f,0xf9cd70df03051df7,0xfb70dfad98f36f62,0xfc4f501dfb4f750d,0x13f27c75f73fed0d,0x6de9f011df72f3bf,0xd9f980df480df95f,0x1c0c73f72f19f82f,0x4f8cfa3f53f780df,0x1df7041dff3fbd0,0xf401df4151df64f2,0xb6f660df59fa3f04,0xf6dc5f0af588f18f,0x1df5b0dff3fe6f14,0x3e0df32f76f4cf32,0x51dfbaf38f92fdcf,0x2f96fd5f001dfdb2,0xdf9e0f24f14f26f9,0xdf9c08ffa0df8a0,0xf26f850dfeb9afca,0x6b0dfbcff1f84f24,0xdf4a0df2a0dffaf,0xf4af3af6b1b0dfe9,0xaf0afa7feaf8afa8,0xaf9a0df2afac10f5,0x64fa9f34f480df66,0xc4f5cf521df4c0df,0xdfbaf0e0df69f3cf,0xf3b83fbe0df5c241,0xf16f06f4ba60dff5,0xfc0f34f83f2af90,0xf04f12fddd9fe4fd,0xec87f97fe8fb5fa6,0x9fec0dfdc0dff9f,0xf9bd51df351dff8f,0xdf0d0df1d0dffc0d,0xdf04fddbd0df8d0,0x3f4af44f85f55f7d,0xb5fcc40f2ccd39fd,0x8f92fd90df1821df,0x1fcb451df68f7afc,0xf40fcaf8d49f28fb,0xfb21df09f01f2b92,0x1df1f0df68facfb4,0xdfbb0df70fabf64,0xf5d37f83fdb0dfcb,0xf5af847f94fc7f27,0x1dfb5f83f2bb7f74,0x8a0dfe7ff3f29f72,0xc70df62f050df46f,0xdd6f090df0d22f6c,0xb8f21f09f62f46f4,0xa0df9cfc5fd8f64f,0xdf25f2bf6ca0f3c9,0xfd8cb9f86f72f080,0xdf8d0df72f3ccbf,0x8fa3fa6fa3f42fbd,0x5f5d8afd5fa8f7d2,0x1dfe9fd8f42f12ff,0x9f11f76f05f93f62,0xf541df68fc4fe2fc,0xcca0df131dfbafc3,0xdf9d7c550dff6f6,0xff0f4c780df48fb7,0xe3f4caafd4f45fe3,0x26f7bcaf8d18f55f,0xf94f14fc8f24f14f,0xf250df561dfe7f06,0xdf793fe01dfd70d,0x4fc1f131df7bcc18,0xfa5f441dfb50df5,0xdf561df99fd3f5c3,0x6fe5fdc93fecffa0,0x6fc70df36f35f4dd,0xd35f050df82fb9f3,0x13f03f1af41fa4f9,0x34f2db7f74f10f3d,0xdf980df5bf34f37f,0xf831df0bf4c9fa11,0xfcd2d01f6bfdba5,0xdfe4f5bf6afd7f0,0xbffd9c0df5bc9fbf,0xf48f73f86f73fabc,0xba0fdbf31af4bf63,0xba5fcf0df9afc1fa,0xb1afb11dfac0df1,0x5f52fbbaafd4fccf,0x5f7d0dfbbf0f52f4,0xf26f88fb6f65f7d8,0xbfb3d47fc7f24f7a,0xdffcebff01df16f4,0xf95ff2fd7f9cf280,0x56fbc0cf9b]) a4w36350_cfg a4w36350_l4 a4w36350_n4 rfl (by decide +kernel)
def a4w36350_d5 : List (List Nat) := a4w36350_d5_0
theorem a4w36350_l5 : LevelN true a4w36350_T 5 a4w36350_d5 := a4w36350_l5_0
def a4w36350_x5 := toC16 a4w36350_d5
theorem a4w36350_n5 : 26 = a4w36350_d5.length := by decide +kernel
def a4w36350_d6_0 : List (List Nat) := readStates a4w36350_dict 281479271743489 1 [] (decHints a4w36350_palS 6 [0x13240])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_l6_0 : LevelN true a4w36350_T 6 a4w36350_d6_0 :=
  levelStep_fast (nl := 26) (nx := a4w36350_x5) (decHints a4w36350_palH 26 [0x2c0d20facdbfbb2f,0x2b1b0c01fd0fc0f3,0xb0b1c23f9b450f2d,0x6b5b68bc]) a4w36350_cfg a4w36350_l5 a4w36350_n5 rfl (by decide +kernel)
def a4w36350_d6 : List (List Nat) := a4w36350_d6_0
theorem a4w36350_l6 : LevelN true a4w36350_T 6 a4w36350_d6 := a4w36350_l6_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w36350_L : LowN true a4w36350_R a4w36350_T 7 := lowSearch a4w36350_B a4w36350_l6 (by decide +kernel)

def a4w64006_T : Nat := 0xfa06fa06fa06fa06
def a4w64006_R : List Nat := [0,1,2,3]
def a4w64006_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem a4w64006_B : baseOK a4w64006_T a4w64006_R a4w64006_E = true := by decide +kernel
def a4w64006_Z : List SliceD := []
theorem a4w64006_Z_ok : ∀ s ∈ a4w64006_Z, SliceProp true a4w64006_R a4w64006_T s := fun _ h => by cases h
def a4w64006_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w64006_t : Tabs := (a4w64006_C.map (mkCut true a4w64006_Z),[],[[]],[1,2,9,11,12,13,14,15],[0,3,4,5,6,7,8,10])
set_option maxHeartbeats 0 in
theorem a4w64006_tp : TabsP true a4w64006_R a4w64006_T a4w64006_t := mkTabsP (cutsGood a4w64006_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w64006_PM : List Nat := [2,4,512,2048,4096,8192,0x4000,0x8000]
def a4w64006_QM : List Nat := [1,8,16,32,64,128,256,1024]
def a4w64006_C16 := toC16 a4w64006_t.cuts
def a4w64006_K16 := toC16 (a4w64006_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w64006_cfg : DagCfg true a4w64006_R a4w64006_T a4w64006_E a4w64006_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff a4w64006_PM a4w64006_QM a4w64006_C16 a4w64006_K16 := mkDagCfg a4w64006_B a4w64006_tp (by decide +kernel)
def a4w64006_dict : List (List Nat) := [[0xff00,0xf0f0,0xaaaa,0xcccc,0xfafa,0xfcfc,252,2570,204,0xffcc,3084,240,0x5050,0xfc00,3852,0xccfc],[0xf0fc,0xfffc,0xf000,0x3030,0xfff0,12,2730,3276,0x2a2a,0x44cc,0x4c4c,0x50f0,0x7070,0x88cc,0x8a8a,0x8c8c],[0xaa0a,0xc0cc,0xcc0c,0xf8f8,0xfaf0,0xcfcc,0xdcdc,0xddcc,0xecec,0xeecc,0xfccc,0xff0c,0xaafa,0xbaba,0xeaea,0xfaaa],[170,3840,8738,0x3300,0x4444,0x5500,0x8888,0xa0a0,0xaa00,0xc0c0,0xcc00,0xeeee,0xffaa]]
def a4w64006_palS : List (List Nat) := [[0,1,2,3,4,5,6,10,8,12,7,9,13,14,11,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61]]
def a4w64006_palH : List (List Nat) := [[0,14,3,5,15,12,4,6,7,1,2,13,19,11,8,9],[10,16,20,24,27,18,51,50,57,48,29,26,25,28,23,17],[21,52,58,59,60,62,61,22,45,53,33,39,35,49,40,34],[54,31,41,32,42,30,37,43,44,38,55,56,47,36,46]]
def a4w64006_d1_0 : List (List Nat) := readStates a4w64006_dict 281479271743489 1 [] (decHints a4w64006_palS 4 [1440])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_l1_0 : LevelN true a4w64006_T 1 a4w64006_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w64006_palH 0 []) a4w64006_cfg (LevelN_nil true a4w64006_T 0) rfl rfl (by decide +kernel)
def a4w64006_d1 : List (List Nat) := a4w64006_d1_0
theorem a4w64006_l1 : LevelN true a4w64006_T 1 a4w64006_d1 := a4w64006_l1_0
def a4w64006_x1 := toC16 a4w64006_d1
theorem a4w64006_n1 : 1 = a4w64006_d1.length := by decide +kernel
def a4w64006_d2_0 : List (List Nat) := readStates a4w64006_dict 281479271743489 16 [] (decHints a4w64006_palS 66 [0x31b1028a00590b0,0x1052105410520231,0xb0014b8001206205,0x62b500156b00155,0x7b110161])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_l2_0 : LevelN true a4w64006_T 2 a4w64006_d2_0 :=
  levelStep_fast (nl := 1) (nx := a4w64006_x1) (decHints a4w64006_palH 1 [126]) a4w64006_cfg a4w64006_l1 a4w64006_n1 rfl (by decide +kernel)
def a4w64006_d2 : List (List Nat) := a4w64006_d2_0
theorem a4w64006_l2 : LevelN true a4w64006_T 2 a4w64006_d2 := a4w64006_l2_0
def a4w64006_x2 := toC16 a4w64006_d2
theorem a4w64006_n2 : 16 = a4w64006_d2.length := by decide +kernel
def a4w64006_d3_0 : List (List Nat) := readStates a4w64006_dict 281479271743489 63 [] (decHints a4w64006_palS 315 [0x8102390b00123bb0,0x730122028b31012,0x243a001549001521,0x123b800130630220,0x2016210152012410,0x1233b00124cb0071,0x123db00152101620,0x124eb001234b00,0xc00123fb001549b,0x431c001631b00123,0x1233c001432c001,0xc001235c001244c0,0x28c10127c3001246,0xac2019c202b24101,0xc1012bc10125b101,0x12ec1012dc1012c,0x62b2016b21012fc1,0x301d120162010d20,0x242d00165107b307,0x124d4001243d001,0x2016510152015d21,0x5007120165200ab1,22])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_l3_0 : LevelN true a4w64006_T 3 a4w64006_d3_0 :=
  levelStep_fast (nl := 16) (nx := a4w64006_x2) (decHints a4w64006_palH 43 [0xb3ba9876302b0502,0x2522ba115b15b914,0x40b474316242120b,0x84b3b]) a4w64006_cfg a4w64006_l2 a4w64006_n2 rfl (by decide +kernel)
def a4w64006_d3 : List (List Nat) := a4w64006_d3_0
theorem a4w64006_l3 : LevelN true a4w64006_T 3 a4w64006_d3 := a4w64006_l3_0
def a4w64006_x3 := toC16 a4w64006_d3
theorem a4w64006_n3 : 63 = a4w64006_d3.length := by decide +kernel
def a4w64006_d4_0 : List (List Nat) := readStates a4w64006_dict 281479271743489 30 [] (decHints a4w64006_palS 176 [0x12430b0012436d0,0x2438001243900122,0x2012433b00124101,0x438d0012437d0012,0x439d0012439b0012,0x431b001243ad0012,0x43cd001243bd0012,0x43ed001243dd0012,0x400f10124fd30012,0x128b201210f41012,0x20f130163015220,0x712016210ab4074,0x15240])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_l4_0 : LevelN true a4w64006_T 4 a4w64006_d4_0 :=
  levelStep_fast (nl := 63) (nx := a4w64006_x3) (decHints a4w64006_palH 99 [0xdfcec92a7cb30dc3,0x1ba6b54db11981d0,0x5d4d3d57b02deb1b,0x9b8d7ddbcb8beb6d,0xdd0ccd0bfbbdad9d,0xf6ab3cfd2ced1c,0xf1b7c6c125c10f4c,0xac9c6c0bb8c33b20,0x2b5bbb30f1bab9b4,0x9c7c36ccbb6bbc4b,0x88c10b7bc8b7bac]) a4w64006_cfg a4w64006_l3 a4w64006_n3 rfl (by decide +kernel)
def a4w64006_d4 : List (List Nat) := a4w64006_d4_0
theorem a4w64006_l4 : LevelN true a4w64006_T 4 a4w64006_d4 := a4w64006_l4_0
def a4w64006_x4 := toC16 a4w64006_d4
theorem a4w64006_n4 : 30 = a4w64006_d4.length := by decide +kernel
def a4w64006_d5_0 : List (List Nat) := readStates a4w64006_dict 281479271743489 1 [] (decHints a4w64006_palS 6 [0x12430])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_l5_0 : LevelN true a4w64006_T 5 a4w64006_d5_0 :=
  levelStep_fast (nl := 30) (nx := a4w64006_x4) (decHints a4w64006_palH 30 [0xb36fbcc6b54b7b4,0x5b879b3cab108b4c,0xb20c5c2ba92c1c1b,3]) a4w64006_cfg a4w64006_l4 a4w64006_n4 rfl (by decide +kernel)
def a4w64006_d5 : List (List Nat) := a4w64006_d5_0
theorem a4w64006_l5 : LevelN true a4w64006_T 5 a4w64006_d5 := a4w64006_l5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w64006_L : LowN true a4w64006_R a4w64006_T 6 := lowSearch a4w64006_B a4w64006_l5 (by decide +kernel)

def a4w29186_T : Nat := 0x7202720272027202
def a4w29186_R : List Nat := [0,1,2,3]
def a4w29186_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,4,12)]
theorem a4w29186_B : baseOK a4w29186_T a4w29186_R a4w29186_E = true := by decide +kernel
def a4w29186_Z : List SliceD := []
theorem a4w29186_Z_ok : ∀ s ∈ a4w29186_Z, SliceProp true a4w29186_R a4w29186_T s := fun _ h => by cases h
def a4w29186_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w29186_t : Tabs := (a4w29186_C.map (mkCut true a4w29186_Z),[],[[]],[1,9,12,13,14],[0,2,3,4,5,6,7,8,10,11,15])
set_option maxHeartbeats 0 in
theorem a4w29186_tp : TabsP true a4w29186_R a4w29186_T a4w29186_t := mkTabsP (cutsGood a4w29186_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w29186_PM : List Nat := [2,512,4096,8192,0x4000]
def a4w29186_QM : List Nat := [1,4,8,16,32,64,128,256,1024,2048,0x8000]
def a4w29186_C16 := toC16 a4w29186_t.cuts
def a4w29186_K16 := toC16 (a4w29186_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w29186_cfg : DagCfg true a4w29186_R a4w29186_T a4w29186_E a4w29186_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff a4w29186_PM a4w29186_QM a4w29186_C16 a4w29186_K16 := mkDagCfg a4w29186_B a4w29186_tp (by decide +kernel)
def a4w29186_dict : List (List Nat) := [[0xaaaa,0xf0f0,0xcccc,0xff00,240,8738,0x8888,0xf000]]
def a4w29186_palS : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def a4w29186_palH : List (List Nat) := [[2,1,3,0]]
def a4w29186_d3_0 : List (List Nat) := readStates a4w29186_dict 281479271743489 4 [] (decHints a4w29186_palS 24 [0x2170042160023150,0x2831004])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w29186_l3_0 : LevelN true a4w29186_T 3 a4w29186_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w29186_palH 0 []) a4w29186_cfg (LevelN_nil true a4w29186_T 2) rfl rfl (by decide +kernel)
def a4w29186_d3 : List (List Nat) := a4w29186_d3_0
theorem a4w29186_l3 : LevelN true a4w29186_T 3 a4w29186_d3 := a4w29186_l3_0
def a4w29186_x3 := toC16 a4w29186_d3
theorem a4w29186_n3 : 4 = a4w29186_d3.length := by decide +kernel
def a4w29186_d4_0 : List (List Nat) := readStates a4w29186_dict 281479271743489 1 [] (decHints a4w29186_palS 6 [0x42310])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w29186_l4_0 : LevelN true a4w29186_T 4 a4w29186_d4_0 :=
  levelStep_fast (nl := 4) (nx := a4w29186_x3) (decHints a4w29186_palH 4 [0x3210]) a4w29186_cfg a4w29186_l3 a4w29186_n3 rfl (by decide +kernel)
def a4w29186_d4 : List (List Nat) := a4w29186_d4_0
theorem a4w29186_l4 : LevelN true a4w29186_T 4 a4w29186_d4 := a4w29186_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w29186_L : LowN true a4w29186_R a4w29186_T 5 := lowSearch a4w29186_B a4w29186_l4 (by decide +kernel)

def a4w10790_T : Nat := 0x2a262a262a262a26
def a4w10790_R : List Nat := [0,1,2,3]
def a4w10790_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem a4w10790_B : baseOK a4w10790_T a4w10790_R a4w10790_E = true := by decide +kernel
def a4w10790_Z : List SliceD := []
theorem a4w10790_Z_ok : ∀ s ∈ a4w10790_Z, SliceProp true a4w10790_R a4w10790_T s := fun _ h => by cases h
def a4w10790_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w10790_t : Tabs := (a4w10790_C.map (mkCut true a4w10790_Z),[],[[]],[1,2,5,9,11,13],[0,3,4,6,7,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem a4w10790_tp : TabsP true a4w10790_R a4w10790_T a4w10790_t := mkTabsP (cutsGood a4w10790_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w10790_PM : List Nat := [2,4,32,512,2048,8192]
def a4w10790_QM : List Nat := [1,8,16,64,128,256,1024,4096,0x4000,0x8000]
def a4w10790_C16 := toC16 a4w10790_t.cuts
def a4w10790_K16 := toC16 (a4w10790_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w10790_cfg : DagCfg true a4w10790_R a4w10790_T a4w10790_E a4w10790_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff a4w10790_PM a4w10790_QM a4w10790_C16 a4w10790_K16 := mkDagCfg a4w10790_B a4w10790_tp (by decide +kernel)
def a4w10790_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00,0xc0c0,204,3084,0xc0cc,3840,0xfff0,0x2a2a,0xeaea,0xcc00,12,0xffc0,0x3f00],[0x5050,0xfafa,8738,0x8888,0xd0d0,0xccc0,0x8c8c,0x3030,2570,3072,0xcfcc,0xa0a0,0xffcc,0x808c,0x5f50,0x80cc],[238,252,3598,3852,0x5f00,0x88cc,0xa0f0,0xaf00,0xc0f0,0xcf00,0xdd00,0xe0e0,0xee00,0xf050,0xf0c0,0xf0fc],[0xfc00,0xfcf0,0xff22,0xff30,0xff50,0xffa0,0xf0fa,0xf2f2,0xf3f0,0xf5f0,0xdcdc,0xddcc,170,240,0x3300,0x4444],[0x5500,0xaa00,0xeeee,0xf000,0xfcfc,0xffaa]]
def a4w10790_palS : List (List Nat) := [[0,2,1,3,4,5,10,8,12,7,11,13,9,14,6,15],[17,18,19,20,21,22,23,16,24,25,27,28,29,30,31,32],[33,34,26,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,68,69,70]]
def a4w10790_palH : List (List Nat) := [[0,2,4,19,1,18,10,20,9,8,7,16,21,5,6,3],[11,14,15,12,13,17,30,23,29,25,26,22,28,52,69,44],[27,40,46,43,47,24,70,59,61,31,48,49,74,50,71,55],[64,56,65,54,72,51,75,39,66,42,76,38,73,41,67,37],[78,34,68,36,77,33,45,35,63,57,58,62,60,32,53]]
def a4w10790_d1_0 : List (List Nat) := readStates a4w10790_dict 281479271743489 3 [] (decHints a4w10790_palS 12 [0x870022c00a2b0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_l1_0 : LevelN true a4w10790_T 1 a4w10790_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w10790_palH 0 []) a4w10790_cfg (LevelN_nil true a4w10790_T 0) rfl rfl (by decide +kernel)
def a4w10790_d1 : List (List Nat) := a4w10790_d1_0
theorem a4w10790_l1 : LevelN true a4w10790_T 1 a4w10790_d1 := a4w10790_l1_0
def a4w10790_x1 := toC16 a4w10790_d1
theorem a4w10790_n1 : 3 = a4w10790_d1.length := by decide +kernel
def a4w10790_d2_0 : List (List Nat) := readStates a4w10790_dict 281479271743489 22 [] (decHints a4w10790_palS 91 [0x105a3b00710522b0,0x90085209b1052203,0xbb1b00ab1072204a,0x6104b1a0081202,0x123c00725b0081cb,0x372075200324c00,0x6106b1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_l2_0 : LevelN true a4w10790_T 2 a4w10790_d2_0 :=
  levelStep_fast (nl := 3) (nx := a4w10790_x1) (decHints a4w10790_palH 11 [0x14410014011e]) a4w10790_cfg a4w10790_l1 a4w10790_n1 rfl (by decide +kernel)
def a4w10790_d2 : List (List Nat) := a4w10790_d2_0
theorem a4w10790_l2 : LevelN true a4w10790_T 2 a4w10790_d2 := a4w10790_l2_0
def a4w10790_x2 := toC16 a4w10790_d2
theorem a4w10790_n2 : 22 = a4w10790_d2.length := by decide +kernel
def a4w10790_d3_0 : List (List Nat) := readStates a4w10790_dict 281479271743489 79 [] (decHints a4w10790_palS 357 [0x93b00312201292b0,0x2032db20327b2012,0x303301305220328b,0x125c00311030b104,0x612eb003126c003,0x1b900312201297c0,0x20428b20427b2012,0x630411010b10452,0x20125b1b004128c0,0x6b3031103710152,0x4129c003fb1063,0x152cb0043120415a,0x2bc00312ac003110,0x6120c00432bb0043,0x2031dc200412cc00,0x6304b30411010b5,0x430310317201c41,0x1ab20310b2041ec2,0xd1049b103fc1203,0x43d1032d1041d103,0x306d305d31044d10,0x30ad309d308d307d,0x104cd106304b30bd,0xb204fd104ed104dd,0x310f204300f2043f,0x4381004815004])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_l3_0 : LevelN true a4w10790_T 3 a4w10790_d3_0 :=
  levelStep_fast (nl := 22) (nx := a4w10790_x2) (decHints a4w10790_palH 62 [0x4b0313b0522b2008,0xb5b567b0b8a09392,0x59b4ba18ba31b731,0x9b08b220b6ab36b,0x6b32b81b457b7952,0x5b3b]) a4w10790_cfg a4w10790_l2 a4w10790_n2 rfl (by decide +kernel)
def a4w10790_d3 : List (List Nat) := a4w10790_d3_0
theorem a4w10790_l3 : LevelN true a4w10790_T 3 a4w10790_d3 := a4w10790_l3_0
def a4w10790_x3 := toC16 a4w10790_d3
theorem a4w10790_n3 : 79 = a4w10790_d3.length := by decide +kernel
def a4w10790_d4_0 : List (List Nat) := readStates a4w10790_dict 281479271743489 30 [] (decHints a4w10790_palS 163 [0x3123b00431220f0,0x2eb00431230f0044,0xb004304312900431,0x43127b004403121,0x431240f004312db0,0x3125b00431250f00,0x128b00431260f004,0x270f0043120c0043,0xb204304315200431,0x104380f120440310,0xa0f3046b3104390f,0x306401c40b0f4304,6])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_l4_0 : LevelN true a4w10790_T 4 a4w10790_d4_0 :=
  levelStep_fast (nl := 79) (nx := a4w10790_x3) (decHints a4w10790_palH 119 [0x9a4b2b4dc2c6ccbc,0xcb740b6b3c68213b,0xc0b11b5307b4c7ab,0xbebdb3cbb0dfc5ce,0xd5d4d3dbb2d1dabf,0xcad9d28d7d4c4b56,0xffdebedddcdbd2,0xc40f30f2b320f10f,0xc9780f70f60f50f6,0xfb0f0c7a0f90ffb7,0xd0f5b63b8a9c8cc0,0xbf0face0f61b8c0b,0x1f9c9b01f0cdb1c8,0xcb7c6b6cbb5b21f1,0xbb1c431f]) a4w10790_cfg a4w10790_l3 a4w10790_n3 rfl (by decide +kernel)
def a4w10790_d4 : List (List Nat) := a4w10790_d4_0
theorem a4w10790_l4 : LevelN true a4w10790_T 4 a4w10790_d4 := a4w10790_l4_0
def a4w10790_x4 := toC16 a4w10790_d4
theorem a4w10790_n4 : 30 = a4w10790_d4.length := by decide +kernel
def a4w10790_d5_0 : List (List Nat) := readStates a4w10790_dict 281479271743489 1 [] (decHints a4w10790_palS 6 [0x43120])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_l5_0 : LevelN true a4w10790_T 5 a4w10790_d5_0 :=
  levelStep_fast (nl := 30) (nx := a4w10790_x4) (decHints a4w10790_palH 30 [0xab9b2ac0b8b80c7b,0x1b63b2beb356b0fb,0x94bdb1ccb5b415c7,10]) a4w10790_cfg a4w10790_l4 a4w10790_n4 rfl (by decide +kernel)
def a4w10790_d5 : List (List Nat) := a4w10790_d5_0
theorem a4w10790_l5 : LevelN true a4w10790_T 5 a4w10790_d5 := a4w10790_l5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w10790_L : LowN true a4w10790_R a4w10790_T 6 := lowSearch a4w10790_B a4w10790_l5 (by decide +kernel)

def a4w32512_T : Nat := 0x7f007f007f007f00
def a4w32512_R : List Nat := [0,1,2,3]
def a4w32512_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,0,8)]
theorem a4w32512_B : baseOK a4w32512_T a4w32512_R a4w32512_E = true := by decide +kernel
def a4w32512_Z : List SliceD := []
theorem a4w32512_Z_ok : ∀ s ∈ a4w32512_Z, SliceProp true a4w32512_R a4w32512_T s := fun _ h => by cases h
def a4w32512_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w32512_t : Tabs := (a4w32512_C.map (mkCut true a4w32512_Z),[],[[],[0],[1],[0,1],[1,0],[0,1,0]],[8,9,10,11,12,13,14],[0,1,2,3,4,5,6,7,15])
set_option maxHeartbeats 0 in
theorem a4w32512_tp : TabsP true a4w32512_R a4w32512_T a4w32512_t := mkTabsP (cutsGood a4w32512_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w32512_PM : List Nat := [256,512,1024,2048,4096,8192,0x4000]
def a4w32512_QM : List Nat := [1,2,4,8,16,32,64,128,0x8000]
def a4w32512_C16 := toC16 a4w32512_t.cuts
def a4w32512_K16 := toC16 (a4w32512_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w32512_cfg : DagCfg true a4w32512_R a4w32512_T a4w32512_E a4w32512_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff a4w32512_PM a4w32512_QM a4w32512_C16 a4w32512_K16 := mkDagCfg a4w32512_B a4w32512_tp (by decide +kernel)
def a4w32512_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00]]
def a4w32512_palS : List (List Nat) := [[0,1,2,3,4]]
def a4w32512_palH : List (List Nat) := []
def a4w32512_d2_0 : List (List Nat) := readStates a4w32512_dict 281479271743489 1 [] (decHints a4w32512_palS 6 [0x43210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w32512_l2_0 : LevelN true a4w32512_T 2 a4w32512_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w32512_palH 0 []) a4w32512_cfg (LevelN_nil true a4w32512_T 1) rfl rfl (by decide +kernel)
def a4w32512_d2 : List (List Nat) := a4w32512_d2_0
theorem a4w32512_l2 : LevelN true a4w32512_T 2 a4w32512_d2 := a4w32512_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w32512_L : LowN true a4w32512_R a4w32512_T 3 := lowSearch a4w32512_B a4w32512_l2 (by decide +kernel)

def a4w38_T : Nat := 0x26002600260026
def a4w38_R : List Nat := [0,1,2,3]
def a4w38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem a4w38_B : baseOK a4w38_T a4w38_R a4w38_E = true := by decide +kernel
def a4w38_Z : List SliceD := []
theorem a4w38_Z_ok : ∀ s ∈ a4w38_Z, SliceProp true a4w38_R a4w38_T s := fun _ h => by cases h
def a4w38_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w38_t : Tabs := (a4w38_C.map (mkCut true a4w38_Z),[],[[]],[1,2,5],[0,3,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w38_tp : TabsP true a4w38_R a4w38_T a4w38_t := mkTabsP (cutsGood a4w38_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w38_PM : List Nat := [2,4,32]
def a4w38_QM : List Nat := [1,8,16,64,128,256,512,1024,2048,4096,8192,0x4000,0x8000]
def a4w38_C16 := toC16 a4w38_t.cuts
def a4w38_K16 := toC16 (a4w38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w38_cfg : DagCfg true a4w38_R a4w38_T a4w38_E a4w38_t 0 0 8191 3 13 8192 0x4002001 0x7fffffffff a4w38_PM a4w38_QM a4w38_C16 a4w38_K16 := mkDagCfg a4w38_B a4w38_tp (by decide +kernel)
def a4w38_dict : List (List Nat) := [[0xcccc,0xaaaa,0xff00,0xf0f0,170,0xfff0,0xffcc,204,0xffaa,0x8c8c,0xff50,0xffc0,0xeaea,240,3084,0x5050],[0xc0c0,0xfafa]]
def a4w38_palS : List (List Nat) := [[0,1,3,2,4,6,7,5,8,9,10,11,12,13,14,15],[16,17,18]]
def a4w38_palH : List (List Nat) := [[0,1,5,7,2,3,6,4,9,8]]
def a4w38_d2_0 : List (List Nat) := readStates a4w38_dict 281479271743489 8 [] (decHints a4w38_palS 36 [0x30023a0051104870,0x2b10056101b300b1,0x694002])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w38_l2_0 : LevelN true a4w38_T 2 a4w38_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w38_palH 0 []) a4w38_cfg (LevelN_nil true a4w38_T 1) rfl rfl (by decide +kernel)
def a4w38_d2 : List (List Nat) := a4w38_d2_0
theorem a4w38_l2 : LevelN true a4w38_T 2 a4w38_d2 := a4w38_l2_0
def a4w38_x2 := toC16 a4w38_d2
theorem a4w38_n2 : 8 = a4w38_d2.length := by decide +kernel
def a4w38_d3_0 : List (List Nat) := readStates a4w38_dict 281479271743489 10 [] (decHints a4w38_palS 56 [0x33b0024380024170,0x2135b002134b0021,0x23027b110216b300,0x924100624105])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w38_l3_0 : LevelN true a4w38_T 3 a4w38_d3_0 :=
  levelStep_fast (nl := 8) (nx := a4w38_x2) (decHints a4w38_palH 12 [0x323217654010]) a4w38_cfg a4w38_l2 a4w38_n2 rfl (by decide +kernel)
def a4w38_d3 : List (List Nat) := a4w38_d3_0
theorem a4w38_l3 : LevelN true a4w38_T 3 a4w38_d3 := a4w38_l3_0
def a4w38_x3 := toC16 a4w38_d3
theorem a4w38_n3 : 10 = a4w38_d3.length := by decide +kernel
def a4w38_d4_0 : List (List Nat) := readStates a4w38_dict 281479271743489 1 [] (decHints a4w38_palS 6 [0x24130])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w38_l4_0 : LevelN true a4w38_T 4 a4w38_d4_0 :=
  levelStep_fast (nl := 10) (nx := a4w38_x3) (decHints a4w38_palH 10 [0x4319520876]) a4w38_cfg a4w38_l3 a4w38_n3 rfl (by decide +kernel)
def a4w38_d4 : List (List Nat) := a4w38_d4_0
theorem a4w38_l4 : LevelN true a4w38_T 4 a4w38_d4 := a4w38_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w38_L : LowN true a4w38_R a4w38_T 5 := lowSearch a4w38_B a4w38_l4 (by decide +kernel)

def a4w32554_T : Nat := 0x7f2a7f2a7f2a7f2a
def a4w32554_R : List Nat := [0,1,2,3]
def a4w32554_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
theorem a4w32554_B : baseOK a4w32554_T a4w32554_R a4w32554_E = true := by decide +kernel
def a4w32554_Z : List SliceD := []
theorem a4w32554_Z_ok : ∀ s ∈ a4w32554_Z, SliceProp true a4w32554_R a4w32554_T s := fun _ h => by cases h
def a4w32554_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w32554_t : Tabs := (a4w32554_C.map (mkCut true a4w32554_Z),[],[[],[1]],[1,3,5,8,9,10,11,12,13,14],[0,2,4,6,7,15])
set_option maxHeartbeats 0 in
theorem a4w32554_tp : TabsP true a4w32554_R a4w32554_T a4w32554_t := mkTabsP (cutsGood a4w32554_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w32554_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,0x4000]
def a4w32554_QM : List Nat := [1,4,16,64,128,0x8000]
def a4w32554_C16 := toC16 a4w32554_t.cuts
def a4w32554_K16 := toC16 (a4w32554_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w32554_cfg : DagCfg true a4w32554_R a4w32554_T a4w32554_E a4w32554_t 0 0 63 10 6 64 0x41041041041041 0xfffffffffffffff a4w32554_PM a4w32554_QM a4w32554_C16 a4w32554_K16 := mkDagCfg a4w32554_B a4w32554_tp (by decide +kernel)
def a4w32554_dict : List (List Nat) := [[0xaaaa,0xff00,0xc0c0,0xcccc,0xf0f0]]
def a4w32554_palS : List (List Nat) := [[0,1,2,3,4,5]]
def a4w32554_palH : List (List Nat) := [[0]]
def a4w32554_d2_0 : List (List Nat) := readStates a4w32554_dict 281479271743489 1 [] (decHints a4w32554_palS 5 [8976])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w32554_l2_0 : LevelN true a4w32554_T 2 a4w32554_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (decHints a4w32554_palH 0 []) a4w32554_cfg (LevelN_nil true a4w32554_T 1) rfl rfl (by decide +kernel)
def a4w32554_d2 : List (List Nat) := a4w32554_d2_0
theorem a4w32554_l2 : LevelN true a4w32554_T 2 a4w32554_d2 := a4w32554_l2_0
def a4w32554_x2 := toC16 a4w32554_d2
theorem a4w32554_n2 : 1 = a4w32554_d2.length := by decide +kernel
def a4w32554_d3_0 : List (List Nat) := readStates a4w32554_dict 281479271743489 1 [] (decHints a4w32554_palS 6 [0x25410])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w32554_l3_0 : LevelN true a4w32554_T 3 a4w32554_d3_0 :=
  levelStep_fast (nl := 1) (nx := a4w32554_x2) (decHints a4w32554_palH 1 [0]) a4w32554_cfg a4w32554_l2 a4w32554_n2 rfl (by decide +kernel)
def a4w32554_d3 : List (List Nat) := a4w32554_d3_0
theorem a4w32554_l3 : LevelN true a4w32554_T 3 a4w32554_d3 := a4w32554_l3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w32554_L : LowN true a4w32554_R a4w32554_T 4 := lowSearch a4w32554_B a4w32554_l3 (by decide +kernel)

def corec_T : Nat := 0x7f2a00267f2a0026
def corec_R : List Nat := [0,1,2,3,4]
def corec_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,2,18)]
theorem corec_B : baseOK corec_T corec_R corec_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem corec_slice0 : SliceProp true corec_R corec_T (0x5555555555555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) corec_B a4w61442_B a4w61442_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice1 : SliceProp true corec_R corec_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true) :=
  mkSlice (w := 1) corec_B a4w35066_B a4w35066_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice2 : SliceProp true corec_R corec_T (0xcccccccccccccccc,7,[0,2,3,4],true) :=
  mkSlice (w := 2) corec_B a4w36350_B a4w36350_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice3 : SliceProp true corec_R corec_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) corec_B a4w64006_B a4w64006_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice4 : SliceProp true corec_R corec_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) corec_B a4w29186_B a4w29186_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice5 : SliceProp true corec_R corec_T (0xff00ff00ff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) corec_B a4w10790_B a4w10790_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice6 : SliceProp true corec_R corec_T (0xff00ff00ff00ff00,3,[0,1,2,4],false) :=
  mkSlice (w := 8) corec_B a4w32512_B a4w32512_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice7 : SliceProp true corec_R corec_T (0xffff0000ffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) corec_B a4w38_B a4w38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice8 : SliceProp true corec_R corec_T (0xffff0000ffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) corec_B a4w32554_B a4w32554_L (by decide +kernel)
def corec_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],true),(0xcccccccccccccccc,7,[0,2,3,4],true),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xff00ff00ff00ff00,3,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
theorem corec_Z_ok : ∀ s ∈ corec_Z, SliceProp true corec_R corec_T s := by
  intro s h
  simp only [corec_Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact corec_slice0
  · exact corec_slice1
  · exact corec_slice2
  · exact corec_slice3
  · exact corec_slice4
  · exact corec_slice5
  · exact corec_slice6
  · exact corec_slice7
  · exact corec_slice8
def corec_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(1,0,1)]),(0,[(2,1,2)]),(3,[(2,0,2)]),(0,[(2,1,3)]),(3,[(2,0,3)]),(5,[(1,0,2)]),(2,[(2,0,1)]),(3,[(1,0,2)]),(3,[(1,0,2),(1,1,2)]),(5,[(2,0,2)]),(3,[(1,0,3)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,0,3)]),(5,[(2,0,3)]),(7,[(1,0,3)]),(5,[(0,0,3)]),(2,[(1,0,2),(3,0,3)]),(0,[(2,0,3)]),(5,[(3,0,3)]),(5,[(1,2,3)]),(3,[(1,0,2),(2,1,3)]),(3,[(2,1,3)]),(3,[(2,1,3),(2,2,3),(1,0,2)]),(5,[(3,2,3)]),(2,[(1,0,2),(1,2,3)]),(3,[(1,0,2),(1,2,3)]),(5,[(1,0,3)]),(5,[(0,1,2)]),(8,[(0,1,2)]),(5,[(2,1,2)]),(2,[(2,0,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(7,[(2,0,3)]),(2,[(2,0,2),(3,0,3)]),(0,[(1,1,3)]),(3,[(2,0,2),(2,1,3)]),(2,[(0,0,3)]),(7,[(0,1,2)]),(3,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(7,[(1,0,2)]),(2,[(3,0,3)]),(2,[(3,0,3),(1,1,3)]),(2,[(3,0,3),(1,1,4)]),(2,[(2,0,1),(1,1,3),(3,0,3)]),(3,[(1,1,3)]),(2,[(3,0,3),(2,1,4)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(3,[(3,0,3)]),(2,[(1,1,2)]),(5,[(3,0,2)]),(3,[(3,0,2)]),(3,[(2,2,3)]),(5,[(2,2,3)]),(2,[(1,1,3)]),(3,[(3,2,3)]),(2,[(3,1,3)]),(2,[(3,0,1),(3,1,3)]),(2,[(1,0,3),(3,1,3)]),(2,[(2,1,2),(3,1,3)]),(2,[(3,1,3),(2,2,3)]),(4,[(2,2,3)]),(3,[(2,1,3),(2,2,3)]),(3,[(1,2,3)]),(2,[(1,2,3)]),(2,[(3,2,3)])]
def corec_t : Tabs := (corec_C.map (mkCut true corec_Z),[],[[]],[1,2,5,17,19,21,24,25,26,27,28,29,30],[0,3,4,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,31])
set_option maxHeartbeats 0 in
theorem corec_tp : TabsP true corec_R corec_T corec_t := mkTabsP (cutsGood corec_Z_ok (by decide +kernel)) (by decide +kernel)
def corec_PM : List Nat := [2,4,32,0x20000,0x80000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def corec_QM : List Nat := [1,8,16,64,128,256,512,1024,2048,4096,8192,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x80000000]
def corec_C16 := toC16 corec_t.cuts
def corec_K16 := toC16 (corec_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem corec_cfg : DagCfg true corec_R corec_T corec_E corec_t 78 78 0x7ffff 13 19 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 := mkDagCfg corec_B corec_tp (by decide +kernel)
def corec_dict : List (List Nat) := [[0xaaaaaaaa,0xffff0000,0xff00ff00,0xf0f0f0f0,0xcccccccc,0xffaaff00,0x8888cccc,0xc0c0c0c0,0xffaaffaa,0xc0c0cccc,0xc0c0c0c,0xffffff00,0x8080c0c0,0xaa00aa,0x888888cc,0x888c888c],[0xffccffcc,0xffcc,0xffaa,0xcc00cc,0xfff0fff0,0x88888c8c,0xff00aa,0xff00,0xf5f5f0f0,0xffff00aa,0xf0f0fafa,0xff0aff0a,0xff88ffcc,0x8080c0c,0xff00ffaa,0xf0f0000],[0x55555500,0xc4c4c0c0,0xff80ffc0,0x7f7f0000,0x4400cc,0x8800cc,0x55550000,0xffffaaaa,0xc000cc,0xc0c0c8c8,0xcccc0000,0xaaffaaaa,0xff55ff00,0xffffffaa,0xfffff0f0,0xff0000],[0xa0a0a0a,0xfafafafa,0xaaaa0000,0x2a2a2a2a,0xaaaaeaea,0xaaaaffaa,0x55005500,0x88cc8888,0xcccc0088,0xcccccc88,0x77003300,0x77007700,0x7f003f00,0x80808080,0xf0f00000,0xffff00f0],[0xcc00cc0c,0xcccc000c,0xffc0ffcc,0xffeeffcc,0xfff0,0x55555050,0xafafaaaa,0xf000f0,0x33003300,0xaaaaaa00,0xcc00cc00,0xcc88cc00,0xff0fff00,0xffaa0000,0xaaaa,0xc0c0ffcc],[0xaaaa00aa,0xc0c000cc,0x808080c,0xc0cffae,0xf080f0c,0xf0c0f0c,0xf0e0f0c,0x5d5d5d0c,0x7f007700,0x808080c0,0xffffc0c0,0x8088c0cc,0x80aa88aa,0x80c088cc,0x80f0c0f0,0xf080f0c0],[0xf7f0f3f0,0xff8cff8c,0x8f88cfcc,0xff80ff88,0xc0c0ffea,0xc0c4c0cc,0xc0d0c0f0,0xc0f0c8fa,0xc4f5c0f0,0xd5d5d5c0,0xf0c0f0c0,0xf0c0fac8,0xf0e0f0c0,0xf3f2f3f0,0xf5c4f0c0,0xcfcecfcc],[0xd5c0ddcc,0xbbaabbaa,0xbfaabbaa,0x5000f0,0xaf00aa,0xc400c4,0xc800c8,0xcc0044,0xcc0088,0xcc00c0,0xff000a,0xaff0a0a,0xf000f00,0xf0a0f00,0xfaf00aa,0x2a2a2222],[0x30303030,0x33223300,0x3f003300,0x40404444,0x5550fff0,0x70703030,0x80808888,0x8800cc00,0xf000f000,0xf8f8fcfc,0x8c8c8888,0xaa00aa00,0xaaa0fff0,0xc000cc00,0xc0c0c0cc,0xeaeaeeee],[0xcc00cc44,0xcc00cc88,0xcc04cc04,0xcc08cc08,0xcc0ccc00,0xcc44cc00,0xcccc0044,0xcccc0404,0xcccc0808,0xf0a0f000,0xf0a0ffaa,0xf5f5f500,0xfa00fafa,0xfafafa00,0xfcfcfcfc,0xff00fffa],[0xff55f050,0xff55ff50,0xffaaf0a0,0xfff05550,0xfff0aaa0,0xfffafff0,0xf0f0fffa,0xf5f5f5f0,0xfafa,0xfa00fa,0xff00f0,0xf0a0f0a,0xf0f0a0a,0xf0f0f00,0x55505550,0xffff0a0a]]
def corec_palS_len : List Nat := [0,1,3,2,0,4,3,11,20,35,98]
def corec_palS_syms : List (List Nat) := [[0,1,2,3,4,5,6,7,9,10,8,12,13,15,16,17],[21,22,25,26,27,29,31,32,11,14,18,19,23,28,30,33],[34,35,39,40,42,43,44,45,46,47,49,50,20,24,37,38],[41,48,51,52,53,54,55,56,57,58,59,63,64,65,66,67],[68,69,70,71,74,77,78,79,170,171,172,173,174,175,176,36],[60,61,62,72,73,75,76,80,81,82,83,84,85,86,87,88],[89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104],[105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120],[121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136],[137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152],[153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168],[169]]
def corec_palH_len : List Nat := [0,0,4,2,2,0,3,20,56,76,56]
set_option maxRecDepth 16384 in
def corec_palH_syms : List (List Nat) := [[0,1,4,7,3,5,2,8,20,49,76,9,11,15,16,24],[26,28,35,39,46,50,52,58,61,66,68,77,78,83,87,18],[19,21,22,23,25,30,32,33,37,40,41,42,43,44,47,51],[60,67,73,75,79,80,81,82,84,85,86,88,89,90,91,92],[93,94,96,97,98,99,100,102,103,104,105,106,107,108,110,111],[115,117,118,121,123,153,154,13,14,27,34,48,54,57,59,63],[64,69,71,72,74,95,101,109,112,113,114,116,119,120,122,124],[125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140],[141,142,143,144,145,146,147,148,149,150,151,152,155,156,157,158],[159,160,161,162,163,164,165,166,167,168,169,170,171,172,174,209],[210,211,214,10,12,17,29,31,36,38,45,53,55,56,62,65],[70,173,175,176,177,178,179,180,181,182,183,184,185,186,187,188],[189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204],[205,206,207,208,212,213,215,216,217,218,219]]
def c_states (k : Nat) (packets : List (Nat × Nat)) : List (List Nat) :=
  readStates corec_dict 4294967297 k [] (huffFrames corec_palS_len corec_palS_syms packets)
def c_hints := huffFrames corec_palH_len corec_palH_syms
theorem c_step2 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 1 78 78 0 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms [] xs hs = true) : LevelN true corec_T 2 xs :=
  levelStep_fast (nl := 0) (nx := []) hs corec_cfg (LevelN_nil true corec_T 1) rfl rfl h
def c_d2_0 : List (List Nat) := c_states 1 [(5,0x4d591c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l2_0 : LevelN true corec_T 2 c_d2_0 :=
  c_step2 (c_hints []) (by decide +kernel)
def c_d2 : List (List Nat) := c_d2_0
theorem c_l2 : LevelN true corec_T 2 c_d2 := c_l2_0
def c_x2 : List (List (List Nat)) := groups 1 c_d2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq2 : c_x2 = toC16 c_d2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n2 : 1 = c_d2.length := by decide +kernel
theorem c_step3 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 2 78 78 1 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x2 xs hs = true) : LevelN true corec_T 3 xs :=
  levelStep_fast (nl := 1) (nx := c_x2) hs corec_cfg c_l2 c_n2 c_eq2 h
def c_d3_0 : List (List Nat) := c_states 11 [(56,0x5597d6e1937b560575a096f8d3a8d052dbcf0da78f3702a7c064e38b4829591c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l3_0 : LevelN true corec_T 3 c_d3_0 :=
  c_step3 (c_hints [(2,0xe3e3)]) (by decide +kernel)
def c_d3 : List (List Nat) := c_d3_0
theorem c_l3 : LevelN true corec_T 3 c_d3 := c_l3_0
def c_x3 : List (List (List Nat)) := groups 1 c_d3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq3 : c_x3 = toC16 c_d3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n3 : 11 = c_d3.length := by decide +kernel
theorem c_step4 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 3 78 78 11 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x3 xs hs = true) : LevelN true corec_T 4 xs :=
  levelStep_fast (nl := 11) (nx := c_x3) hs corec_cfg c_l3 c_n3 c_eq3 h
def c_d4_0 : List (List Nat) := c_states 64 [(192,0x18ea55e18cef8c477c60c5a462bb74629ad0e19331a314ac4e18a6b95e18a9f18b9f183169185a639ae188b41b862bd68c556d18ab5a318d5a318c4f870c45a46295fae1832622d3ae076c81a9c75d44702b9aa3815ceb7426b9e0a8af482b9f2f42e69b7b5c),(192,0xf72b8c5b7a8c31ddf188b4b612f26a8cf6b8c45a6b0c5475bc31545bc315cf37862a937867b2919338c4b7c6d39237951ab0c53586f0c575a314b70bc32e6bd786551a328d582f0cabad19535fcf0c9ac6bb863a9d78631abcdc307aad7860f51af0c547abc),(9,0x18f6fc6d39)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_0 : LevelN true corec_T 4 c_d4_0 :=
  c_step4 (c_hints [(16,0x38e4e4dd76b35c5ff589c5f35ead572b0d99f)]) (by decide +kernel)
def c_d4_1 : List (List Nat) := c_states 31 [(176,0x62b9c9f0c6ef44f862bc7d183563e8c68fe30647f07b86b8c1e1fc6287f18383f8c40fea31dfde8c3654e8c75f7a307b7bd18353de8c7777a32ef21d95cd186cb9d180f261b0f186fef1bf738c5f7c637b8b418aa9de1877ae31ddf188b5d61937b58c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_1 : LevelN true corec_T 4 c_d4_1 :=
  c_step4 (c_hints [(8,0x6aee6ab55dccb3393)]) (by decide +kernel)
def c_d4 : List (List Nat) := (c_d4_0 ++ c_d4_1)
theorem c_l4 : LevelN true corec_T 4 c_d4 := (LevelN_append c_l4_0 c_l4_1)
def c_x4 : List (List (List Nat)) := groups 4 c_d4_0 ++ groups 2 c_d4_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq4 : c_x4 = toC16 c_d4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n4 : 95 = c_d4.length := by decide +kernel
theorem c_step5 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 4 78 78 95 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x4 xs hs = true) : LevelN true corec_T 5 xs :=
  levelStep_fast (nl := 95) (nx := c_x4) hs corec_cfg c_l4 c_n4 c_eq4 h
def c_d5_0 : List (List Nat) := c_states 64 [(192,0x3764c1aea465d4c735c315d417c315d5e7c315d4e7c315d567c315d467c315dc62b9a0dc315d5a7c315dc3d18ae6918ac68c5750fc3862ba918aa8fd70c1aea53e1835315d4eb815df3a83c25a6bb82bbe7c63a2d20aea07463a90f4702b9ab5c),(192,0x315cd4df0c1aea1be18ed931bbd58bc306babaf862b9a6be18aeaabe07657503860d7515f0c554797c30644be87794c1a9a2ea6fb24c1aee31d0ba463aa4e870c57525f0c498aa8c4e1a6d7718e8b48c7521d8e18aea8be1835d48c55468bc31db26),(64,0x315cd5df0c5546bb862aa33be12f26ba8c745a93862bab6f862b9a6dc315cd2df0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_0 : LevelN true corec_T 5 c_d5_0 :=
  c_step5 (c_hints [(144,0x87aafbaf67a2ea8e3bc1fbb1e7d9f779dca25785c6b35db9de917a34dbbde17cde1772f48b917a177bcfe7a35a7f3f6f0bbbb2b763fe7f37981ca872c1fe6072fedf655abe6ef7f3a1bce7b3dc1d8de37efbb5dcec0ee0c1db1ede25d62fe7f69d66b365b91b69b8de1bc3727ae62e7d9f13173e857a5f97cb25f8f574bf2f6a5f96ab25e566b)]) (by decide +kernel)
def c_d5_1 : List (List Nat) := c_states 64 [(192,0x33463ae744bc569fa30644be87794c1a9a2ea6fb24c1ae8b462b993f463a2c2e825e4d748f0c57563f0c57348fc315d50fc315d5db862b8c57575864caa34da99ec93107eb8c57efa8c315c62ba96c25e98ae315d4d618aa8def8624c5546ac),(192,0x34ff530ff5377f5337f24c1d7f2625fc98e7f2629fd718ac7fc60d43fea315d9dd18aefbf462baefd18ae8ee8c576dfa315d7dd076577ce8c1a98aed2f462ba6fd18aeebf462baafd18aecbf462ba2fd18aef3f462bb7ba31db26377a4bd18ea9d1bf753265718ab3f),(5,0xcbfd4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_1 : LevelN true corec_T 5 c_d5_1 :=
  c_step5 (c_hints [(148,0x1f3890ea0e844f400e3f178bdda5e951e5472789ed5acd69f54773b9aed4e93cde7cbb9ac5e2c3667fcc0f7379c99677a7a6caa781f17516690ff610c8f65e48c7a3d0fd743c3c29066339bb4743ef79bc1ec3bee8796f73eec43bddb7244313a19eeb77adc35d77e5e4efb9dc21dd85bcdd6697e365be2c37e3c6eaba6f739ecf782fdae07eec)]) (by decide +kernel)
def c_d5_2 : List (List Nat) := c_states 14 [(73,0x978bffc61b3b78c99bff8c366ef18ffa9a6d4c07a986c324b4d8f264e8f24bca61be3930dfd936ff2ba8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_2 : LevelN true corec_T 5 c_d5_2 :=
  c_step5 (c_hints [(30,0x7af25bd2fa92d35ea70ebd2bf5e67bac11eafd3f016b0a7ea14f)]) (by decide +kernel)
def c_d5 : List (List Nat) := (c_d5_0 ++ (c_d5_1 ++ c_d5_2))
theorem c_l5 : LevelN true corec_T 5 c_d5 := (LevelN_append c_l5_0 (LevelN_append c_l5_1 c_l5_2))
def c_x5 : List (List (List Nat)) := groups 4 c_d5_0 ++ groups 4 c_d5_1 ++ groups 1 c_d5_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq5 : c_x5 = toC16 c_d5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n5 : 142 = c_d5.length := by decide +kernel
theorem c_step6 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 5 78 78 142 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x5 xs hs = true) : LevelN true corec_T 6 xs :=
  levelStep_fast (nl := 142) (nx := c_x5) hs corec_cfg c_l5 c_n5 c_eq5 h
def c_d6_0 : List (List Nat) := c_states 48 [(192,0x4b0cc57549c315d487864caea34d95d4670c57559e12f15d467859f15d5a7864caea070c995d4a784bc57515c315d527859c3315d4c70c6aeba918aea2bc6e18aea13c32f8aea462ba67462ba81f0e18aea83c369932baa8e18aeaffe1a6caeae3c),(127,0x18ede31bbc4bc9930644be8e7e87794b3e9b532f935306a64d8f5345d4d47a9b8ea6fb24978d5d7518ae68c5770f462ba17412f15d447864caea34d95d49b862aa30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_0 : LevelN true corec_T 6 c_d6_0 :=
  c_step6 (c_hints [(192,0x2ed4976c89213fab5d20802f7ca59d89026c22d3f84356170b0267b7b4160bedcdc2c170b858ac00b1da5b7d15bc9b8a4337057ea92ad6d6a1750ba52232354921a7e52d4483a7555d6a6b95eaeb2564902446a92a8b3f296a2b265448273099dbfe224aa8679149f926b1fe46a00422fca5a89057f080a),(192,0xac916719813399cce6604c924c92767649a799c912f8a0a53e1a05d02f97e29269582081225039f67c852c9272ea86ef5b20aaf6cc54e9bf914c3ff78d1248220ab7e2a241fa9ed4f532d24cb4cb93d11165ca4290edf29797120901735ade91cf77a2be1c160b92409905213be52eec481dfc9850dab8),(192,0xadc524d8d72be0122f608a0c2cf3e6bd920ae5f2756aba3301a6d369b4e0e9899004e86983dc2138fa1db6db60dc0ea753e69a66f774f3766ecdddb603c366791ffbaaf2be9f87a1fbb26ed63ee348affff1eb68f7bd62cf049026023225231f47c852c922a5aa5d626e2920822667f8244a093c4f90a5924),(192,0x2402646d2214258d961fdae37c104833b3911db67b24850a45ed941fa15c106ce1fd5ae2983e02182914765fbe531fea740000426b26b5010a12aecb77fa7dff8fd78cc000012b3dfa1dc7b6cb249259a496db4eecbf5fabd24a8d6db6ee5bfbe2f59a4925dcb76bf07aa9c00636e485042c0be6),(192,0xcbc0cc6733b3ece7339edb6db46f27bff5fedb0efeb5ff8feb793b1c3f9ded78000000000004acbd52096457febedf24a80879aca182916a597eaa60000017b326f6a850a6f52d4bcfea4fc4eb7d40000a80005237f23ca18a17fae3d4304ec99db6c02142bb07c7d74aeb2a3f5dbdcff5d75e6f00000092a8fc8),(101,0x1b6c924925b6ddbfedffadf4921bea69a22e22e28a22e22c975a92d249248975a92db77d9ff9be924f7a00000000000099c06184f647c68d399cdf7)]) (by decide +kernel)
def c_d6 : List (List Nat) := c_d6_0
theorem c_l6 : LevelN true corec_T 6 c_d6 := c_l6_0
def c_x6 : List (List (List Nat)) := groups 3 c_d6_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq6 : c_x6 = toC16 c_d6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n6 : 48 = c_d6.length := by decide +kernel
theorem c_step7 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 6 78 78 48 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x6 xs hs = true) : LevelN true corec_T 7 xs :=
  levelStep_fast (nl := 48) (nx := c_x6) hs corec_cfg c_l6 c_n6 c_eq6 h
def c_d7_0 : List (List Nat) := c_states 13 [(83,0x97a65f4b3e534da99324c6aeba8315d49b862ba8ce18aea070c57515c315d51b862bab0e18aeae3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_0 : LevelN true corec_T 7 c_d7_0 :=
  c_step7 (c_hints [(192,0x18d8e666748e5961cc78b8bb61b683e1a66644fb5d7db3332fafafafb3332fafafafafafb6b0001200007680007d00018016b802401002003e800a00006ad76ad774c67e319f56b80c0c0c0c0c0c0c0c0c0f0000000000000134090011c00220001ba0000300140000),(192,0x1423b6d474747462844476db6626dbd9888a11a3a3a3a31119492ae921422bd1a45452a4904921d0526532d94c44508888a111d1d1d1d1d1d1d1d142222000000200000006003ae009004ae0010074005000026674ccedb4cccedb4cccb1b1b1b1b1b1edb4cccb2e4c36cb6363),(192,0x180081041b6db6cba73bece7db6fdfdfdfdfdfdfdfdfdfd000c0003f6000000060264003d735c000400801fa00280001b6db6cb3d2e774bdb683838383838383838383c06804b585dc1041040009da6afa608eca46eb6197b83d8b0a5db49ba6d9edb088a11111),(192,0x22ac35333228444677c7c77d8ed0490533322844470f0f0f0f4d5aac4f351e6664f32006dceb1e7556c62833b33323468d1a51a36160d1b332366468d1a3468d5dc13f62664c02409d824e81b041a03733e1e67525694c94f5a52521111111110036b6b6b6b6b6b6b6952858da850888c1041008c),(192,0x44736924a563dad4f7211422222222225491511ad5ae23232323142223bb412416ad71ebad8e7a2844448c8c8c8c011b4dcc13c9bdd5ae4cb8c506a7ab5d7b53e3d4cb366c2c9b3756ba6cd9b366cd9b366cdda680602082082081235a4b29999111422222845088888e1e1e1e1952),(77,0x999d33a66666576c6aaa22bd5ae99992ad5b52d56add5ae99995ab56ad5ab7973d8a89ea00fab5d33327991596f0e2b5ab56ad)]) (by decide +kernel)
def c_d7 : List (List Nat) := c_d7_0
theorem c_l7 : LevelN true corec_T 7 c_d7 := c_l7_0
def c_x7 : List (List (List Nat)) := groups 1 c_d7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq7 : c_x7 = toC16 c_d7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n7 : 13 = c_d7.length := by decide +kernel
theorem c_step8 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 7 78 78 13 0x7ffff 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x7 xs hs = true) : LevelN true corec_T 8 xs :=
  levelStep_fast (nl := 13) (nx := c_x7) hs corec_cfg c_l7 c_n7 c_eq7 h
def c_d8_0 : List (List Nat) := c_states 1 [(7,0x62ba8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l8_0 : LevelN true corec_T 8 c_d8_0 :=
  c_step8 (c_hints [(42,0x55ca6e4d631b191931294a5294a5294a52944f8c376b995fae4756eb1294a5)]) (by decide +kernel)
def c_d8 : List (List Nat) := c_d8_0
theorem c_l8 : LevelN true corec_T 8 c_d8 := c_l8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem corec_L : LowN true corec_R corec_T 9 := lowSearch corec_B c_l8 (by decide +kernel)
end PEqualNP.Outside.V_meta_127193__k13.Free



namespace PEqualNP.Outside.V_meta_127193__k13
-- Signed resource model adapted from aenkod, L-meta-127414, PR 142036 (Apache-2.0).
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; exact hx.imp_right fun h => Or.inr h
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; exact hx.imp_right fun h => Or.inr (Or.inr h)
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega

def Rising (a b : Bool) : Prop := a = true → b = true

lemma rising_eq {a b : Bool} (h : a = b) : Rising a b := by
  intro ha
  exact h.symm.trans ha

lemma rising_values {a b : Bool} (h : Rising a b) (hne : a ≠ b) : a = false ∧ b = true := by
  cases a <;> cases b <;> simp_all [Rising]

lemma rising_op (d : Bool) {a b c e : Bool} (ha : Rising a b) (hc : Rising c e) :
    Rising (bif d then a || c else a && c) (bif d then b || e else b && e) := by
  cases d
  · intro h
    simp only [Bool.cond_false, Bool.and_eq_true] at h ⊢
    exact ⟨ha h.1, hc h.2⟩
  · intro h
    simp only [Bool.cond_true, Bool.or_eq_true] at h ⊢
    exact h.imp ha hc

lemma rising_chain_eq (a b c d : Bool) (ab : Rising a b) (bc : Rising b c) (cd : Rising c d) :
    a = b ∨ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Rising]

def RowsUp (S : Finset ℕ) (i j : ℕ) : Prop :=
  ∀ w ∈ S, Rising (w.testBit i) (w.testBit j)

def RowsEq (S : Finset ℕ) (i j : ℕ) : Prop :=
  ∀ w ∈ S, w.testBit i = w.testBit j

lemma RowsUp.binary {i j a b : ℕ} {U : Finset ℕ} (d : Bool)
    (h : RowsUp (insert a (insert b U)) i j) : RowsUp (insert (op d a b) U) i j := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · rw [op_bit, op_bit]
    exact rising_op d (h a (by simp)) (h b (by simp))
  · exact h w (by simp [hw])

lemma RowsEq.binary {i j a b : ℕ} {U : Finset ℕ} (d : Bool)
    (h : RowsEq (insert a (insert b U)) i j) : RowsEq (insert (op d a b) U) i j := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · rw [op_bit, op_bit, h a (by simp), h b (by simp)]
  · exact h w (by simp [hw])

lemma RowsUp.complement {i j a m : ℕ} {U : Finset ℕ}
    (h : RowsUp (insert a U) i j) (ha : a.testBit i = a.testBit j)
    (hm : m.testBit i = m.testBit j) : RowsUp (insert (a ^^^ m) U) i j := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · apply rising_eq
    rw [Nat.testBit_xor, Nat.testBit_xor, ha, hm]
  · exact h w (by simp [hw])

lemma RowsEq.complement {i j a m : ℕ} {U : Finset ℕ}
    (h : RowsEq (insert a U) i j) (hm : m.testBit i = m.testBit j) :
    RowsEq (insert (a ^^^ m) U) i j := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · rw [Nat.testBit_xor, Nat.testBit_xor, h a (by simp), hm]
  · exact h w (by simp [hw])

lemma Live.rowsEq {m T k t i j : ℕ} {S : Finset ℕ} (h : Live R m T k t S)
    (hm : m.testBit i = m.testBit j) (hs : RowsEq S i j) : T.testBit i = T.testBit j := by
  revert hs
  induction h with
  | stop => exact fun hh => hh T (by simp)
  | un _ ih => exact fun hh => ih (hh.complement hm)
  | @bi k t d a b U hab hal h ih => exact fun hh => ih (hh.binary d)

lemma Live.rowsUp_zero {m T k t i j : ℕ} {S : Finset ℕ} (h : Live R m T k t S)
    (ht : t = 0) (hs : RowsUp S i j) : Rising (T.testBit i) (T.testBit j) := by
  revert ht hs
  induction h with
  | stop => exact fun _ hh => hh T (by simp)
  | un _ _ => intro hh; omega
  | @bi k t d a b U hab hal h ih => exact fun hh hs => ih hh (hs.binary d)

lemma Live.oneNot_chain {m T k t i j p q : ℕ} {S : Finset ℕ} (h : Live R m T k t S)
    (hmij : m.testBit i = m.testBit j) (hmpq : m.testBit p = m.testBit q)
    (hi : T.testBit i = true) (hj : T.testBit j = false)
    (hp : T.testBit p = true) (hq : T.testBit q = false) :
    t ≤ 1 → RowsUp S i j → RowsUp S j p → RowsUp S p q → False := by
  induction h with
  | stop =>
    intro _ first _ _
    exact Bool.false_ne_true (hj.symm.trans (first T (by simp) hi))
  | @un k t a U hl ih =>
    intro ht first middle last
    have ht0 : t = 0 := by omega
    have h := rising_chain_eq _ _ _ _ (first a (by simp)) (middle a (by simp)) (last a (by simp))
    rcases h with ha | ha
    · exact Bool.false_ne_true (hj.symm.trans (hl.rowsUp_zero ht0 (first.complement ha hmij) hi))
    · exact Bool.false_ne_true (hq.symm.trans (hl.rowsUp_zero ht0 (last.complement ha hmpq) hp))
  | @bi k t d a b U hab hal hl ih =>
    intro ht first middle last
    exact ih ht (first.binary d) (middle.binary d) (last.binary d)

def RisesOnly (S : Finset ℕ) (w i j : ℕ) : Prop :=
  (∀ z ∈ S, z ≠ w → z.testBit i = z.testBit j) ∧ w.testBit i = false ∧ w.testBit j = true

def Conflict (m T : ℕ) (S : Finset ℕ) (w : ℕ) : Prop :=
  ∃ i j p q, RisesOnly S w i j ∧ RisesOnly S w p q ∧
    (m.testBit i = true ∧ m.testBit j = true) ∧ (m.testBit p = true ∧ m.testBit q = true) ∧
    (T.testBit i = true ∧ T.testBit j = false) ∧ (T.testBit p = false ∧ T.testBit q = true)

lemma RisesOnly.rising {S : Finset ℕ} {w i j z : ℕ} (h : RisesOnly S w i j) (hz : z ∈ S) :
    Rising (z.testBit i) (z.testBit j) := by
  by_cases e : z = w
  · subst z
    intro _
    exact h.2.2
  · exact rising_eq (h.1 z hz e)

lemma RisesOnly.un_keep {m a w i j : ℕ} {U : Finset ℕ} (hne : a ≠ w)
    (hm : m.testBit i = m.testBit j) (h : RisesOnly (insert a U) w i j) :
    RisesOnly (insert (a ^^^ m) U) w i j := by
  refine ⟨?_, h.2⟩
  intro z hz hzw
  rcases Finset.mem_insert.mp hz with rfl | hz
  · rw [Nat.testBit_xor, Nat.testBit_xor, h.1 a (by simp) hne, hm]
  · exact h.1 z (by simp [hz]) hzw

lemma RisesOnly.un_turn {m a i j : ℕ} {U : Finset ℕ} (ha : a ∉ U)
    (hmi : m.testBit i = true) (hmj : m.testBit j = true)
    (h : RisesOnly (insert a U) a i j) : RisesOnly (insert (a ^^^ m) U) (a ^^^ m) j i := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz hne
    have hz' := (Finset.mem_insert.mp hz).resolve_left hne
    exact (h.1 z (by simp [hz']) (fun e => ha (e ▸ hz'))).symm
  · rw [Nat.testBit_xor, h.2.2, hmj]; rfl
  · rw [Nat.testBit_xor, h.2.1, hmi]; rfl

lemma RisesOnly.bi_keep {a b w i j : ℕ} {U : Finset ℕ} (d : Bool)
    (ha : a ≠ w) (hb : b ≠ w) (h : RisesOnly (insert a (insert b U)) w i j) :
    RisesOnly (insert (op d a b) U) w i j := by
  refine ⟨?_, h.2⟩
  intro z hz hne
  rcases Finset.mem_insert.mp hz with rfl | hz
  · rw [op_bit, op_bit, h.1 a (by simp) ha, h.1 b (by simp) hb]
  · exact h.1 z (by simp [hz]) hne

lemma RisesOnly.bi_turn {m T k t a b w i j : ℕ} {U : Finset ℕ} (d : Bool)
    (hw : w ∉ U) (hm : m.testBit i = m.testBit j)
    (h : RisesOnly (insert a (insert b U)) w i j) (hne : T.testBit i ≠ T.testBit j)
    (hl : Live R m T k t (insert (op d a b) U)) :
    RisesOnly (insert (op d a b) U) (op d a b) i j := by
  have onU : RowsEq U i j := fun z hz => h.1 z (by simp [hz]) (fun e => hw (e ▸ hz))
  have key : (op d a b).testBit i ≠ (op d a b).testBit j := by
    intro he
    apply hne
    apply hl.rowsEq hm
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact he
    · exact onU z hz
  have hdir : Rising ((op d a b).testBit i) ((op d a b).testBit j) := by
    rw [op_bit, op_bit]
    exact rising_op d (h.rising (by simp)) (h.rising (by simp))
  exact ⟨fun z hz hne => onU z ((Finset.mem_insert.mp hz).resolve_left hne), rising_values hdir key⟩

lemma Live.no_conflict_tight {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) :
    (∀ n < k, ¬ Sol Z0 m T n (C m S)) → S.card + t = k + 1 →
    ∀ w ∈ S, ¬ Conflict m T S w := by
  induction h with
  | stop =>
    intro _ _ w hw hc
    have he : w = T := by simpa using hw
    subst w
    obtain ⟨i, j, p, q, first, last, m1, m2, f1, f2⟩ := hc
    exact Bool.false_ne_true (first.2.1.symm.trans f1.1)
  | @un k t a U hl ih =>
    intro hm tight w hw hc
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have child := hu.min hl hm
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have bound := child.size.1
    rw [Finset.card_insert_of_notMem hf] at bound
    have ha : a ∉ U := by
      intro ha
      rw [Finset.insert_eq_of_mem ha] at tight
      omega
    have childT : (insert (a ^^^ m) U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem ha] at tight
      rw [Finset.card_insert_of_notMem hf]
      omega
    obtain ⟨i, j, p, q, first, last, m1, m2, f1, f2⟩ := hc
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply ih child.2 childT (w ^^^ m) (by simp)
      exact ⟨q, p, j, i, last.un_turn ha m2.1 m2.2, first.un_turn ha m1.1 m1.2,
        ⟨m2.2,m2.1⟩, ⟨m1.2,m1.1⟩, ⟨f2.2,f2.1⟩, ⟨f1.2,f1.1⟩⟩
    · have hne : a ≠ w := fun e => ha (e.symm ▸ hw)
      apply ih child.2 childT w (by simp [hw])
      exact ⟨i, j, p, q, first.un_keep hne (m1.1.trans m1.2.symm),
        last.un_keep hne (m2.1.trans m2.2.symm), m1, m2, f1, f2⟩
  | @bi k t d a b U hab hal hl ih =>
    intro hm tight w hw hc
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have child := hu.min hl hm
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have bound := child.size.1
    rw [Finset.card_insert_of_notMem hf] at bound
    have hb : b ∉ U := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at tight
      have h := Finset.card_insert_le a U
      omega
    have ha : a ∉ insert b U := by
      intro ha
      rw [Finset.insert_eq_of_mem ha, Finset.card_insert_of_notMem hb] at tight
      omega
    have childT : (insert (op d a b) U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb] at tight
      rw [Finset.card_insert_of_notMem hf]
      omega
    obtain ⟨i, j, p, q, first, last, m1, m2, f1, f2⟩ := hc
    by_cases hwU : w ∈ U
    · have hneA : a ≠ w := fun e => ha (Finset.mem_insert_of_mem (e.symm ▸ hwU))
      have hneB : b ≠ w := fun e => hb (e.symm ▸ hwU)
      apply ih child.2 childT w (by simp [hwU])
      exact ⟨i, j, p, q, first.bi_keep d hneA hneB, last.bi_keep d hneA hneB, m1, m2, f1, f2⟩
    · apply ih child.2 childT (op d a b) (by simp)
      have a1 : T.testBit i ≠ T.testBit j := by simp [f1.1, f1.2]
      have a2 : T.testBit p ≠ T.testBit q := by simp [f2.1, f2.2]
      exact ⟨i, j, p, q, first.bi_turn d hwU (m1.1.trans m1.2.symm) a1 hl,
        last.bi_turn d hwU (m2.1.trans m2.2.symm) a2 hl, m1, m2, f1, f2⟩


def viewWire {α : Type} (row : α → ℕ) (w : ℕ) : Free.Wire α := fun r => w.testBit (row r)

lemma view_complement {α : Type} {row : α → ℕ} {m : ℕ} (hm : ∀ r, m.testBit (row r) = true) (w : ℕ) :
    viewWire row (w ^^^ m) = Free.inv (viewWire row w) := by
  funext r
  simp [viewWire, Free.inv, Nat.testBit_xor, hm r]

lemma view_op {α : Type} (row : α → ℕ) (d : Bool) (a b : ℕ) :
    viewWire row (op d a b) = Free.combine d (viewWire row a) (viewWire row b) := by
  funext r
  cases d <;> simp [viewWire, Free.combine, op_bit]

noncomputable def constMass {α : Type} (row : α → ℕ) (S : Finset ℕ) : ℕ :=
  ∑ w ∈ S, Free.cost (viewWire row w)

lemma constMass_insert_le {α : Type} (row : α → ℕ) (w : ℕ) (S : Finset ℕ) :
    constMass row (insert w S) ≤ Free.cost (viewWire row w) + constMass row S := by
  classical
  by_cases hw : w ∈ S
  · rw [Finset.insert_eq_of_mem hw]
    omega
  · simp [constMass, Finset.sum_insert hw]

lemma constMass_insert_absent {α : Type} (row : α → ℕ) {w : ℕ} {S : Finset ℕ} (hw : w ∉ S) :
    constMass row (insert w S) = Free.cost (viewWire row w) + constMass row S := by
  classical
  simp [constMass, Finset.sum_insert hw]

lemma Live.projectBinary {α : Type} {m T k t : ℕ} {S : Finset ℕ}
    (h : Live R m T k t S) (row : α → ℕ) (hm : ∀ r, m.testBit (row r) = true)
    (nonconst : ¬ Free.Constant (viewWire row T)) (roots : List (Free.Wire α)) :
    (∀ n < k, ¬ Sol Z0 m T n (C m S)) → ∀ {p bank}, Free.Reach true roots p bank →
    (∀ w ∈ S, Free.Available true bank (viewWire row w)) →
    ∃ q next, Free.Reach true roots q next ∧ Free.Available true next (viewWire row T) ∧
      q + constMass row S + t ≤ p + k := by
  classical
  induction h with
  | stop =>
    intro _ p bank reach available
    refine ⟨p, bank, reach, available T (by simp), ?_⟩
    simp [constMass, Free.cost, nonconst]
  | @un k t a U hl ih =>
    intro minimal p bank reach available
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have child := hu.min hl minimal
    have fresh : a ^^^ m ∉ U := fun e => hu.fresh hl minimal (sub_C _ _ (by simp [e]))
    have childSupply : ∀ w ∈ insert (a ^^^ m) U, Free.Available true bank (viewWire row w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [view_complement hm]
        exact Free.avail_inv rfl (available a (by simp))
      · exact available w (by simp [hw])
    obtain ⟨q, next, reach', found, budget⟩ := ih child.2 reach childSupply
    have old := constMass_insert_le row a U
    rw [constMass_insert_absent row fresh, view_complement hm, Free.cost_inv] at budget
    exact ⟨q, next, reach', found, by omega⟩
  | @bi k t d a b U hab hal hl ih =>
    intro minimal p bank reach available
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have child := hu.min hl minimal
    have fresh : op d a b ∉ U := fun e => hu.fresh hl minimal (sub_C _ _ (by simp [e]))
    obtain ⟨p', past, reach', out, carried, cost⟩ :=
      Free.extend_two roots d reach (available a (by simp)) (available b (by simp))
    have childSupply : ∀ w ∈ insert (op d a b) U, Free.Available true past (viewWire row w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [view_op]
        exact out
      · exact carried _ (available w (by simp [hw]))
    obtain ⟨q, next, reach'', found, budget⟩ := ih child.2 reach' childSupply
    have hpa := constMass_insert_le row a (insert b U)
    have hpb := constMass_insert_le row b U
    rw [constMass_insert_absent row fresh, view_op] at budget
    exact ⟨q, next, reach'', found, by omega⟩


def NoPaid (m T k t : ℕ) (S : Finset ℕ) : Prop := ¬ Min Z0 m T k t S

def retain (flag : Bool) (x : ℕ) (S : Finset ℕ) : Finset ℕ := if flag then insert x S else S

def afterUnary (m a : ℕ) (S : Finset ℕ) (keep : Bool) : Finset ℕ :=
  insert (a ^^^ m) (retain keep a (S.erase a))

def afterBinary (a b : ℕ) (d : Bool) (S : Finset ℕ) (ka kb : Bool) : Finset ℕ :=
  insert (op d a b) (retain ka a (retain kb b ((S.erase a).erase b)))

lemma retain_single {a : ℕ} {U : Finset ℕ} :
    retain (decide (a ∈ U)) a ((insert a U).erase a) = U := by
  ext x
  by_cases ha : a ∈ U <;> by_cases he : x = a <;> simp_all [retain]

lemma retain_pair {a b : ℕ} {U : Finset ℕ} (h : a ≠ b) :
    retain (decide (a ∈ U)) a
      (retain (decide (b ∈ U)) b ((((insert a (insert b U)).erase a).erase b))) = U := by
  ext x
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases ea : x = a <;>
    by_cases eb : x = b <;> simp_all [retain, eq_comm]

lemma no_paid_step {m T K t : ℕ} {S : Finset ℕ} (hgoal : T ∉ S)
    (hUn : ∀ k u, K = k + 1 → t = u + 1 → ∀ a ∈ S, ∀ keep : Bool,
      a ^^^ m ∉ C m S → NoPaid m T k u (afterUnary m a S keep))
    (hBi : ∀ k, K = k + 1 → ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ d ka kb : Bool,
      op d a b ∉ C m S → NoPaid m T k t (afterBinary a b d S ka kb)) : NoPaid m T K t S := by
  rintro ⟨hl,hmin⟩
  cases hl with
  | stop => exact hgoal (by simp)
  | @un k u a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have child := hu.min hl hmin
    have rejected := hUn k u rfl rfl a (by simp) (decide (a ∈ U)) (hu.fresh hl hmin)
    apply rejected
    simpa only [afterUnary, retain_single] using child
  | @bi k u d a b U hab hal hl =>
    have hu : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have child := hu.min hl hmin
    have rejected := hBi k rfl a (by simp) b (by simp) hab d (decide (a ∈ U)) (decide (b ∈ U))
      (hu.fresh hl hmin)
    apply rejected
    simpa only [afterBinary, retain_pair hab] using child


def allEq (s : List ℕ) (i j : ℕ) : Bool := s.all fun a => a.testBit i == a.testBit j

def allUp (s : List ℕ) (i j : ℕ) : Bool := s.all fun a => !a.testBit i || a.testBit j

def onlyUp (s : List ℕ) (w i j : ℕ) : Bool :=
  !w.testBit i && w.testBit j && s.all (fun a => Nat.beq a w || (a.testBit i == a.testBit j))

lemma allEq_ok {s : List ℕ} {i j : ℕ} (h : allEq s i j = true) : RowsEq s.toFinset i j := by
  intro a ha
  exact beq_iff_eq.mp (List.all_eq_true.mp h a (List.mem_toFinset.mp ha))

lemma allUp_ok {s : List ℕ} {i j : ℕ} (h : allUp s i j = true) : RowsUp s.toFinset i j := by
  intro a ha hi
  have pair := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
  simpa only [hi, Bool.not_true, Bool.false_or] using pair

lemma onlyUp_ok {s : List ℕ} {w i j : ℕ} (h : onlyUp s w i j = true) : RisesOnly s.toFinset w i j := by
  simp only [onlyUp, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨?_, h.1.1, h.1.2⟩
  intro a ha hn
  have pair := h.2 a (List.mem_toFinset.mp ha)
  rcases pair with same | equal
  · exact False.elim (hn (Nat.eq_of_beq_eq_true same))
  · exact beq_iff_eq.mp equal

def opposing (m T i j : ℕ) : Bool := m.testBit i && m.testBit j && T.testBit i && !T.testBit j

lemma opposing_ok {m T i j : ℕ} (h : opposing m T i j = true) :
    (m.testBit i = true ∧ m.testBit j = true) ∧ (T.testBit i = true ∧ T.testBit j = false) := by
  simp only [opposing, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, ⟨h.1.2,h.2⟩⟩

def rejectsEqual (m T : ℕ) (s : List ℕ) (i j : ℕ) : Bool := opposing m T i j && allEq s i j

lemma rejectsEqual_ok {m T k t : ℕ} {s : List ℕ} {i j : ℕ} (h : rejectsEqual m T s i j = true) :
    NoPaid m T k t s.toFinset := by
  rintro ⟨hl, _⟩
  simp only [rejectsEqual, Bool.and_eq_true] at h
  obtain ⟨hfo, he⟩ := h
  obtain ⟨hmask, hd⟩ := opposing_ok hfo
  have same := hl.rowsEq (hmask.1.trans hmask.2.symm) (allEq_ok he)
  exact Bool.noConfusion (hd.1.symm.trans (same.trans hd.2))

def rejectsUp (m T t : ℕ) (s : List ℕ) (i j : ℕ) : Bool := Nat.beq t 0 && opposing m T i j && allUp s i j

lemma rejectsUp_ok {m T k t : ℕ} {s : List ℕ} {i j : ℕ} (h : rejectsUp m T t s i j = true) :
    NoPaid m T k t s.toFinset := by
  rintro ⟨hl, _⟩
  simp only [rejectsUp, Bool.and_eq_true] at h
  obtain ⟨⟨ht,hd⟩, hUp⟩ := h
  obtain hm := (opposing_ok hd).2
  have rise := hl.rowsUp_zero (Nat.eq_of_beq_eq_true ht) (allUp_ok hUp) hm.1
  exact Bool.false_ne_true (hm.2.symm.trans rise)

def rejectsChain (m T t : ℕ) (s : List ℕ) (i j p q : ℕ) : Bool :=
  Nat.ble t 1 && opposing m T i j && opposing m T p q && allUp s i j && allUp s j p && allUp s p q

lemma rejectsChain_ok {m T k t : ℕ} {s : List ℕ} {i j p q : ℕ}
    (h : rejectsChain m T t s i j p q = true) : NoPaid m T k t s.toFinset := by
  rintro ⟨hl, _⟩
  simp only [rejectsChain, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ht,h1⟩,h2⟩,a⟩,b⟩,c⟩ := h
  obtain ⟨e1,d1⟩ := opposing_ok h1
  obtain ⟨e2,d2⟩ := opposing_ok h2
  exact hl.oneNot_chain (e1.1.trans e1.2.symm) (e2.1.trans e2.2.symm) d1.1 d1.2 d2.1 d2.2
    (Nat.le_of_ble_eq_true ht) (allUp_ok a) (allUp_ok b) (allUp_ok c)

def rejectsConflict (m T k t : ℕ) (s : List ℕ) (w i j p q : ℕ) : Bool :=
  Nat.beq (s.length + t) (k + 1) && s.contains w && opposing m T i j && opposing m T q p &&
    onlyUp s w i j && onlyUp s w p q

lemma rejectsConflict_ok {m T k t : ℕ} {s : List ℕ} {w i j p q : ℕ} (nd : s.Nodup)
    (h : rejectsConflict m T k t s w i j p q = true) : NoPaid m T k t s.toFinset := by
  rintro ⟨hl,hm⟩
  simp only [rejectsConflict, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨eq,hw⟩,h1⟩,h2⟩,a⟩,b⟩ := h
  obtain ⟨e1,d1⟩ := opposing_ok h1
  obtain ⟨e2,d2⟩ := opposing_ok h2
  have eq' : s.toFinset.card + t = k + 1 := by
    rw [List.toFinset_card_of_nodup nd]
    exact Nat.eq_of_beq_eq_true eq
  apply hl.no_conflict_tight hm eq' w (List.mem_toFinset.mpr (List.contains_iff_mem.mp hw))
  exact ⟨i,j,p,q,onlyUp_ok a,onlyUp_ok b,e1,⟨e2.2,e2.1⟩,d1,⟨d2.2,d2.1⟩⟩


def pairInfo (mode : Bool) (P Q : List ℕ) (w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  Free.mkWI mode (2 ^ Q.length - 1) (2 ^ Q.length) (Free.mkRep Q.length P.length)
    (2 ^ (P.length * Q.length) - 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w

def pairCoverage (mode : Bool) (P Q : List ℕ) (s : List ℕ) : ℕ :=
  (Free.suffOr (s.map (pairInfo mode P Q))).headD 0

lemma pairCoverage_ok (mode : Bool) (P Q : List ℕ) {s : List ℕ}
    (words : ∀ w ∈ s, w < 2 ^ 64) : Free.KMaskCov mode P Q (pairCoverage mode P Q s) s := by
  have inv : ∀ info ∈ s.map (pairInfo mode P Q), Free.WInv mode P Q info := by
    intro info hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
    exact Free.wInv_mk mode P Q (words w hw)
  have raw : ((s.map (pairInfo mode P Q)).map Prod.fst) = s := by
    rw [List.map_map]
    exact List.map_id s
  have covered := Free.suffOr_ok mode P Q _ inv
  rw [raw] at covered
  exact covered

lemma paid_rejects_missing {m T k t : ℕ} {P Q s : List ℕ} {mask : ℕ}
    (positives : P.all (fun r => m.testBit r && T.testBit r) = true)
    (negatives : Q.all (fun r => m.testBit r && !T.testBit r) = true)
    (cov : Free.KMaskCov (decide (t > 0)) P Q mask s)
    (missing : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false) : NoPaid m T k t s.toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Free.exists_false_tb_of_lt_ne_all cov.1 missing
  have qpos : 0 < Q.length := by
    by_contra hn
    have he : Q.length = 0 := by omega
    rw [he, Nat.mul_zero] at hidx
    omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx qpos
  have hidx' : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp positives P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp negatives Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpi hqj
  have fact := fun w hw => cov.2 i j hi hj w hw (hidx'.symm ▸ htb)
  rintro ⟨hl, _⟩
  by_cases ht : 0 < t
  · have eq : RowsEq s.toFinset P[i] Q[j] := by
      intro w hw
      simpa only [ht, decide_true, ite_true] using
        (fact w (List.mem_toFinset.mp hw))
    have same := hl.rowsEq (hpi.1.trans hqj.1.symm) eq
    exact Bool.noConfusion (hpi.2.symm.trans (same.trans hqj.2))
  · have up : RowsUp s.toFinset P[i] Q[j] := by
      intro w hw he
      simpa only [ht, decide_false, Bool.false_eq_true, ite_false, he, Bool.not_true, Bool.false_or] using
        (fact w (List.mem_toFinset.mp hw))
    have rise := hl.rowsUp_zero (by omega) up hpi.2
    exact Bool.false_ne_true (hqj.2.symm.trans rise)

lemma paid_rejects_size {m T k t : ℕ} {s : List ℕ} (nd : s.Nodup)
    (h : Nat.blt (k+1) (s.length+t) = true) : NoPaid m T k t s.toFinset := by
  intro minimal
  have hbound := minimal.size.1
  rw [List.toFinset_card_of_nodup nd] at hbound
  have hl : k+1 < s.length+t := by simpa only [Nat.blt_eq] using h
  exact (Nat.not_lt_of_ge hbound) hl


lemma view_RF (f : Free.Row → Free.Row) (w : ℕ) :
    viewWire (fun r => (f r).val) w = Free.RF f w := by
  funext r
  exact (Free.rf_apply f w r).symm

lemma constMass_list {α : Type} (row : α → ℕ) {s : List ℕ} (nd : s.Nodup) :
    constMass row s.toFinset = Free.mass (s.map (viewWire row)) := by
  classical
  induction s with
  | nil => simp [constMass, Free.mass]
  | cons a s ih =>
    obtain ⟨outside, inside⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons, constMass_insert_absent row (fun hx => outside (List.mem_toFinset.mp hx)),
      List.map_cons, Free.mass_cons, ih inside]

def rejectsCut (k t : ℕ) (s : List ℕ) (c : Free.CutV) : Bool :=
  match Free.cutRest true c.1 c.2.2.2 s 0 with
  | none => false
  | some lost => Nat.blt (k + c.2.2.1) (c.2.1 + lost + t)

lemma rejectsCut_ok {T k t : ℕ} {R s : List ℕ} {c : Free.CutV} (nd : s.Nodup)
    (hc : Free.CutP true R (T ^^^ Free.full) c) (h : rejectsCut k t s c = true) :
    NoPaid Free.full T k t s.toFinset := by
  rintro ⟨hl, hm⟩
  obtain ⟨f, roots, bank, dom, finite, reachable, pool, floor⟩ := hc
  unfold rejectsCut at h
  cases eval : Free.cutRest true c.1 c.2.2.2 s 0 with
  | none => rw [eval] at h; cases h
  | some lost =>
    rw [eval] at h
    have shortage : k + c.2.2.1 < c.2.1 + lost + t := by simpa only [Nat.blt_eq] using h
    obtain ⟨available, rel⟩ := Free.cutRest_ok dom pool s 0 lost eval
    have hmask : ∀ r : Free.Row, Free.full.testBit (f r).val = true := by
      intro r
      change (2^64-1 : ℕ).testBit (f r).val = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (f r).isLt
    set row := fun r : Free.Row => (f r).val
    have showCompl : Free.RF f (T ^^^ Free.full) = Free.inv (viewWire row T) := by
      rw [← view_RF]
      exact view_complement hmask T
    have nc : ¬ Free.Constant (viewWire row T) := by
      intro hconstant
      apply finite
      change Free.Constant (Free.RF f (T ^^^ Free.full))
      rw [showCompl]
      exact Free.inv_constant hconstant
    have supp : ∀ w ∈ s.toFinset, Free.Available true bank (viewWire row w) := by
      intro w hw
      rw [view_RF]
      exact available w (List.mem_toFinset.mp hw)
    obtain ⟨q, next, reach, value, budget⟩ := hl.projectBinary row hmask nc (roots.map Free.observe) hm reachable supp
    have lower : c.2.1 ≤ q := by
      apply floor q next reach
      change Free.Available true next (Free.RF f (T ^^^ Free.full))
      rw [showCompl]
      exact Free.avail_inv rfl value
    have lostCount : lost ≤ constMass row s.toFinset := by
      rw [← rel, Nat.zero_add, constMass_list row nd]
      have er : s.map (viewWire row) = s.map (Free.RF f) := List.map_congr_left fun w _ => view_RF f w
      rw [er]
      exact Free.sumc_ok dom s
    omega


abbrev Move := Bool × List ℕ

def unaryWords (m a : ℕ) (s : List ℕ) (keep : Bool) : List ℕ :=
  (a ^^^ m) :: s.filter (fun x => keep || decide (x ≠ a))

def binaryWords (d : Bool) (a b : ℕ) (s : List ℕ) (ka kb : Bool) : List ℕ :=
  op d a b :: s.filter (fun x => (ka || decide (x ≠ a)) && (kb || decide (x ≠ b)))

lemma unaryWords_set (m a : ℕ) (s : List ℕ) (keep : Bool) (ha : a ∈ s) :
    (unaryWords m a s keep).toFinset = afterUnary m a s.toFinset keep := by
  ext x
  cases keep
  · simp [unaryWords, afterUnary, retain, and_comm]
  · have impl : x = a → x ∈ s := fun e => e.symm ▸ ha
    simp [unaryWords, afterUnary, retain, or_iff_right_of_imp impl]

lemma binaryWords_set (d : Bool) (a b : ℕ) (s : List ℕ) (ka kb : Bool) (ha : a ∈ s) (hb : b ∈ s) :
    (binaryWords d a b s ka kb).toFinset = afterBinary a b d s.toFinset ka kb := by
  ext x
  cases ka <;> cases kb <;> by_cases ea : x = a <;> by_cases eb : x = b <;>
    simp_all [binaryWords, afterBinary, retain, op_self]

lemma binaryWords_flip (d : Bool) (a b : ℕ) (s : List ℕ) (ka kb : Bool) :
    binaryWords d a b s ka kb = binaryWords d b a s kb ka := by
  simp [binaryWords, op_comm, Bool.and_comm]

def freshWord (m v : ℕ) (s : List ℕ) : Bool := !(Nat.beq v 0 || Nat.beq v m || s.contains v)

lemma freshWord_sound {m v : ℕ} {s : List ℕ} (h : v ∉ C m (↑s.toFinset : Set ℕ)) :
    freshWord m v s = true := by
  have h0 : v ≠ 0 := fun e => h (Or.inr (by simp [e]))
  have hm : v ≠ m := fun e => h (Or.inr (by simp [e]))
  have hn : v ∉ s := fun e => h (Or.inl (List.mem_toFinset.mpr e))
  have hz : Nat.beq v 0 = false := by
    cases e : Nat.beq v 0
    · rfl
    · exact False.elim (h0 (Nat.eq_of_beq_eq_true e))
  have hf : Nat.beq v m = false := by
    cases e : Nat.beq v m
    · rfl
    · exact False.elim (hm (Nat.eq_of_beq_eq_true e))
  simp [freshWord, hz, hf, hn, List.contains_eq_mem]

lemma freshWord_not_mem {m v : ℕ} {s : List ℕ} (h : freshWord m v s = true) : v ∉ s := by
  intro hm
  simp [freshWord, hm, List.contains_eq_mem] at h

def keepPairs : List (Bool × Bool) := [(false,false),(true,false),(false,true),(true,true)]

def enumUnary (m t : ℕ) (s : List ℕ) : List Move :=
  if Nat.blt 0 t then s.flatMap (fun a =>
    if freshWord m (a ^^^ m) s then [(true,unaryWords m a s false), (true,unaryWords m a s true)] else []) else []

def enumBinary (m : ℕ) (s : List ℕ) : List Move :=
  s.flatMap (fun a => s.flatMap (fun b => if Nat.blt a b then
    [false,true].flatMap (fun d =>
      if freshWord m (op d a b) s then
        keepPairs.map (fun q => (false,binaryWords d a b s q.1 q.2)) else []) else []))

def enumMoves (m t : ℕ) (s : List ℕ) : List Move := enumUnary m t s ++ enumBinary m s

lemma enumUnary_in {m t : ℕ} {s : List ℕ} {a : ℕ} (ht : 0 < t) (ha : a ∈ s)
    (hf : freshWord m (a ^^^ m) s = true) (c : Bool) :
    (true,unaryWords m a s c) ∈ enumMoves m t s := by
  apply List.mem_append_left
  unfold enumUnary
  rw [if_pos (by simpa only [Nat.blt_eq] using ht)]
  exact List.mem_flatMap.mpr ⟨a,ha,by cases c <;> simp [hf]⟩

lemma enumBinary_in {m : ℕ} {s : List ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (d ka kb : Bool) (hf : freshWord m (op d a b) s = true) (t : ℕ) :
    (false,binaryWords d a b s ka kb) ∈ enumMoves m t s := by
  apply List.mem_append_right
  unfold enumBinary
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, ?_⟩⟩
  rw [if_pos (by simpa only [Nat.blt_eq] using hab)]
  apply List.mem_flatMap.mpr
  refine ⟨d, by cases d <;> simp, ?_⟩
  simp only [hf, if_pos rfl]
  exact List.mem_map.mpr ⟨(ka,kb),by cases ka <;> cases kb <;> simp [keepPairs],rfl⟩

def WellFormedWords (s : List ℕ) : Prop := s.Nodup ∧ ∀ w ∈ s, w < 2 ^ 64

lemma fresh_cons_wf {s : List ℕ} {v m : ℕ} {p : ℕ → Bool} (hs : WellFormedWords s)
    (hf : freshWord m v s = true) (hr : v < 2 ^ 64) : WellFormedWords (v :: s.filter p) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => freshWord_not_mem hf (List.mem_of_mem_filter h),hs.1.filter _⟩, ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hr
  · exact hs.2 _ (List.mem_of_mem_filter hw)

lemma enumMoves_wf {t : ℕ} {s : List ℕ} (hs : WellFormedWords s) :
    ∀ q ∈ enumMoves Free.full t s, WellFormedWords q.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hu | hbin
  · unfold enumUnary at hu
    split at hu
    next =>
      obtain ⟨a,ha,moves⟩ := List.mem_flatMap.mp hu
      split at moves
      next hf =>
        have hR : a ^^^ Free.full < 2 ^ 64 := Nat.xor_lt_two_pow (hs.2 a ha) (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at moves
        rcases moves with rfl | rfl <;> exact fresh_cons_wf hs hf hR
      next => simp at moves
    next => simp at hu
  · obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp hbin
    obtain ⟨b,hb,rest⟩ := List.mem_flatMap.mp rest
    split at rest
    next =>
      obtain ⟨d,_,rest⟩ := List.mem_flatMap.mp rest
      split at rest
      next hf =>
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp rest
        have hR : op d a b < 2 ^ 64 := by
          cases d
          · exact Nat.and_lt_two_pow _ (hs.2 b hb)
          · exact Nat.or_lt_two_pow (hs.2 a ha) (hs.2 b hb)
        exact fresh_cons_wf hs hf hR
      next => simp at rest
    next => simp at rest

def moveNot (t : ℕ) (q : Move) : ℕ := if q.1 then t - 1 else t

lemma close_paid_node {m T K t : ℕ} {s : List ℕ} (hT : T ∉ s)
    (steps : ∀ q ∈ enumMoves m t s, NoPaid m T (K - 1) (moveNot t q) q.2.toFinset) :
    NoPaid m T K t s.toFinset := by
  apply no_paid_step (fun hs => hT (List.mem_toFinset.mp hs))
  · intro k u hk ht a ha keep fresh
    have good := enumUnary_in (by omega : 0 < t) (List.mem_toFinset.mp ha) (freshWord_sound fresh) keep
    have lower := steps _ good
    simpa [moveNot, unaryWords_set m a s keep (List.mem_toFinset.mp ha), hk, ht] using lower
  · intro k hk a ha b hb distinct d ka kb fresh
    have xs := List.mem_toFinset.mp ha
    have ys := List.mem_toFinset.mp hb
    by_cases hab : a < b
    · have good := enumBinary_in xs ys hab d ka kb (freshWord_sound fresh) t
      have lower := steps _ good
      simpa [moveNot, binaryWords_set d a b s ka kb xs ys, hk] using lower
    · have hba : b < a := by omega
      have hf : freshWord m (op d b a) s = true := by rw [op_comm d b a]; exact freshWord_sound fresh
      have good := enumBinary_in ys xs hba d kb ka hf t
      have lower := steps _ good
      rw [show (false,binaryWords d b a s kb ka).2 = binaryWords d a b s ka kb from (binaryWords_flip d a b s ka kb).symm] at lower
      simpa [moveNot, binaryWords_set d a b s ka kb xs ys, hk] using lower




structure PaidData where
  positives : List ℕ
  negatives : List ℕ
  cuts : List Free.CutV
  words : List ℕ

def PaidData.Valid (T : ℕ) (D : PaidData) : Prop :=
  D.positives.all (fun r => Free.full.testBit r && T.testBit r) = true ∧
  D.negatives.all (fun r => Free.full.testBit r && !T.testBit r) = true ∧
  ∀ c ∈ D.cuts, Free.CutP true [] (T ^^^ Free.full) c

def quickPaid (D : PaidData) (k t : ℕ) (s : List ℕ) : Bool :=
  Nat.blt (k+1) (s.length+t) || !(Nat.beq (pairCoverage (decide (t>0)) D.positives D.negatives s)
    (2^(D.positives.length * D.negatives.length)-1))

lemma quickPaid_ok {D : PaidData} {T k t : ℕ} {s : List ℕ} (dv : D.Valid T) (wf : WellFormedWords s)
    (h : quickPaid D k t s = true) : NoPaid Free.full T k t s.toFinset := by
  simp only [quickPaid, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with tooBig | miss
  · exact paid_rejects_size wf.1 tooBig
  · exact paid_rejects_missing dv.1 dv.2.1 (pairCoverage_ok _ _ _ wf.2) miss

def rowDigit (code slot : ℕ) : ℕ := (code / 32^slot) % 32

abbrev PaidLane (T k t : ℕ) (ss : List (List ℕ)) : Prop :=
  ∀ s ∈ ss, NoPaid Free.full T k t s.toFinset

lemma PaidLane.empty (T k t : ℕ) : PaidLane T k t [] := by simp [PaidLane]

lemma PaidLane.append {T k t : ℕ} {a b : List (List ℕ)} (ha : PaidLane T k t a) (hb : PaidLane T k t b) :
    PaidLane T k t (a ++ b) := fun s h => (List.mem_append.mp h).elim (ha s) (hb s)

def sameWords (a b : List ℕ) : Bool := a.all b.contains && b.all a.contains

lemma sameWords_ok {a b : List ℕ} (h : sameWords a b = true) : a.toFinset = b.toFinset := by
  simp only [sameWords, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext i
  simp only [List.mem_toFinset]
  exact ⟨h.1 i,h.2 i⟩

def validateHint (D : PaidData) (T k t : ℕ) (s : List ℕ) (refs : List (List ℕ)) (code : ℕ) : Bool :=
  let payload := code / 4
  match code % 4 with
  | 0 => (D.cuts[payload]?).any (rejectsCut k t s)
  | 1 => rejectsChain Free.full T t s (rowDigit payload 0) (rowDigit payload 1) (rowDigit payload 2) (rowDigit payload 3)
  | 2 => rejectsConflict Free.full T k t s (D.words.getD (payload / 1048576) 0)
      (rowDigit payload 0) (rowDigit payload 1) (rowDigit payload 2) (rowDigit payload 3)
  | _ => (refs[payload]?).any (sameWords s)

lemma validateHint_ok {D : PaidData} {T k t code : ℕ} {s : List ℕ} {refs : List (List ℕ)}
    (dv : D.Valid T) (wf : WellFormedWords s) (prior : PaidLane T k t refs)
    (h : validateHint D T k t s refs code = true) : NoPaid Free.full T k t s.toFinset := by
  unfold validateHint at h
  dsimp only at h
  split at h
  next =>
    cases look : D.cuts[code / 4]? with
    | none => rw [look] at h; cases h
    | some c =>
      rw [look] at h
      exact rejectsCut_ok wf.1 (dv.2.2 c (List.mem_of_getElem? look)) h
  next => exact rejectsChain_ok h
  next => exact rejectsConflict_ok wf.1 h
  next =>
    cases look : refs[code / 4]? with
    | none => rw [look] at h; cases h
    | some r =>
      rw [look] at h
      rw [sameWords_ok h]
      exact prior r (List.mem_of_getElem? look)

def chooseLane (q : Move) (unary binary : List (List ℕ)) : List (List ℕ) := if q.1 then unary else binary

def replayPaid (D : PaidData) (T k t : ℕ) (unary binary : List (List ℕ)) : List Move → List ℕ → Bool
  | [], hs => hs.isEmpty
  | q :: more, hs =>
    if quickPaid D k (moveNot t q) q.2 then replayPaid D T k t unary binary more hs
    else match hs with
      | [] => false
      | hint :: rest => validateHint D T k (moveNot t q) q.2 (chooseLane q unary binary) hint &&
          replayPaid D T k t unary binary more rest

lemma replayPaid_ok {D : PaidData} {T k t : ℕ} {unary binary : List (List ℕ)}
    (dv : D.Valid T) (un : PaidLane T k (t-1) unary) (bi : PaidLane T k t binary) :
    ∀ (qs : List Move) (hs : List ℕ), (∀ q ∈ qs, WellFormedWords q.2) →
    replayPaid D T k t unary binary qs hs = true →
    ∀ q ∈ qs, NoPaid Free.full T k (moveNot t q) q.2.toFinset
  | [], _, _, _, q, hq => by simp at hq
  | a :: as, hs, wf, good, q, hq => by
    have ha := wf a (by simp)
    have rest : ∀ x ∈ as, WellFormedWords x.2 := fun x hx => wf x (by simp [hx])
    unfold replayPaid at good
    cases first : quickPaid D k (moveNot t a) a.2
    · rw [first] at good
      cases hs with
      | nil => cases good
      | cons hd tl =>
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true] at good
        rcases List.mem_cons.mp hq with rfl | inRest
        · have ref : PaidLane T k (moveNot t q) (chooseLane q unary binary) := by
            rcases q with ⟨flag, data⟩
            cases flag
            · simpa [chooseLane, moveNot] using bi
            · simpa [chooseLane, moveNot] using un
          exact validateHint_ok dv ha ref good.1
        · exact replayPaid_ok dv un bi as tl rest good.2 q inRest
    · rw [first] at good
      simp only [ite_true] at good
      rcases List.mem_cons.mp hq with rfl | inRest
      · exact quickPaid_ok dv ha first
      · exact replayPaid_ok dv un bi as hs rest good q inRest

def paidStateCheck (D : PaidData) (T k t : ℕ) (s : List ℕ) (unary binary : List (List ℕ)) (hs : List ℕ) : Bool :=
  !(s.contains T) && Free.nodupB s && s.all (fun w => Nat.blt w (2^64)) &&
    replayPaid D T (k-1) t unary binary (enumMoves Free.full t s) hs

lemma paidStateCheck_ok {D : PaidData} {T k t : ℕ} {s hs : List ℕ} {unary binary : List (List ℕ)}
    (dv : D.Valid T) (un : PaidLane T (k-1) (t-1) unary) (bi : PaidLane T (k-1) t binary)
    (ok : paidStateCheck D T k t s unary binary hs = true) : NoPaid Free.full T k t s.toFinset := by
  simp only [paidStateCheck, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  obtain ⟨⟨⟨noGoal, nodup⟩, bounded⟩, checked⟩ := ok
  have wf : WellFormedWords s := ⟨Free.nodupB_ok nodup, fun w hw => by simpa only [Nat.blt_eq] using bounded w hw⟩
  have hn : T ∉ s := by intro hm; rw [List.contains_iff_mem.mpr hm] at noGoal; cases noGoal
  exact close_paid_node hn (replayPaid_ok dv un bi _ _ (enumMoves_wf wf) checked)

def runPaidChunk (D : PaidData) (T K t : ℕ) (unary binary : List (List ℕ)) :
    List (List ℕ × ℕ) → List ℕ → Bool
  | [], hs => hs.isEmpty
  | (s,n)::es, hs =>
    paidStateCheck D T K t s unary binary (hs.take n) &&
      runPaidChunk D T K t unary binary es (hs.drop n)

lemma runPaidChunk_ok {D : PaidData} {T K t : ℕ} {unary binary : List (List ℕ)}
    (dv : D.Valid T) (un : PaidLane T (K-1) (t-1) unary) (bi : PaidLane T (K-1) t binary) :
    ∀ (entries : List (List ℕ × ℕ)) (hs : List ℕ),
      runPaidChunk D T K t unary binary entries hs = true → PaidLane T K t (entries.map Prod.fst)
  | [], _ , _ => PaidLane.empty _ _ _
  | (s,n)::es, hs, h => by
    simp only [runPaidChunk, Bool.and_eq_true] at h
    intro w hw
    simp only [List.map_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact paidStateCheck_ok dv un bi h.1
    · exact runPaidChunk_ok dv un bi es (hs.drop n) h.2 w hw



lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩

def paidInputs : List ℕ := (List.range 5).map Free.xN
def paidTarget : ℕ := 0x80d5ffd980d5ffd9
def pdWords : List (List Nat) := [[0x33,0x3f,0x55,0x5f,0x77,0xaa,0xcc,0xee,0xf0,0xff,0x555,0xc0c,0xfff,0x1155,0x1515,0x3333],[0x333f,0x3377,0x33ff,0x3737,0x3f3f,0x4444,0x5050,0x5500,0x5555,0x555f,0x55ff,0x5f5f,0x7777,0x8888,0xaaaa,0xc0c0],[0xc8c8,0xcc00,0xcc88,0xccc0,0xcccc,0xeaea,0xeeaa,0xeeee,0xf0f0,0xf8f8,0xfaaa,0xfaf0,0xfafa,0xfcf0,0xff00,0xff88],[0xffa0,0xffaa,0xffbb,0xffc0,0xffcc,0xffee,0xfff0,0xfffa,0xffff,0x50055,0x500ff,0x55555,0x110011,0x110033,0x110055,0x150015],[0x330033,0x33003f,0x330077,0x3300ff,0x370037,0x440044,0x44004c,0x4400cc,0x500050,0x5000f0,0x550000,0x550011,0x550055,0x55005f,0x55007f,0x5500cc],[0x5500ff,0x550f5f,0x555555,0x55ff11,0x55ffff,0x770077,0x7700ff,0x777777,0x77ffff,0x11111111,0x11111155,0x11111515,0x11113333,0x11115555,0x11151115,0x113355ff],[0x11551155,0x115533ff,0x80808080,0x80808888,0x8080aaaa,0x8080c0c0,0x8080cccc,0x8080f0f0,0x8080ffcc,0x8080ffff,0x80d080d0,0x80d580d5,0x8800cc00,0x8800cccc,0x88880000,0x88888888],[0x888888cc,0x8888c8c8,0x8888cc88,0x8888cccc,0x8888f8f8,0x8888ff88,0x8888ffcc,0x8888ffff,0x88cc00cc,0x88cc8888,0x88cc88cc,0x88dd8888,0x88dd88dd,0xa0a0a0a0,0xa0a0a0f0,0xa0a0aaa0],[0xa0a0aaaa,0xa0a0e0e0,0xa0a0ecec,0xa0a0f0a0,0xa0a0f0f0,0xa0a0fafa,0xa0a0ffa0,0xa0a0fff0,0xa0a0ffff,0xa0f000f0,0xa0f0a0f0,0xa0f5a0f5,0xaa00aa00,0xaa00aa88,0xaa00aaaa,0xaa00ee00],[0xaa00eecc,0xaa00faf0,0xaa00ff00,0xaa00ffff,0xaa80aa80,0xaa88ffcc,0xaaa0aaa0,0xaaa0fff0,0xaaaa0000,0xaaaa0055,0xaaaa5555,0xaaaa8080,0xaaaaa0a0,0xaaaaaa00,0xaaaaaaaa,0xaaaaaaee],[0xaaaaaaff,0xaaaabfbf,0xaaaaeaea,0xaaaaeeaa,0xaaaaeeea,0xaaaaeeee,0xaaaaf0f0,0xaaaafafa,0xaaaaff00,0xaaaaffaa,0xaaaaffea,0xaaaafffa,0xaaaaffff,0xaabb0033,0xaaeeaaee,0xaafaaafa],[0xaaff0055,0xaaff00ff,0xaaffaaaa,0xaaffaaff,0xc000cc00,0xc000cccc,0xc080c0c0,0xc0c0c0c0,0xc0c0c0cc,0xc0c0c8c8,0xc0c0ccc0,0xc0c0ccc8,0xc0c0cccc,0xc0c0eaea,0xc0c0f0f0,0xc0c0fafa],[0xc0c0ffc0,0xc0c0ffcc,0xc0c0ffea,0xc0c0fff0,0xc0c0ffff,0xc0c4c0cc,0xc0d0c0f0,0xc888c888,0xc8c0c8c0,0xc8c88888,0xc8c8c0c0,0xc8c8c8c8,0xc8c8cccc,0xcc00cc00,0xcc00cc88,0xcc00ccc0],[0xcc00cccc,0xcc00eeaa,0xcc00fcf0,0xcc00ffff,0xcc80cc80,0xcc888888,0xcc88cc00,0xcc88cc88,0xcc88cccc,0xccc0c0c0,0xccc0cc00,0xccc0ccc0,0xccc0cccc,0xccc8ccc8,0xcccc0000,0xcccc00cc],[0xcccc8080,0xcccc8800,0xcccc8888,0xccccc000,0xccccc0c0,0xccccc8c8,0xcccccc00,0xcccccc88,0xccccccc0,0xcccccccc,0xcccceeee,0xccccffcc,0xccccffff,0xccddccdd,0xccddccff,0xe0e0c0c0],[0xe0e0e0e0,0xe0e0eaea,0xe0e0eee0,0xe0e0f0e0,0xeac0eac0,0xeaea0000,0xeaeac0c0,0xeaeaeaea,0xeaeaeeee,0xeaeaffff,0xeca0eca0,0xececa0a0,0xeeaacc00,0xeeaaeeaa,0xeeaaeeee,0xeeccaa00],[0xeeeaeeea,0xeeeeaaaa,0xeeeecccc,0xeeeeeaea,0xeeeeeeaa,0xeeeeeeee,0xeeeeffee,0xf000f000,0xf000f0f0,0xf000fa00,0xf000faaa,0xf000fccc,0xf000ff00,0xf000ffff,0xf080f080,0xf080f0c0],[0xf080f0f0,0xf0a0f000,0xf0a0f0a0,0xf0a0f0f0,0xf0a0ffaa,0xf0c0f0c0,0xf0c0fac8,0xf0e0f0c0,0xf0f00000,0xf0f00050,0xf0f000f0,0xf0f05050,0xf0f0a0a0,0xf0f0aaaa,0xf0f0c0c0,0xf0f0c8c8],[0xf0f0ccc0,0xf0f0f000,0xf0f0f0f0,0xf0f0f0fa,0xf0f0f0ff,0xf0f0f5f0,0xf0f0f5f5,0xf0f0f8f8,0xf0f0fafa,0xf0f0fcf0,0xf0f0fcfc,0xf0f0ff00,0xf0f0fff0,0xf0f0fff8,0xf0f0fffa,0xf0f0ffff],[0xf0f5f0f0,0xf0f5f0f5,0xf0f5f0ff,0xf888f888,0xf8f88888,0xf8f8f8f8,0xf8f8fcfc,0xfa00fa00,0xfa00fafa,0xfaaaf000,0xfaaafaaa,0xfaf0aa00,0xfaf0faf0,0xfafa0000,0xfafaaaaa,0xfafaf0f0],[0xfafafa00,0xfafafafa,0xfafafffa,0xfafaffff,0xfcccf000,0xfcf0cc00,0xfcf0fcf0,0xfcfcf0f0,0xfcfcfcfc,0xff000000,0xff0000ff,0xff00aa00,0xff00aaaa,0xff00f000,0xff00f0f0,0xff00ff00],[0xff00ff50,0xff00ff55,0xff00ff88,0xff00ffaa,0xff00ffc0,0xff00ffc8,0xff00ffcc,0xff00fff0,0xff00fffa,0xff00ffff,0xff11ff11,0xff44ff44,0xff50ff50,0xff55ff00,0xff55ff55,0xff80ff88],[0xff80ffc0,0xff880000,0xff888888,0xff88ff00,0xff88ff88,0xff88ffc8,0xff88ffcc,0xff88ffff,0xffa0a0a0,0xffa0ffa0,0xffa0ffaa,0xffaa0000,0xffaaaaaa,0xffaaf0a0,0xffaaff00,0xffaaff80],[0xffaaffa0,0xffaaffaa,0xffaaffee,0xffaafffa,0xffaaffff,0xffc00000,0xffc0c0c0,0xffc0ffc0,0xffc0ffcc,0xffc0ffff,0xffc8ffc8,0xffccff00,0xffccff88,0xffccffc0,0xffccffcc,0xffeaffea],[0xffeeffaa,0xffeeffcc,0xffeeffee,0xfff00000,0xfff0aaa0,0xfff0f0f0,0xfff0ff00,0xfff0fff0,0xfff0ffff,0xfff8fff8,0xfffaaaaa,0xfffaff00,0xfffaffaa,0xfffafff0,0xfffafffa,0xffff0000],[0xffff0011,0xffff0033,0xffff0044,0xffff0050,0xffff0055,0xffff00aa,0xffff00cc,0xffff00f0,0xffff00ff,0xffff1111,0xffff4444,0xffff5050,0xffff5500,0xffff5555,0xffff8888,0xffffa0a0],[0xffffaa00,0xffffaaa0,0xffffaaaa,0xffffc0c0,0xffffc8c8,0xffffcc00,0xffffcc88,0xffffccc0,0xffffcccc,0xffffeaea,0xffffeeaa,0xfffff000,0xfffff0f0,0xfffffaaa,0xfffffafa,0xffffff00],[0xffffff11,0xffffff88,0xffffffa0,0xffffffaa,0xffffffc0,0xffffffcc,0xfffffff0]]
def paidWord (i : ℕ) : ℕ := Free.get16D pdWords i * 4294967297
def paidRows : ℕ → List ℕ → List ℕ → List (List ℕ × ℕ)
  | 0, _, _ => []
  | n+1, previous, count :: keep :: tail =>
    let next := Free.readStateTail pdWords 4294967297 tail
    let words := previous.take keep ++ next.1
    (words,count) :: paidRows n words next.2
  | _+1, _, _ => []

def paidRecipes : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(0,[(2,0,1)]),(0,[(2,0,2)]),(0,[(2,0,3)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(1,[]),(2,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(0,0,3)]),(2,[(0,1,2)]),(2,[(0,1,3)]),(2,[(0,2,3)]),(2,[(1,0,1)]),(2,[(1,0,2)]),(2,[(1,0,3)]),(2,[(1,1,2)]),(2,[(1,1,3)]),(2,[(1,2,3)]),(2,[(2,0,3)]),(2,[(2,1,3)]),(2,[(2,2,3)]),(2,[(3,0,3)]),(2,[(3,1,3)]),(2,[(3,2,3)]),(3,[]),(3,[(0,0,1)]),(3,[(0,0,2)]),(3,[(0,0,3)]),(3,[(0,1,2)]),(3,[(0,1,3)]),(3,[(0,2,3)]),(3,[(1,0,1)]),(3,[(1,0,2)]),(3,[(1,0,3)]),(3,[(1,1,2)]),(3,[(1,1,3)]),(3,[(1,2,3)]),(3,[(2,0,3)]),(3,[(2,1,3)]),(3,[(2,2,3)]),(3,[(3,0,3)]),(3,[(3,2,3)]),(4,[]),(4,[(0,2,3)]),(5,[]),(5,[(0,0,1)]),(5,[(0,0,2)]),(5,[(0,0,3)]),(5,[(0,1,2)]),(5,[(0,1,3)]),(5,[(0,2,3)]),(5,[(1,0,1)]),(5,[(1,0,2)]),(5,[(1,0,3)]),(5,[(1,1,2)]),(5,[(1,1,3)]),(5,[(1,2,3)]),(5,[(2,0,1)]),(5,[(2,0,2)]),(5,[(2,0,3)]),(5,[(2,1,3)]),(5,[(2,2,3)]),(5,[(3,0,3)]),(5,[(3,1,3)]),(5,[(3,2,3)]),(7,[]),(7,[(0,1,2)]),(7,[(1,0,2)]),(7,[(1,0,3)]),(7,[(1,1,3)]),(7,[(1,2,3)]),(7,[(2,1,2)]),(7,[(2,1,3)]),(7,[(2,2,3)]),(7,[(3,0,2)]),(8,[]),(8,[(0,1,2)])]
set_option maxRecDepth 8192 in
def pd : PaidData := ⟨[0,3,4,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,31],[1,2,5,17,19,21,24,25,26,27,28,29,30],paidRecipes.map (Free.mkCut true Free.corec_Z),
  (List.range 439).map paidWord⟩
private theorem pd_ok : pd.Valid paidTarget := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  change ∀ c ∈ _, Free.CutP true Free.corec_R Free.corec_T c
  exact Free.cutsGood Free.corec_Z_ok (by decide +kernel)

def ph_len : List Nat := [0,0,0,4,8,5,12,18,40,37,58,153,380,321,275,230]
set_option maxRecDepth 16384 in
def ph_syms : List (List Nat) := [[0,2502785,3956993,663101570,48,52,128,200,208,292,332,977670402,84,3313793,235352394,236028234],[666888386,4,88,92,96,100,160,184,224,296,3551361,666886274,1406278722,80,112,116],[120,124,152,164,176,220,304,336,2502913,3449089,151392514,482742530,665837698,666886802,1548099714,36],[60,64,76,104,108,132,136,140,144,148,180,188,192,196,212,216],[228,244,256,272,300,312,133313,134209,166977,672001,680193,751809,2265217,2296865,3312705,3635393],[3838081,4028609,318771470,337739942,666886290,666888650,1675897230,12,20,24,44,56,68,72,232,240],[268,276,280,288,298049,667777,671873,674881,2502817,2502849,3178625,3315905,3432705,3443777,3580161,3705921],[3854993,3897537,3968065,4024513,4028813,100667662,218501378,641722562,665837730,666888914,788926722,980373762,3,7,11,15],[19,23,27,35,43,51,55,59,63,67,79,107,111,127,168,172],[308,227521,338113,673985,2502801,2564353,3289217,3420289,3584257,3854977,3992641,4022529,4025409,151466242,151466314,218575178],[235381066,235385162,236028250,236044618,236044634,236298570,236568906,268443790,338010410,428216578,570896714,663103946,663978178,665838226,696246402,709238914],[725608642,980406530,1494359106,1548755074,1602621698,1675897890,31,39,47,71,75,83,87,91,95,99],[103,115,119,123,131,135,139,143,147,151,155,159,163,167,171,175],[179,183,187,191,195,199,203,204,207,211,215,219,223,227,231,235],[243,271,291,295,299,335,347,359,375,379,399,419,423,427,443,447],[455,459,475,479,495,499,503,515,519,531,535,551,555,559,567,571],[575,583,595,599,607,623,631,639,643,647,651,659,663,671,683,691],[711,731,771,787,815,831,835,839,871,907,935,939,1103,1107,2719,691265],[692353,2240641,2261121,2504897,2527361,2566337,2567233,2789505,2837537,3182721,3309697,3574849,3575937,3836993,3854465,3855041],[3944577,3968001,3973377,101810506,126230658,219251018,236159170,298193154,318771490,320962858,321204494,321233194,338281142,402657550,436605186,470159618],[664791234,665837714,665837762,665839810,666888402,978211074,1406279250,1406413890,1406819922,1434849538,1501958402,1502613762,1536302146,1549020490,1603277058,16],[32,239,247,251,255,259,263,264,267,275,279,283,284,287,303,307],[311,315,319,323,327,331,339,343,351,355,363,367,371,383,387,391],[395,403,407,411,415,431,435,439,451,463,467,471,483,487,491,507],[511,523,527,539,543,547,563,579,587,591,603,611,615,619,627,635],[655,667,675,679,687,695,699,703,707,715,719,723,727,735,739,743],[747,751,755,759,763,767,775,779,783,791,795,799,803,807,811,819],[823,827,843,847,851,855,859,863,867,875,879,883,887,891,895,899],[903,911,915,919,923,927,931,943,947,951,979,987,991,995,999,1003],[1007,1011,1015,1019,1023,1027,1035,1039,1043,1051,1055,1063,1067,1071,1075,1079],[1083,1087,1095,1099,1111,1115,1119,1123,1127,1131,1135,1139,1143,1147,1151,1155],[1159,1163,1171,1175,1179,1183,1187,1191,1195,1199,1203,1207,1211,1215,1219,1223],[1227,1231,1235,1239,1243,1247,1251,1255,1259,1263,1267,1271,1275,1279,1283,1287],[1291,1295,1299,1303,1307,1311,1315,1319,1323,1331,1335,1339,1343,1347,1351,1359],[1363,1371,1379,1395,1403,1407,1411,1431,1435,1439,1447,1451,1459,1463,1467,1471],[1475,1483,1487,1491,1495,1559,1579,1587,1603,1607,1615,1643,1647,1651,1655,1659],[1667,1671,1675,1683,1691,1695,1699,1703,1707,1711,1715,1719,1723,1727,1731,1751],[1759,1787,1791,1831,1835,1847,1851,1855,1859,1863,1867,1871,1875,1879,1883,1887],[1899,1903,1907,1911,1915,1919,1923,1927,1931,1935,1939,1943,1947,1951,1955,1959],[1967,1983,1991,1995,2015,2023,2043,2047,2051,2067,2071,2203,2231,2271,2279,2459],[2463,2467,2619,2835,2839,2871,3027,134177,149697,171041,264385,674849,739521,2515201,2519697,2526273],[2806401,2836673,2837569,2849165,3316769,3316801,3571841,3587137,3694849,3833985,3855009,4024717,8392974,25563394,84357450,151408914],[218575106,218603850,219250946,235344194,235352386,236032330,236036426,236130634,236179786,236573002,343937294,440873290,448794894,469756362,485474562,495325442],[625348866,641722826,641723090,663102098,663103682,663103690,664789122,666886338,666888322,679878786,713025730,724558154,981455106,1036394626,1406147650,1406279514],[1406295106,1406295634,1406819394,1435504898,1435635970,1536302410,1548102658,1548102722,1548758346,1778782466,1833308418,40,252,260,955,959],[963,967,971,975,983,1031,1047,1059,1091,1167,1327,1355,1367,1375,1383,1387],[1391,1399,1415,1419,1423,1427,1443,1455,1479,1499,1503,1507,1511,1515,1519,1523],[1527,1531,1535,1539,1543,1547,1551,1555,1567,1571,1575,1583,1591,1595,1599,1611],[1619,1627,1631,1635,1639,1663,1679,1687,1735,1739,1743,1747,1755,1763,1767,1783],[1799,1803,1807,1811,1815,1819,1823,1827,1839,1843,1891,1895,1963,1971,1975,1979],[1999,2003,2007,2019,2027,2031,2035,2039,2055,2059,2063,2075,2079,2083,2087,2091],[2095,2099,2107,2111,2115,2119,2123,2127,2131,2135,2139,2143,2147,2151,2155,2159],[2163,2175,2183,2187,2191,2195,2199,2207,2211,2215,2219,2223,2227,2235,2239,2243],[2247,2251,2255,2259,2263,2267,2275,2283,2287,2291,2295,2299,2303,2307,2315,2319],[2323,2331,2335,2339,2351,2355,2359,2363,2367,2371,2375,2379,2391,2395,2423,2435],[2439,2443,2447,2451,2455,2471,2479,2503,2519,2527,2531,2551,2555,2559,2575,2627],[2631,2635,2659,2663,2679,2699,2703,2707,2711,2715,2723,2791,2799,2803,2807,2811],[2823,2831,2851,2859,2867,2879,2883,2899,2903,2931,2951,2955,3099,3103,3127,3135],[3243,3247,3251,3263,3267,3271,3275,3279,3283,3295,3299,3303,3307,3311,3323,3327],[3339,3363,3367,3419,3423,3495,3575,3615,8334,170177,262337,274561,686477,707649,2502945,2523265],[2535681,2777345,2783629,2802329,2805889,2806417,3158145,3330705,3443713,3451937,3451969,3584129,3586241,3586505,3722273,3856577],[38220106,62922894,205922434,219222274,235372874,235376970,235790682,236028098,236314954,255860878,264245518,268443810,318771498,321233186,337711270,337740074],[337740470,337756342,338002210,338010278,338280614,428290378,436678986,482758930,485380354,485478658,486527234,502260042,604377346,662694082,664519378,666888394],[684073090,696246418,696246930,696248514,713023634,725606730,725608906,725622926,791621890,872812802,906367234,978080002,980308226,986059010,1406152282,1406278658],[1406295122,1494900306,1548757186,1549017218,1549020162,1549020234,1549021018,1675634830,1675898126,1681924238,1681926306,1797532046,156,316,320,324],[1563,1623,1771,1775,1779,1795,1987,2011,2103,2167,2171,2179,2311,2327,2343,2347],[2383,2387,2399,2415,2419,2475,2483,2487,2491,2495,2499,2511,2515,2523,2535,2539],[2543,2547,2563,2567,2579,2591,2595,2603,2611,2615,2623,2639,2647,2651,2655,2667],[2671,2675,2683,2687,2691,2695,2739,2743,2747,2751,2755,2763,2767,2775,2779,2783],[2795,2815,2819,2827,2843,2847,2855,2863,2887,2891,2895,2907,2911,2915,2927,2935],[2939,2943,2963,2967,2987,2991,2995,2999,3003,3007,3011,3019,3023,3031,3035,3039],[3043,3059,3063,3067,3079,3087,3095,3107,3111,3115,3119,3123,3211,3219,3223,3235],[3255,3259,3291,3319,3331,3335,3343,3347,3351,3355,3359,3371,3375,3383,3391,3415],[3427,3431,3439,3443,3447,3451,3455,3459,3463,3491,3507,3511,3515,3519,3523,3527],[3535,3539,3543,3547,3555,3559,3563,3571,3579,3583,3587,3591,3599,3603,3607,3611],[3623,3627,3631,3635,3639,3643,3647,3651,3655,3659,3663,3667,3671,3675,3679,3683],[3687,3691,3695,3755,3759,3767,155905,199713,265249,274593,694465,708737,749697,2281601,2324877,2502977],[2503313,2535553,2821153,3312641,3314321,3373249,3574785,3587237,3705857,3719833,3722305,3854989,3855013,25637122,38219942,38220098],[46534914,58724622,102080842,151392530,151494986,218595658,218607946,219259210,219287882,223445322,236163402,236179802,236290370,236314970,236839242,258048166],[291844366,320934186,320942350,320962830,321249578,337740066,337748266,337756854,338264742,338280630,363176234,385884302,486531330,486531402,503308618,641732878],[650111170,658499778,663740546,666886306,696248450,709241290,709894274,713023618,713024146,724560066,792703234,979730722,1281700110,1346775498,1406148442,1406151754],[1406414154,1418075202,1418079298,1427250242,1435652354,1436176642,1493576770,1494232138,1502747650,1536302082,1548102090,1548758018,1548758874,1549020226,1675635086,8],[28,236,248,328,2403,2407,2411,2427,2431,2507,2571,2583,2587,2599,2607,2643],[2727,2731,2735,2759,2771,2787,2875,2919,2923,2947,2959,2971,2975,2979,2983,3015],[3047,3051,3055,3071,3075,3083,3091,3131,3139,3143,3147,3151,3155,3159,3163,3167],[3171,3175,3179,3183,3187,3191,3195,3199,3203,3207,3215,3227,3231,3239,3287,3315],[3379,3387,3395,3399,3403,3407,3411,3435,3467,3471,3475,3479,3483,3487,3499,3503],[3531,3551,3567,3595,3619,3699,3703,3707,3711,3715,3719,3723,3727,3731,3735,3739],[3743,3747,3751,3763,147713,150593,166081,227457,274625,306209,674817,686273,688257,751745,2268193,2277505],[2505793,2526209,2529473,2531585,2567201,2785409,2788417,2801793,2806425,3309825,3318017,3467661,3500225,3504321,3504525,3563777],[3571969,3586445,3612929,3635597,3702913,3719825,3854593,3960961,3965057,3969153,3984449,3989633,4000801,4665674,38211750,38211906],[38219938,59867466,151408898,155590786,218599754,218603778,218607874,222769482,235774282,235921738,235999562,236028226,236052810,236163266,236163418,236298562],[236552522,236700370,266436906,268443814,273101130,293998850,318787894,319295786,319312170,319676714,320934178,320962850,321224994,321233166,325427498,329351334],[331747586,377491726,381686030,394268942,409313578,457576706,483283202,485474634,500285770,502251850,528476882,545730890,574611786,585445646,626004226,626004298],[644866346,646469826,652208322,654305474,665840338,677374146,696246530,700852682,711975042,713433218,722854218,725608650,725622946,728752290,772149506,792711426],[809898242,923144450,1061560450,1082528002,1317412994,1406409794,1418861634,1435638850,1473387586,1515203586,1536175106,1548102730,1548102986,1548758082,1548758090,1549017234],[1675897998,1681926542,1684283558,1684285838,1692674446]]
def ps_len : List Nat := [0,1,0,3,8,2,3,26,36,29,47,63,98,120]
def ps_syms : List (List Nat) := [[0,291,336,400,1,2,3,4,5,6,159,234,370,432,15,57],[184,7,8,9,10,11,12,13,14,16,17,18,19,21,22,23],[24,25,28,112,322,357,367,383,392,419,429,20,26,27,29,30],[31,32,33,34,35,36,37,38,39,40,41,42,43,45,47,116],[126,153,166,170,173,189,281,297,304,330,343,346,364,425,436,44],[46,48,49,50,51,52,53,77,133,141,206,223,248,262,264,301],[340,359,362,365,371,376,387,399,415,420,431,439,55,70,76,81],[85,99,102,103,111,120,137,147,157,158,186,190,193,197,204,216],[220,227,229,236,254,259,299,310,315,317,320,327,328,329,339,354],[356,373,380,386,390,402,405,416,417,434,438,54,58,59,61,63],[64,65,66,68,75,83,86,90,104,118,129,130,151,161,163,164],[168,187,209,215,217,221,231,232,240,241,245,247,258,274,275,278],[280,285,287,290,296,303,318,332,344,351,353,360,375,377,384,388],[391,398,401,403,414,422,426,428,433,437,56,62,67,72,74,79],[84,93,94,97,100,105,106,110,113,115,125,127,142,143,145,148],[149,150,156,169,174,200,201,202,203,205,213,214,218,219,222,225],[226,228,230,233,235,237,246,249,251,252,253,256,257,260,261,269],[271,305,308,309,312,314,316,319,321,324,325,326,334,338,341,347],[348,350,355,361,366,368,369,374,379,381,382,385,389,393,394,395],[396,397,407,409,410,418,421,423,424,427,430,435,60,69,73,78],[82,87,88,89,91,92,95,96,98,101,107,108,109,114,117,119],[121,122,123,124,128,131,132,134,135,136,138,139,140,144,146,152],[154,155,160,165,167,171,172,175,176,177,178,179,180,181,182,183],[185,188,191,192,195,196,198,199,207,208,210,211,212,224,238,239],[242,243,244,250,255,263,265,266,267,268,270,272,273,276,277,279],[282,283,284,286,288,289,292,293,294,295,298,300,302,306,307,311],[313,323,331,333,335,337,342,345,349,352,358,363,372,378,404,406],[408,411,412,413]]

def pr_3_0_0 := paidRows 2 [] (Free.huffFrames ps_len ps_syms [(12,0x3d2f8082c5bfbb0)])
def ph_3_0_0 : List Nat := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_3_0_0 : PaidLane paidTarget 3 0 (pr_3_0_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 2 0) (PaidLane.empty paidTarget 2 0) pr_3_0_0 ph_3_0_0 (by decide +kernel)

theorem p_3_0 : PaidLane paidTarget 3 0 ((pr_3_0_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_3_0_0

def pr_3_1_0 := paidRows 2 [] (Free.huffFrames ps_len ps_syms [(12,0xd2b6f9e0d09feb9e)])
def ph_3_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(4,0x35c35f9b0d7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_3_1_0 : PaidLane paidTarget 4 1 (pr_3_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_3_0 (PaidLane.empty paidTarget 3 1) pr_3_1_0 ph_3_1_0 (by decide +kernel)

theorem p_3_1 : PaidLane paidTarget 4 1 ((pr_3_1_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_3_1_0

def pr_4_0_0 := paidRows 9 [] (Free.huffFrames ps_len ps_syms [(65,0x1ebe552b8f00aa516fb829e8598fba053d2f82882cc7fae05a4161bdae0154a2df7787a50b820b31f87dd8e)])
def ph_4_0_0 : List Nat := Free.huffFrames ph_len ph_syms [(4,0xdb6b6f6dadb)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_4_0_0 : PaidLane paidTarget 4 0 (pr_4_0_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 3 0) p_3_0 pr_4_0_0 ph_4_0_0 (by decide +kernel)

theorem p_4_0 : PaidLane paidTarget 4 0 ((pr_4_0_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_4_0_0

def pr_4_1_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(129,0x6f9c2e2770f8bde9e95de0d7ac770436b1bb921af68eef06911dd92f7a20b73834927b8251427bb21a5e3fd7121abb911cd73c1a513f0e64a59e2774473acf2ba21a403f75ce0d20b55dde2f77a5f38bdc82f0fbb1c45caa5fd0)])
def ph_4_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(57,0xda0b6f37f6f9bc97bdcb7dfbe6d6ddfbe6ef72dfcddeadb98fef5edf3717bcdf36b6f9be6c35f9be6c35ef76d9ebcc7fc1f83f07bd0d7db73a5edb5274bdb6a23be63f076dadb)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_4_1_0 : PaidLane paidTarget 5 1 (pr_4_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_4_0 p_3_1 pr_4_1_0 ph_4_1_0 (by decide +kernel)

def pr_4_1_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(118,0x3cef44ee71433fc10df38621af7bc7704f3acf2b9c1af67bee886c2f8ddc10d2d9fdd13ce4501f705ef4f42dce0acdfef7442b37c90d5dc27dd3251627a8f3c1af64ee494f44ee094b3fde2867fbc6585c6eef4beb8e)])
def ph_4_1_1 : List Nat := Free.huffFrames ph_len ph_syms [(55,0x6daadb8db6eebb6cfbffbfb6e36db8efc77e3bef51bf621d1de8ef477de83b46fd8cdede8dfbe6d6dbdbcf5cf5ef79b5b67afc1f39be6f9b5b7afffcdb6a736db56f6d041)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_4_1_1 : PaidLane paidTarget 5 1 (pr_4_1_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_4_0 p_3_1 pr_4_1_1 ph_4_1_1 (by decide +kernel)

def pr_4_1_2 := paidRows 16 [] (Free.huffFrames ps_len ps_syms [(107,0x18d7a7df1c7afc5caae719bf2fce337eeef4a38cde6bd638e0d285e53cc99bcd7b473c66f349278e18acba7f12159a4ec9543fe090be523bb7c09445b6f993379a5e3c896aaf905b9c315b4fe1b99)])
def ph_4_1_2 : List Nat := Free.huffFrames ph_len ph_syms [(48,0x17b0ec106f44388710fd1f86bedbbdbdbdfb7fdbfedff6ffb7bdbdedfd1f86bedb7b7ae9bbc2aee050d70d70d7db61ae1af7ab9fdededdbf9fcfe7f38bf6f)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_4_1_2 : PaidLane paidTarget 5 1 (pr_4_1_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_4_0 p_3_1 pr_4_1_2 ph_4_1_2 (by decide +kernel)

theorem p_4_1 : PaidLane paidTarget 5 1 ((pr_4_1_0.map Prod.fst) ++ (pr_4_1_1.map Prod.fst) ++ (pr_4_1_2.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append pc_4_1_0 (PaidLane.append pc_4_1_1 pc_4_1_2))

def pr_5_0_0 := paidRows 17 [] (Free.huffFrames ps_len ps_syms [(125,0x1b97f1707bf4b895fa2a95ce2d2a95fbdc78e2d2a95c7d778e2d2a843cf5171557a5f38f3d105c51542cc7dd1c5154a63fd73c5a552f9c3510586f6b8e0aa531f770e38a7a50b8a20b31f75ce0aa531f87dd81)])
def ph_5_0_0 : List Nat := Free.huffFrames ph_len ph_syms [(19,0x21dc3b8770ee1dfdb076f6c1dfdb7b776eed8a3edb5b7b6d6d9db)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_0_0 : PaidLane paidTarget 5 0 (pr_5_0_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 4 0) p_4_0 pr_5_0_0 ph_5_0_0 (by decide +kernel)

theorem p_5_0 : PaidLane paidTarget 5 0 ((pr_5_0_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_5_0_0

def pr_5_1_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(136,0x8b936f5f786f38722efe82fa45eaf4ae48c6d73beec8c69077dd9077a5c25da2e18acd2f386362e18f78b8362e55f38636af7ce1bce4171172a942e0c70c6954bfa78ddfd3d2bbf463482e0df408c69542d238b58d20b701)])
def ph_5_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(58,0x18b6ceb2f6db0a17b6d6d95ff84bdb6a2585d785bd3de880fdc7fe235e35e235e3df88888888cb0b6fa6db0b6b685bcbdb6a697fd5ff8d78977f73f49ff)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_0 : PaidLane paidTarget 6 1 (pr_5_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_0 ph_5_1_0 (by decide +kernel)

def pr_5_1_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(126,0x12d21288a16abb8253d13fa0cbdcaa1094b3c3061b1833cf148e77a14329ef1cbe48c98869060ca2e387c79c8a17e706905ddc3eec094f78f74b6018d4a72a99fa365bd2b925ac6905b18e1af78b8fde2e552c19e)])
def ph_5_1_1 : List Nat := Free.huffFrames ph_len ph_syms [(106,0x5db58fc1bb731fca7675b41d97b6d46d6d8c73b7b6d6dceceb683b2f6da8dada18f3b8af3b3a76d27dfcd8209dbc576d6d6d9d86d675b7edb697b6d46d3b73b3ef6d75ad0f7e019ddf61efefbdb6d3bdcb7820edb75db6f6eb41aadb8d9876d5c730eda78e947db6c216186199e4cf379f84ff96e2db)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_1 : PaidLane paidTarget 6 1 (pr_5_1_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_1 ph_5_1_1 (by decide +kernel)

def pr_5_1_2 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(120,0x352cff618d533cae494f44fe7d0da7bc7f64a7ac3fe494b3c206508f85250cf0be9971886f9e310d7c5f4bde9e97d1288a03fe0969b1097ba7c1ef441775de29e9547ba0ca7a575dd4653d2f80c36882cd7dd91)])
def ph_5_1_2 : List Nat := Free.huffFrames ph_len ph_syms [(122,0x36cefdbc576d9dc976d2f6da5ed097fd1b51b5b675b6c3b6de3d876d9d6d9f7b6ee3b6e3709fd5709fce94db5b6771b671f1b71bcaaf4db8d95d556d3c79dc6f12b6b683b8edb8d952bfdfdb571c2c8ed9db7b7aedd77d835bb6f6defb14edae2bae7f2f6db3edb5ab94eceb6dae2bb6b697b6d9f6dadb295ae2ba0ffb6a36a36cb7de9bc5d3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_2 : PaidLane paidTarget 6 1 (pr_5_1_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_2 ph_5_1_2 (by decide +kernel)

def pr_5_1_3 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(144,0x4ef17d2f7a2a95c90d2ab1dc86554b1bb80c34ab47f5c4328abc7724368bc9288a4735cc896552e4f70434aa177557221a5529ee83288b13dd865ee550b8f3bd2f9f436b1bf9f43488fefd3ce450bbb8702529cb750e448bd154afb010fad9e5dd81)])
def ph_5_1_3 : List Nat := Free.huffFrames ph_len ph_syms [(121,0x1cd957f3470637fdcebf79a8f8ec1d86fff3656fe777ecadfcdaa395be2f6fddfb67796fa1ffbf7cda3bbf77ef2dfcddfba777ef9b947bf77eef53bf884e10a1daeaeae8987fae8974471fac7f97ff76ce3f074621c43d6b47f5a28e21c43887127e0fc1f838a3f07ce0fc1f83e06bc13ddb6dc6d9c7dd76dbc744fdd6a28f63a2babb5b7abb7a8ef6c741fe5dff5decc03b685871b9d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_3 : PaidLane paidTarget 6 1 (pr_5_1_3.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_3 ph_5_1_3 (by decide +kernel)

def pr_5_1_4 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(124,0x5459627b9f45de8be830da0819543e17d217e3fa5148e13dd90da2539b7dc10acd2f1f74032aa529ee894a72dd51e64a2a89dde2d363e22f4552a778e0d2ac9dc46519c2fa65d212d362932e2fa6ef17d0df3954beb81)])
def ph_5_1_4 : List Nat := Free.huffFrames ph_len ph_syms [(119,0x707e0f56af07899f4f5cf5d5de1bbf39b477987af7aaed75757576757574ddeba15757709d77175742aeaea13aee2eae854b11d2b5146fdf3728e88977a44e21da3f49cbb49b6a4c2b6ceffa6fff4fabff4fabfe5bf9bbd4c709dfbbd6777b7a4edddf7b56fe57f47e57ab7b9d96fe6f2dfcafcdf3656f20ff9be6f95dd1c1ab7d57fe6f9bbf768e0e5befdb85dc47)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_4 : PaidLane paidTarget 6 1 (pr_5_1_4.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_4 ph_5_1_4 (by decide +kernel)

def pr_5_1_5 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(124,0x3b7a5c5a9701bcd8b8b4f7885ef455f78368b47fce0da291ff3836894fef169b57be71e7a2e3f9c2ee971f16a412fcf1f0bbd117de0da22385bbc159a493dcfa53d2fb7dcfa25d4bfdeefd0da2f419574589f7403)])
def ph_5_1_5 : List Nat := Free.huffFrames ph_len ph_syms [(60,0x2089758e28f7aedef88e80badeb82def06f5e57af0efa0fc4bcaffcdaa3c5ebcc9b0dd65c6e48a21efa6d34423e97c1f83def07e0fc1eb451eb6b783f07e0f9c1d272ef8385)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_5 : PaidLane paidTarget 6 1 (pr_5_1_5.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_5 ph_5_1_5 (by decide +kernel)

def pr_5_1_6 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(115,0x1b4f7cfa5109fd128987fc128a87fd12877084a338521abbc5225c6242f9052575fe5f4434aa7fa21b51bfa251507c8ee086d111e3beef03bed8f8b52f1716959a1086f9c2fa5ee9f06f9e882ee8e)])
def ph_5_1_6 : List Nat := Free.huffFrames ph_len ph_syms [(73,0x26d76f575757717fc561d7442aad74425d5d5dc5d5dab5576e5cfa7af7aec3feb3f87784721feb1faeaeaeaeaeaeaeaea55dbd156deae8ab4424b7af0ef6b7907e08225907f7afbafa6f88e08233c770ec1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_6 : PaidLane paidTarget 6 1 (pr_5_1_6.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_6 ph_5_1_6 (by decide +kernel)

def pr_5_1_7 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(117,0x1552e2feef16c72159a1832917d7c12aa27f78a85e17d12ea5f0436b53e3770434a17fbf42b35ed1dd90acd2f6186a595727b92327c1a5501f73e96c72159a1430d5dc2861b41894cbcbde2891791ee81)])
def ph_5_1_7 : List Nat := Free.huffFrames ph_len ph_syms [(113,0xc71ad47d15b9ed1451451cc7bf77aced115568891451ec71ad1bf6eed10f68a28d6a28a28dfb10ee9f893a28dfbe6e9ddededea3bdb1d146f4b1ef46657ff7b7ba3461de71ff5bc3dfe9b4d1d1a07bef6eb6f5762b5761df7ba346f731ef6f49da5ffdec3bef6f5cf5ef55dc3bbdbd2767af7aba2ad12e8aab5d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_7 : PaidLane paidTarget 6 1 (pr_5_1_7.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_7 ph_5_1_7 (by decide +kernel)

def pr_5_1_8 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(117,0x32f1787c5afe3e32e3e1d7c7c1be78c435f1097bd542928c7c212b47c292a07ef7de2b47f77ff04a53f0ffb279e9ef1cae486942ff64aaccff642b35eb1ddfa1a559efba0ca7a56efbbf4f3d3d2977dd12aa5a5fee9e)])
def ph_5_1_8 : List Nat := Free.huffFrames ph_len ph_syms [(88,0x18a5c67714b8a5520b7bc160fd4b6a55563ca51f32cb17de92cb2598140380700e01f5bafb8ff03fff71dd5fda2fecadf195e2a54b6ecf2741fd07e8e57fe6f9dc5ecdffe3bef471f477b7ab7ff8efbd79d4c9b0dc2f78dc9e6f32b56f451)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_8 : PaidLane paidTarget 6 1 (pr_5_1_8.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_8 ph_5_1_8 (by decide +kernel)

def pr_5_1_9 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(99,0x155bdffc112f41094a711ff644bc5215d052536e109463f0c4aa842529c67f9f44bc4246f8c42bcb0e4b6392ae2fa3ef1fd0df3850c2b9dc39097e291778fe97bf9e9e96e89)])
def ph_5_1_9 : List Nat := Free.huffFrames ph_len ph_syms [(108,0x638b6b6c2db8175b46d6d6d6d85b61c71e576df47c5b59fff152db93c54b6952b542a36b6b6ffccd283cafcdba3e3883cafcdba386b6b697b6d6dc85e17b6dc19e617fdd7c2f6db985775d47fbcf75d1b45d820eebb07e0faffb69a3e4d47fe4a45ef330f5f252cc7986ea3a3b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_9 : PaidLane paidTarget 6 1 (pr_5_1_9.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_9 ph_5_1_9 (by decide +kernel)

def pr_5_1_10 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(106,0x197e3f5f3835778c44b2d1ff78aac1ffe895503ffd912f41fd0daacff3e955fdffd112f17d0ae8392ab33fc910f8fe8fbc7f4f9fa0e44b8a4affc8292ab70be940bc2929e785251cf5396e89)])
def ph_5_1_10 : List Nat := Free.huffFrames ph_len ph_syms [(108,0x53ba7af7af59feea23ac5719f6ffeb15fddd3ffe4db5b5b5b5adedadadb15144a78af3bec54fbbd9b6b6b6b6fbba9ff6dc71e57f7653ff93c54fbbd9e4db7d5b610a90c3a5f7adeb73edb71003f07e01c6bd0d7bbbb9ae801f777735d003eb7a26c9b46dd6f3d413f40a175ada3695d0546d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_10 : PaidLane paidTarget 6 1 (pr_5_1_10.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_10 ph_5_1_10 (by decide +kernel)

def pr_5_1_11 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(100,0x4b17fc2e32e2e12e2e3ce3b85232fc978525b7bc7c1abbc6237ff1886f9e3113ff2084a87fc2e281ff0b8cb99f0b8cbe9f0b8adbfc3e32da7c2e12c6ff0b8ab3fc2e28cff0f8cb09fa96e8e)])
def ph_5_1_11 : List Nat := Free.huffFrames ph_len ph_syms [(42,0x31c51caad07f84c6614285cdff502a381ebdeb828a28f07e1baedef07fdffb7694a952a6a6a51d29c9a9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_11 : PaidLane paidTarget 6 1 (pr_5_1_11.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_11 ph_5_1_11 (by decide +kernel)

def pr_5_1_12 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(117,0x79c8392a67c3e29cff0b8a09faf9c555f7ff44a253f9f44bd3d13ba21a55defb9c519c392b67c390df3c5f435e55f64a239fe886d55ef1dd928abebfb82512fad0fb92519c3132e213778849dca1796e91)])
def ph_5_1_12 : List Nat := Free.huffFrames ph_len ph_syms [(83,0x161ec3de3977f098ce2a458a8c519a587b0f49fa56a2369cbb6a3fb87ff30e78f56ab8c39873c7ab55cedc7aaef6f5d3ef30e61d71c07f80ff7187108c39876fff8abbe53bfa227050a17154dbe6deed9ff9b78355fd106fdffb05d93)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_12 : PaidLane paidTarget 6 1 (pr_5_1_12.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_12 ph_5_1_12 (by decide +kernel)

def pr_5_1_13 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(143,0x62b2f1e1b90633d2d8fa6f812d620b0df478118d2a85af78e1b2de95dfa31af58ee0318d7b4777e96b1a416e08c6924f73e8c6978f1ef20c6cb7a5c6f9fa5b172a96bbc086942ff218566bd93bb0ca2af82555ec6fee49473e1714670b8cb8b84b2a89ee8e)])
def ph_5_1_13 : List Nat := Free.huffFrames ph_len ph_syms [(108,0x3e7f3f9fcc4b12fe625a47a27e5ff0582d55ff1cd00e6193ccd67879fe83dedea93a2ff9e7f14fef5c9e83d07bdbde2765ff637de897b9fa8ff8977b7ac4f7a25b1be83d0712c4bbdbd027bd12d8de0e6193cceebfe6593e1bf1dba7e645d3fec7bd477b63bbbdd3fbdbdc778e3c546f731ef79b4c7777dea227228b6cfb27ff1b78dbeb7fd1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_13 : PaidLane paidTarget 6 1 (pr_5_1_13.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_13 ph_5_1_13 (by decide +kernel)

def pr_5_1_14 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(124,0x62b24efba0c6a2afcfee70d455b9fdce077db1716a5d82e2d6fdc216b1587c30afc31157da8212d6d5e5e0b589b7f0354cfc2e2d2df10ede9716b45c306f8b8b62f10695f957ce2d6abd0b73862b249e1b99)])
def ph_5_1_14 : List Nat := Free.huffFrames ph_len ph_syms [(35,0xdfcd5cd5fe66f99abbe3bd7f5efeaaeaaff304112d55c4b6f62557fc77b6aae08225820fcfe7f312f3da47)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_14 : PaidLane paidTarget 6 1 (pr_5_1_14.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_14 ph_5_1_14 (by decide +kernel)

def pr_5_1_15 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(126,0x6e9f0b8669f0b8609f0b86f1faf9c3149ffe70d5c3ffc11890fff444bb05c346f0a462b0a46c5e1f0d57a57786a9797f7046a9597f724622bcfee88c4539fec7911aaf4bcdf3c5aabe552bbc315bd63b9f462b7b470dc7d)])
def ph_5_1_15 : List Nat := Free.huffFrames ph_len ph_syms [(61,0xa54a9520b05a99570582c160bd3ffc6ff91fcce55f25f1bfe47ed2f2af09655d2cabf87e0b3fbef9fbebc167f7817ff0fc1783783e7e0bc1bc29ff81fffe3fdbf9fcfe7f3f9e7b48ff3f9fcfe7f385ff83ff)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_15 : PaidLane paidTarget 6 1 (pr_5_1_15.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_15 ph_5_1_15 (by decide +kernel)

def pr_5_1_16 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(144,0x19bf2c2fa66fddc2fa345f97e1f07bf4f895f8bd154a046a2a9afe04cde69558e019450bca53c833379a55a38865148eedf09e018d96f4b2df225b172a95fbc096fee41096936f5f04b6af4ae4969a55f05a55285b8f1c5ac550b3ef01a67c2e1aeffa96c79e)])
def ph_5_1_16 : List Nat := Free.huffFrames ph_len ph_syms [(85,0xeef330c9c1afffccccd2704bffec9f9dd93b3bb27e1ff4eedbfedffdb7fbd88f7b7aa4f7b7b7ac4e21c4388710e24e21dddf47eeee09ef5fffef623dedef13dedede813aee055d5d4275d5dc2799ccf363fec9f0de4eed98ef309de64254bbaa5f5e0b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_16 : PaidLane paidTarget 6 1 (pr_5_1_16.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_16 ph_5_1_16 (by decide +kernel)

def pr_5_1_17 := paidRows 6 [] (Free.huffFrames ps_len ps_syms [(39,0x18d2a9f7cfd2ab7aecf9398665d292dcdf1c96cafc427afb1a55281)])
def ph_5_1_17 : List Nat := Free.huffFrames ph_len ph_syms [(37,0xa7fcffe29f8bffb93def6897e0f7ecf27ada2be3723c6d749b91f6f6c8ff5cfcffff3b647fae7f7bb9ff0ff82f7e2c9cbdf)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_1_17 : PaidLane paidTarget 6 1 (pr_5_1_17.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_0 p_4_1 pr_5_1_17 ph_5_1_17 (by decide +kernel)

theorem p_5_1 : PaidLane paidTarget 6 1 ((pr_5_1_0.map Prod.fst) ++ (pr_5_1_1.map Prod.fst) ++ (pr_5_1_2.map Prod.fst) ++ (pr_5_1_3.map Prod.fst) ++ (pr_5_1_4.map Prod.fst) ++ (pr_5_1_5.map Prod.fst) ++ (pr_5_1_6.map Prod.fst) ++ (pr_5_1_7.map Prod.fst) ++ (pr_5_1_8.map Prod.fst) ++ (pr_5_1_9.map Prod.fst) ++ (pr_5_1_10.map Prod.fst) ++ (pr_5_1_11.map Prod.fst) ++ (pr_5_1_12.map Prod.fst) ++ (pr_5_1_13.map Prod.fst) ++ (pr_5_1_14.map Prod.fst) ++ (pr_5_1_15.map Prod.fst) ++ (pr_5_1_16.map Prod.fst) ++ (pr_5_1_17.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append (PaidLane.append (PaidLane.append (PaidLane.append pc_5_1_0 pc_5_1_1) (PaidLane.append pc_5_1_2 pc_5_1_3)) (PaidLane.append (PaidLane.append pc_5_1_4 pc_5_1_5) (PaidLane.append pc_5_1_6 (PaidLane.append pc_5_1_7 pc_5_1_8)))) (PaidLane.append (PaidLane.append (PaidLane.append pc_5_1_9 pc_5_1_10) (PaidLane.append pc_5_1_11 pc_5_1_12)) (PaidLane.append (PaidLane.append pc_5_1_13 pc_5_1_14) (PaidLane.append pc_5_1_15 (PaidLane.append pc_5_1_16 pc_5_1_17)))))

def pr_6_0_0 := paidRows 7 [] (Free.huffFrames ps_len ps_syms [(57,0x6a2a95fbdc7811a8aa571f5de046cb8f3e425154a63ee9fa35154a1bdae78a2a94c7dddd81)])
def ph_6_0_0 : List Nat := Free.huffFrames ph_len ph_syms [(23,0x9db3be778ee9df3b5474770ec1dca38a3884215db17db7b676f6dadb)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_0_0 : PaidLane paidTarget 6 0 (pr_6_0_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 5 0) p_5_0 pr_6_0_0 ph_6_0_0 (by decide +kernel)

theorem p_6_0 : PaidLane paidTarget 6 0 ((pr_6_0_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_6_0_0

def pr_5_2_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(136,0x1b2c3865b170918cebeaf4a618c566bd6387462b35ed1c3a0efb62fa5a9760be96b7ee1c96b159befd2d6375793b25ac6936eec9dbd2fa5ad17d18379a17d2d63dc392d362e55764b58dabd73e96c5caa50b1f462b349279463159a5e3ce3)])
def ph_5_2_0 : List Nat := Free.huffFrames ph_len ph_syms [(185,0x4b89505f2b1f3399c422625cce769589f3399c42225c4ba77c59c30c4225ededededededf3deb43d23ba3e23bdfef7ef6f6f6f6f6f6f6f7b50f48f68f8888bd5b64ec59e51f09ef838efd1f99c51f09eff4fa65eff23e3a60896a8eccf20fb23e34ded369923ca5e1a7d3e9e23e38bff4c1db74ce08f82974051d933fc3e0a5d04b75bf8bbc3e36b4947b5be13e26690eee1f44f829740451e19f61e52f09bbf6c89f13344bdbdbd12ef6e9ef4a1e91d61f11deff7bf7b7b7b7a91c4b12ef7e6f7b90f48f30f8888)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_2_0 : PaidLane paidTarget 7 2 (pr_5_2_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_1 (PaidLane.empty paidTarget 6 2) pr_5_2_0 ph_5_2_0 (by decide +kernel)

def pr_5_2_1 := paidRows 12 [] (Free.huffFrames ps_len ps_syms [(75,0x2dfde2e5efd1b2e67fc86365f4ff90c6cb69ff2196c5c9b7f7e8d9613fe431b2fc7eae4312ec1431a37848c62bcbf1d1b2f17fb0c6b5fd5e94c3)])
def ph_5_2_1 : List Nat := Free.huffFrames ph_len ph_syms [(134,0x16cb47887893e2668a5297df109f113399a229cd17c027c44ce6688a713ef9f8f8899ccd13305df13e249f334538ef7c7c7c44ce6688a52dbdf2f1f113399a266063a5ebbe4e3f25f25d13301c6bbe243f071f92f92e8999980e55df1c5f3b1f10889712d9df1b1f8a4fc97c9744ccc33be063e67338844)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_5_2_1 : PaidLane paidTarget 7 2 (pr_5_2_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_5_1 (PaidLane.empty paidTarget 6 2) pr_5_2_1 ph_5_2_1 (by decide +kernel)

theorem p_5_2 : PaidLane paidTarget 7 2 ((pr_5_2_0.map Prod.fst) ++ (pr_5_2_1.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append pc_5_2_0 pc_5_2_1)

def pr_6_1_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(151,0xc69542fa353d2fa4c6a2285c1be99192e34635154ae23192d211a8aa50b4911a8aa589863515487ddfa3159b17d1a97f1fd0b7a40c6a2afb0c6aabd2b88c6a2af4f7418d45563b80c6368aa1612235157dc63555e97c4996b1a552b883)])
def ph_6_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x176e16d0b7c30b6b6b6ea3e369a3e1dbd2fe7efd97f0771afbb52fba6da6ec6ea444476b8a9b68e472444476edb88db7bb1075e6c3b2b9222184f37d6884ebd7b7b12d75ae91c0dfb7b60972367f4137b138972367f410af5e4d6a090491db1026d27cde84a13db0911e6ff37d6f9bd1c8e6f6e6f7e6fad4723ab5ce4f03748ed71d79b9becd8765723a22184c3adb7337d9b02bff972216d853213325df977ef56d953e2bdf8),(12,0xc0b79db09997f7475f7b69d616f6d6d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_0 : PaidLane paidTarget 7 1 (pr_6_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_0 ph_6_1_0 (by decide +kernel)

def pr_6_1_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(138,0x18dd5e4108c6936f5f44634ab73fc11a88f7ff06c6362c6305e206339eaf7d8635155d7f2b9f4634abd3dc8631a5563b90c6aa973beee318d2ad1dd86351143beee32dca46362746368abe08c6a62325a62305d3e19ce55285c191)])
def ph_6_1_1 : List Nat := Free.huffFrames ph_len ph_syms [(179,0x19daed3177ee9bdbdd4771875b6e64bffc2d31131216d85218512fb9d9fbfc28fe88a95202de9e48aaefa54a972aebdb512c5c4be88b9732b6a3a3e6c6bafbe1cb7bf7ab7de82d488f56fab6b60b5223d1875fbccef3736203fcb910c0e82bc7bdef56fa0c69e8f46b9d71af1af4ef235e235f2c6b82bc437b8849dfa0a5e21de3be9b4c51eb7d1a3483b71e8547dae3edf4d211db4bc25b2ca3eee58)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_1 : PaidLane paidTarget 7 1 (pr_6_1_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_1 ph_6_1_1 (by decide +kernel)

def pr_6_1_2 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(99,0x1a91ff0d183bf3fa25d93fa37ee948c566c7f46cb89d18f78e196a58c3524645e3a636ef143192e2746f9f8d18de78b18d3bc70c3ffd3262efd2c66ffe92322f51e319dff2a960c23)])
def ph_6_1_2 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x3d91909113384d0f968fbbeadf43bb7a3deb5ad6cce776b687c177f6ed0bafcccccf5873fe69a0c768884b58ffee9a3471644886978430e7fcdcdd0f9b0faf343a210c75bbbcc34774707794266851d0e532bbe4d69b2c5664cae4f19d79b9becd834657d7a39222184bfbceb75fdeabff01fea3997fb2fe6872b91d0b8ceb25c7e32657239c962d3af0b70b73c5b195e5b2430baf362ebf32aebd32e57654),(75,0x38eb2be47239075015dbda6ee7afde6d93b88ddb78fde6de3b88f5a3fba6f6f377c91fc3aa3c45ad6c3416c5922267096b5bd63d7fa51e0d9eccccc)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_2 : PaidLane paidTarget 7 1 (pr_6_1_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_2 ph_6_1_2 (by decide +kernel)

def pr_6_1_3 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(156,0xd44523b8e8c6d1542dcc88d5670d18d7514329ce55f618d55d9fee31aea246539eaf4aa6318d455286c3a35154a26618d4552f18c65ac6c7f46cb8c995be8aa56328c6a2af8e8d557a53a1d1a8aa5a308c6a7a553c303635154a86618c695487e0ca3)])
def ph_6_1_3 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x26b83ffa45be2de3ee347dc5be372c5bf2a8e172ff0a25754b9536e174308e8888eda972a8e4848888edbf7ddbefe643b2c23a22184b5903ff47889978b5e7f40fd03fc0c741bccf267132f932f1168ed75e7fb776eedda0ddd10e8861ffed4d4d7087443b0828ed88136929be5fd3474d7fc763b61098f2fe4b90482848ed881397f0a3edb42c21616d0adb0b6dbb6db77815b631d35c824848ed8817bd5a6f799ddec6bd3b8cae3df8),(83,0x596b12e8beb3efd71dee205db199fa476a550fb1f697231ddeb9aae773b9c5bd347d8fb4d4d5239c83ec7dc6c5be372bb2a8d12c29528fbc50fbc4b18e9afe257512bef3f6dc8b78fb4d74d1f69aa46d4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_3 : PaidLane paidTarget 7 1 (pr_6_1_3.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_3 ph_6_1_3 (by decide +kernel)

def pr_6_1_4 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(131,0xd557b277218d45513b98c6a2af0fb88c6a2af1dc463513fe13a365c78c64b8d18d1ffc78c43d2467ffe9031fff4e197ffd1050c6a7bfebea310f4919abf557a573e8d455e9ee031a8aad3ddfa35156d7f7618d557ac77218d552c6ee61d)])
def ph_6_1_4 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2092123b6204b5f816b000404848ed88b2d75ae0b5a076c2476c4777f4d4d72d62412420923b62049a9ae5ad34221d110e25cb5840a2049a9ae5ad4b08814409c15fdcb5a0dc2051024d4d05ad012123b621e3fdb535d9b5ad354c4426bc43374aea54a95af677af66c01013eb77d6cd820227d6e76ff7af0f7d77affadc77fff5fd6e4acda54a8a513eb76fff5d96b12688774b1d8ed88177b8),(58,0x12b36cda5d77d2a5faef5ff5b87b7782d68241242476c40a1353416b10e887451da2824fc307fc42fac5f5f7b11bbe2377c972d682)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_4 : PaidLane paidTarget 7 1 (pr_6_1_4.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_4 ph_6_1_4 (by decide +kernel)

def pr_6_1_5 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(151,0x28aa27f419455e3fa0ca1dea1432ab33c2065129c274aa8cf2f8e9557ac7f119552c6fea3288a47bae3a353d2fa4ca7a5bbbbad874a2af1eebb0ca7a5bbbb2d87464b89d3ae8aa57018c6d1542f36444bd154be6618c6957dfa3555e9536098d4552c6c23)])
def ph_6_1_5 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x31538a99bba9c54c8ba965752a52ecf278e2a5f9d4a9963c38f7b3c9fcbe3a5a3a5f0f4b9e7d2d7576aaeecf2772eba7d5d3eb6dcfaea7d9d6d6d4a803446d85b616d9d6d8a78650b6e37b3c9924b6ceb6cefbbf761640330e61d31ead571877003cc3b901edb8d952b55b531cab6f13b6956dd270b52e1dfea5f7747fd022122223b6a5e5dea6f52c221d111e22215eddc2bdbbb776ee15d06e10ba196e5ba9c54d210eb6d8b826f96e14e58885b6148843af04df01961222184),(60,0x1b7e4e2b30dbdc60f722e24fead5764c93fc4fdd80f763f2f938acda769c8bb153eef6793c54e2a4925b5d2db3c9939a27417d4ae2a5b76793)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_5 : PaidLane paidTarget 7 1 (pr_6_1_5.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_5 ph_6_1_5 (by decide +kernel)

def pr_6_1_6 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(132,0x1b9fd28aa535dc263640c3522679caa103288b70d18c9cd951f3289e874ca2af1cbefd1b20651142fdc61a558be94f4a133288a17770fbb1f4a2a96eaec3a5154b76761194f4b77763b08ca2a96ef6c3a512fa96eb6c43)])
def ph_6_1_6 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xb594a19d9d9d1c79d9d9d9dc579c76d9ddc76dc2f7d8f6b88dbaedb6d6d652b59d9d9d9d9d9d9d6dc579d9d2f78d5a5bdb5312d652d76b8e7ef27df98ee75df758f6b99cbbcbe5896fbdf658fbee777defb22ffbef2abb69e63e5aca53b2eef41ca75f7833b3a539d6d9d6d9d6db270b3ada14edb8dba37cb594ad65de7be3df44fc37b49145ca72ad74ed40c4ea07c310705ae9da509c60b5c6f2abc9d6d3270b3adae4edb8e2ec5ddf73038206272802850b8a803855fb8070b7f7),(101,0x6bbe75f1c2688214eebbff1c33fb574fbe23fee47209cd4ee94ad3b3a95feb1da5e201df73a7ec71cfd9fbdf658e1331ff0984d71d27de13041ccec75c7576130984c2769db3a7df738bdba2d6d6526d4b3ad8edb3adb3b3b0b6ceb690de185b4e5db725ed4bdb697b4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_6 : PaidLane paidTarget 7 1 (pr_6_1_6.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_6 ph_6_1_6 (by decide +kernel)

def pr_6_1_7 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(118,0xad9f13a529de864ca7b270d194f78e5f0994f4ac7f4994f4a9bf8e9552c6fea32aa541ff1d288a47f518d97d0da20f1945c70fe8969c32dce4373912f2fa05f2e3cf49c94e72285dd744a2a9547eec63)])
def ph_6_1_7 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x9d9d4bb3c9e256279daa16a85f27abaef1b75936ff3d5aada98f3b3b3a9549d2ce859dc6f669766eb8952bababcea64dce859dc6d2b6e65c7f87cedb7b542850a7edeb19e222d2c2aaf6a850a1429fb7ac67888b10aabd0b814fb972e33c5dc5d11f489eb6b1e4de0b7beb419d7c7df72ecb1e4de33e9e13fadcb3f8dbb4de9ef639f09ea847cc7b97067aaea09f6f1d0de11d56ed3e98473e847d672273edaca56f60cff7df4fbdfd310209e3efbfa715bec7f6c272cfe4aec19f109f7d86da74fdc139fbdf76ae9f7d73fe574fb76a52),(41,0x4b3b3a9677dde373b8dfbb4b8de7afbbc9dcab56ae637eb8de3617302850b54aa59d4a152859d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_7 : PaidLane paidTarget 7 1 (pr_6_1_7.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_7 ph_6_1_7 (by decide +kernel)

def pr_6_1_8 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(100,0x517cf0e1944f3c3c61b97d28ae7868ca239e1132894e1132d4c99d69e310f4998d693a55a64c7dd3661a9d302e9833cf510d94e7886ca8b89d2acf1fd2897c60caadde96eeec13)])
def ph_6_1_8 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2185b6cca503c0ada22edb3ada15b406db3a95b64032496d9d9d0a9675b609e771b19b5696f6dcccbb85cd617f5f73b3b3a152ceb6813cecee373b9982edb989770b9c2f3a1675e7539d4b3adbf8f3b3a38f8dceb13b6eeb893c5df5bf274a16752cece94f1b0d4b817189e75c49c343652c6dec7c6f2abccfe72b3b3a16752c33a95b1e10d4b0c33b89434352cece9f6752b6e37eee1715fdb42c2f489fa59d4b3b3b8de7aa5be762bfdaffa5bfd658de7acece9364d859d4adb8dfbb9ddd7aada16ab0bd5),(134,0x29f5cf58ccab4f4c83a6e39c8cca74fb3b3af58cf2ab6ad2dfab681d77efbe9f7bc5d30429f77dbd6332b55b4cadadd330f2359553eefb2b72e332ad32bab68461ffef92f5942cfb8171b19e67a850a16a956d0adb3b3adb6b6a95b71b73295ae3695df1b675b6742c3036da5ff19b57281e05b69b675b6742c30385b42a54a7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_8 : PaidLane paidTarget 7 1 (pr_6_1_8.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_8 ph_6_1_8 (by decide +kernel)

def pr_6_1_9 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(120,0xa2a878caabd2dd3d926356cf7a5729945513f98c368abc7f01945561ff1d28ab43fee328778b194cffc4e946789d2b67e274b4d4be9969a30df3a7f465fa78c35e93a5ef97d0f7a2a85f4a2b1f0c19440bcb77761d)])
def ph_6_1_9 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x213f727aa137ac6613aaeab3427ee1382850a16ab9cf58ccddee0aebfba84e9dc327cf784dd8d8cc26edfb9b4ecf7ba770c9ea84deb1984eabaacda755742cae939f5cf5fbb85bb4eaaec078152ba4e7d73d6332aed3aab901e169d227098362ebef9d9dc5273ee21bed85b98beb83aab1272cfdc0d5700f0a1428581fee73d633c70572fdd503fdc54af139f5cf58ccab8aba3ffdc00f00b6627c2792e3adb2b3a84e13100829f5cf58cf2ab732095994e9f5c95eb19e356eb320),(83,0x387c376cf278981c103070b86a0c786db8ded7fd9e4f18b2c7878c8bc0d5c3529c6d2c38dc33a942a53e373b3b8dc33b3a9ea881676c3853c7bc2726f19b826e5079ac3b84e30fe4e13bdbd74fbdd00f9d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_9 : PaidLane paidTarget 7 1 (pr_6_1_9.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_9 ph_6_1_9 (by decide +kernel)

def pr_6_1_10 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(132,0x559e3fa519e2865144e95a7a850caabd2f98caa968f750e6194552dd15ca328aa5bb0718ca2a96e81ca328aa27f41943bc40ca25f10328cf10332d286259542465454caaa9cbe632aa581ff61944523ddfd8865154b76f61d)])
def ph_6_1_10 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x31d2f67f2f13f97c71d2f4bc679d1d2c1bd28c1a081c9c20e1a6cf26060702a4e170d418e960deb1306820727081144cdf5a95991709c8e96a4ac46888d111850a174b69a8038500f8e96ac7878f0f10c71d2e27fed896e38e208a3a583681d144169b4d14400380700e01c03807b58285b58293dc2850a142d1dc280700e01c03e9760aa00e142850a142807c74bc9ab1e1e971ef75fa5f0e79d7575741bb2eae88faeabb8ecf2616ba76940e145660),(61,0x1a00ec37d2fe5d03b958e960deb678bb17621c3d2c1bd6cf130682072708387a5837ad9e3c3d03958e96db8dc4f678c5963c3c79ef03529)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_10 : PaidLane paidTarget 7 1 (pr_6_1_10.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_10 ph_6_1_10 (by decide +kernel)

def pr_6_1_11 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(126,0x12f3fa5154a17755720ca2a94a7b8361a5593f8e94678c99969933774918969e33ce9e32772a870ca25385cc36af42c651578e5f21869558fe232aa58dfca61a55a3fa8ca2291fda6365f434aa17770e3194552dd95ca3)])
def ph_6_1_11 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x8e8f41e199a37ca7e1b94c263309e04f7ee13aad3ffc26a0fff6629a3b2715ffb8ae01f8aea799adc2d0a693eec9964d6682fae7ae6b761d81f88a2533f73a38e9e062828c517bc5a9e5388ecbefb5767bdd456a27f75b5a95fe32b2d7f65a477ad2d207a28c8dc6b11e5299fb11a2881dd1123dcfa588d15e75228a28ae89fb10f5b63731a2636e731aeae88df177294ecbb8babbdb75d12ebb39f5d51deeabbd6fadac7826704f6fd369a28a1fb97658f5ba307460a3a3ddba28837a55aeb5a81c9c20),(117,0x1c6f78e13780e0a28838df74f1ed3f080f2d1e8c04388c43887b1b887ca53411b47f631b887f9710e21cc9e21fe5fc646b646f7b5a237777d6dee577b95843caf90a68ef69da76077103eedb7b8c1e186829a641072dffbcb70396e03e5ab6f2de07c0466ca5343f66389744c680f98e25d1314d0fda3a33fbe8c1d183a3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_11 : PaidLane paidTarget 7 1 (pr_6_1_11.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_11 ph_6_1_11 (by decide +kernel)

def pr_6_1_12 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(136,0x50ef1c328a2c6569ea1c32aaf4be932aa5a3dd51e5194550d99557a5baeb91b192861b45593b90ca2ac9caec328aa27f519473f1a30acd48194550899557a5f06ca2ab1fd861b4550bba6b8fa5154b775718c4b4c994552dd55c33)])
def ph_6_1_12 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x8b03451107d4b9d81fa56d6d6c0b2b84eef64fc4216b7f1553bbbd93ff220833f1153885e16cedde88e164e2b31dbdd60f722e2511dec9c077487eedb7bac1eead748e06ed5fddde6dc0704c4a2385930b5d3b4a93851598094d77b6fe3a7b278dacb13afe4abdd516ddf154e07f5a88eadc9838b62b301bbe39b7fd1c07e9a223ca8e0b511bb4a9384e306e9b68534ddf0e41f7401f441dd071471fff41e054db429a3ad3f0705ae9da549d2709c60),(117,0x451cb3ef4e4acc8b91708c47967de9cab511eb503938402311e59f7a72847ad391444794fdb6c13cfb49aad64d5a223475ef03454a223ca7ec469379ba911756234579c46888f294e7db9ca11aad446ed40e4e9384e707822888f294cfdb6813cfbc508d56b2464888d1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_12 : PaidLane paidTarget 7 1 (pr_6_1_12.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_12 ph_6_1_12 (by decide +kernel)

def pr_6_1_13 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(143,0x2894e5f46caa9637f1d0da2ae4ff64a2291c2dc74368aa93dc865154bedf7319445238cfeec32aa50bfef73194414d94552c4f7799559397d46326cca8d99451332ab1632a4e52384f7419557a5a9fdca65129ca6dfba1994552dd46f9c6559ea5baa3c83)])
def ph_6_1_13 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xd1f857aec142804b12a29712ed3fa47234bb3c9c8d752aea55db7796ed2e2ea55d5dcb11f5c421614b0ba8b75dcc5baed5aaba0b75d5d85baea55d4aba9702a5d27aeaeaeaeaeaee35631faeaed6dd744ba3b73ea55d0abb6b2ee2ede8bbeae23550786ef4b8942e255d5dc5d5dd9e4d2a5c71c49b538a9929e1a9917533bc3d9e4d4a94a633ff4fda75569ea937d32b9ffe8f7cd55d05400e7daa1429585f8f67de9c2c6d75ad40e4e106b2e6fe49b926a74d7f),(162,0x7bffa7ed3f5d5bca7e4df4ca847c7be6a53fd05d55d55400e7db97b154510f7d369a0d1d2ff6fa5a0f4bab6d2e23e8d17a72e7937bd3fd3b4eaf4dd763f3eeb39f62ffcfa7d753ee2feee9f1079856d6c56a3617ff9cb7799f434da508328cc24ba8dd56bababa25db673ed9751443df4d1d2d96fa5b4d0683d2eadb4bd2c292dc2f07a5b9f429d39f7383850a16a9f6d631b850a16c7d0a142e67070a14285bdaa2ef3ee1bd541542)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_13 : PaidLane paidTarget 7 1 (pr_6_1_13.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_13 ph_6_1_13 (by decide +kernel)

def pr_6_1_14 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(103,0x6d1564fec945513f8e8d97d3cf44163287789d2d35313b7e7c5b9488be969f0976bd392dc844b0ba6276fc84f5f90917cfe88bf9096be93fa5ae72a84205f2128a47ca1774a3)])
def ph_6_1_14 : List Nat := Free.huffFrames ph_len ph_syms [(130,0x223e8f468bd3f87d1b4d100f7d3d1a3a0f3228c7beb5d295bb7bdddcb2e569e0ff0dbf4fd6fdef8dbfd38adf03652cbc3719e8da68e8c3df4f4689fdcda473de937003d336c1a6700499f741108e0a28834bc03ac011f74254cfba83abba12d1a21bb0c20eaee84b47a30dd862d6eedd19a3760d69a33d5e9a3611f2d56d94fa33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_14 : PaidLane paidTarget 7 1 (pr_6_1_14.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_14 ph_6_1_14 (by decide +kernel)

def pr_6_1_15 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(112,0x28a3c6554b1bf94ca22d1c8eec328aa27f1d28aa58efba4ca2a9667f71996a4e96b1b1c997cf8b7313af391af2120fcc4f5e6a4236721ee9c30d8ba721a17a884a65f1430dab39542ee99)])
def ph_6_1_15 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x5d12eaeae88fb8baeabb6b5ad8bb7a2ab98bbb4f888b4bc562ad6b055d5deacfaba7d5d753eaed8fba369a3a30f7d3d1a3a0f3228c7beb5da369a3a30f7d30440da50b4660aa0e45a68345061ec48a33f7302906a120d4081ea838059c107a6d3867a67f7a346844f5a0f33d6c14bc74c0dc16670869c470f311a3e9e67f4ce0c47dad1c6788f6b7eb7da365e03a61ef46d345179a3a3427b00311c36b846788ef30d1f4c3db4d068bcd557da388fab704ad),(2,0x5d5d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_15 : PaidLane paidTarget 7 1 (pr_6_1_15.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_15 ph_6_1_15 (by decide +kernel)

def pr_6_1_16 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(107,0x5a93a75a4e8d69232ad2461a9931774e9951d32a2e38656bfe418328bb70e186d1542465166e163192e654536513d0d994f64e13a5171cbea3288b53fdc6511537f019458dc8f74d3)])
def ph_6_1_16 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2eae8839cfabb8bb65d1556cfd744f4e2d198bf910067ebabababa29db9f51baad772d65db2eaea55d4aba95749b93ac92e254b9612c47d710ca15d5d5df675d5d26d773ceebb802ebbb4eeaea95752e36baeabaeaeb25d5d5d5d5d5d5d26c47dc6ac63f5dd5b4ba95771bb2ec92aea55d4bb4ebabb8952a5d9e4dd44ba25d166dc42abd37513ad55d12b3aeae8975d9cfb8baeaba5382ff6b2ed4d74fabaea7db1f452cebababa25dc5d155c5dda7b5856b5ad6),(143,0xbaba23eaeaee73baaee2ec5ad0baba23eaeaebaaeaec5a2d1025d12e8847d5d17d67d17d6731ac47d5d5dc5dc5db2ea4c4babb5312e8aa9b3ae89e9c425d2a75d12ee62e96df047dbd3674e746eabccc5bfd3db1d5d71ddaeae8a39cfa23ee2ee2eed388fb6b5ac23ebaba89745d59f455574425d89e2ede88fad58c7ed3b3a9cc6b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_16 : PaidLane paidTarget 7 1 (pr_6_1_16.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_16 ph_6_1_16 (by decide +kernel)

def pr_6_1_17 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(119,0x11e9fd30f4be807a5226fa88194abe3fa54af881943bd438655417870caabcf09195539e5a3bb0c368abe1312d26625d154b93dc863670ca2a9407dde65154ab3fb8363274c368bda61b455f2986d149c8f74e3)])
def ph_6_1_17 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xae7f22f3adf35be6f6b639cdbfd6d6c9bc6743fda611cb9c3df4f751dd4423b2dc108e11f59c0026e11d0de11d0deeb43feb4b9eda3ddd1a3b1fda7fa3eb79eddc01236579784d1b4d1d1a3bb70f7d30440da54b472d18b466029a117fa27072283474b0f68981483549062006d038cc342adad5dce7ad5dadbdadbd5d85dcb15b1f3ff11b58975757449b7bd4e75dbd5d45b8976a9eb57446f5abb5b7a256ff7b7abb75dbd5dbdf67d1debcfcdef9d6ff7b5b7b5a2109d9c4ba256712e8a59ef574593ad),(97,0x182f66c08e1262aa252c774b89a2292fde92d1eac46339c6e976d30fc261c697692e8663eac473a1a3925a263eac46311a22311a4c4799e1356c361b0e2754951523d3fe239b5743a1d0e751c451454a952a54a9ab8d5bdbd)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_17 : PaidLane paidTarget 7 1 (pr_6_1_17.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_17 ph_6_1_17 (by decide +kernel)

def pr_6_1_18 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(129,0xaa96a7f98caa95378ddd0651544e8bfbb0ca2a9617f759955e39507dd461b455f519d69232aeaa1432894e1932aaf4b03ee132877a9417f7619d69c300f4e4ab3683061b5161832d4e18566c78c3de883065122fafa0ca2a89e8f74c3)])
def ph_6_1_18 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x74ea885cefab8c7bc71c5e703fe00193f63e75e52d4bf296a5a9773d2c0df1ed58c7b92f192e4b39c97ec9ab5adeb71ef44d939ad682fad54b64c2db1c7126d4e2a64a786a7deea677879352992d131f57a3199145149b85ef5ef98f206f8f456a28f9f23eeac48a233ffc3ffe5131f842154d14411c7c1ef23ef7a0c69ead045145146f6e8a225fcdefddec4dd146f405d598d179a26346c630eac555a2f3451f18d10eac4633228a35ae),(70,0x444fb7451123dcfa58d68a2a29d8468d4d1d2c6bc1e0f4bb6966347cf56231991451ad7635616f7ababd3c37aa82a802850a206bff0af5848488b059b7155)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_18 : PaidLane paidTarget 7 1 (pr_6_1_18.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_18 ph_6_1_18 (by decide +kernel)

def pr_6_1_19 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(131,0x5154aabfba8ca2a95bbee1328abc72cafee49557a5aefb88cf3d154a5df724a253953771d0da2af83655d478ca8ba94a7b98ca2a9497f706c64e986d57ca61b5593fb8cb52744ba44c6b4918569530da8f194dbd4246557372c6f74c3)])
def ph_6_1_19 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xf9789fcb98c4663ead101188cc7a5491118cc0230118ab6b7c877ad46b6f7cf9f319eebdc56c46d666f812288f3a22f3e7cf9f3e45ead4646f5b7be7cde8842ee712227db8af452cfe164eb51c1697ef21df3559b9b023b42288b4b47adf6eedda956eedddbb842da1b989115510b4b4d10ee9621d46eab16968a23ce89bb376a51bb3766ecdddafde24dddd891451a989112bc8bc8bc88b112220f7d31094a5e7e2173bd1baad1445077d2e87435591),(120,0x60de7a5ab060a9222040e1ab8ff0f9de7533e869b4a00988328cc25534576a62c5e64de2a64a71533b938aa779de6f32bcaf98f3a9eb7acd05cc400f6cf7af7c9dbde75be7cf9bdada5bf5ff887adb1b99bfcd6e7bc8a4d79ce789325bc9621d26f3710e93f97f55f63139e7ab133a7010ff2f13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_19 : PaidLane paidTarget 7 1 (pr_6_1_19.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_19 ph_6_1_19 (by decide +kernel)

def pr_6_1_20 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(127,0xacd88986e5c7f4cba721a983277a8fe94cbc82065122f0c19455bd7d8635a60c36a274aadeaf7c4651544fee32877a868ccbabd2b1dd465154babfbb8c368abefd2aaf4b83ee232aaf4a3df7719557a5eefbb8c34ab27a9f7443)])
def ph_6_1_20 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x3174082abc7179a38ba05890c8789364da926fce81087e2ae2ae952a294b09717f77cf896ffe2f3c71f381fbfb9d8f638e24de24d936a5d7fe77d123b0e05b5bc0f98edf5a8d6e543978ad81625a5a93ffbcda11a293849c6578e38e2a6ceea71529614c2539a28a2a36948aa4888126023ead145e60063ad45126d4a64d5a9c1a99d4aa5146a64da94a94c94c94e0d4cea55315e64d86c59625e5ba553aa9ca952ecfc2444fb7bd12b3de8b2b),(55,0x1fdbfba0fdfddf3bfb7f68bfb12ee9cadf7b9377f717afef100ad2d8ad10feb52b604fef1079805696c09fde2015b5b9726043c5e6a)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_20 : PaidLane paidTarget 7 1 (pr_6_1_20.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_20 ph_6_1_20 (by decide +kernel)

def pr_6_1_21 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(128,0x12cab27f3194554dffdc6555e89fd2651577bfe0d9567af0ff8e94550dffdc65b97d02f9c9e7a4c194e72af1caefd2d3620665d291ad390da2af80caabd2f4f7098d69c86d157c06555e95a7ba8caabd2af7dd265a69558f7483)])
def ph_6_1_21 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x3a9361c6de35fc2c06d2a5896adbc81e5a23014c2d6d1300f47740f13c679d03a07dd7e97baf40fadd790f1302886a9638e9620b040e3d88b6c5f36c25f78b9de5351daaff3882755e64ebc03c19dd4c208db0bfbf583fbf7bd05a95a21f887e8e13877fc1004fef10798038b458e353c715282ea64a64a71533aa5d54bbab157401756fef1798039fd8b1c4878a99356a486a6754baa9c7121e2a4ceea64a64a486a67614c3aa907f7eadad82d48ad),(48,0x8fba8eea3e1ff6e084758ff59fc390fff0e86fc9a223094250911756214d7f0d47b8a0c59228aa2c54514519d4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_21 : PaidLane paidTarget 7 1 (pr_6_1_21.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_21 ph_6_1_21 (by decide +kernel)

def pr_6_1_22 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(109,0x519e2c6659458caf3fe3fa524fc4e94e3f8b19513f50b18c93302e9832a2e65148f864caaacf0e995599e1131929b2a366559e30656cf53bdf5194555dffcc65129e77ff1d28778d19467ac9cb7493)])
def ph_6_1_22 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x236beedad42f332a5c90ce29911ca2ca2c511a28a9444653c579dc57f511e08f1c62cb1c7866aa71533bebc32787b3c9e2597ac82e250a22e17094bada2243285210b0c29982f81785c2eb7956a856170a9713d7d65ea142a5275999ad6f5b4f50a973312eb7ada637eb8de361529cd1b0a142869bd55544083354b11baaf359a0b0bd6f100385cccacda4526bce93c49f6df2bf97c9d589edbf58c4e79e275626db7f64f93ff6cee5f6793),(151,0xd45c658e3c33553887af0e7627c3c71c5abc71c71538825c676d8a58b924b802e9718b8e329626aa54c8e073a96318b8a5949290dcb529891a54833838b16528a73a99aa9529519dcc4b20d9250dc4abed292972e5cb0ca14cb950352e6254aa9fe52986868686e2fbcc817c54ff2ad554ff037328686c92e25273035abcc)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_22 : PaidLane paidTarget 7 1 (pr_6_1_22.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_22 ph_6_1_22 (by decide +kernel)

def pr_6_1_23 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(91,0xf4fe95bf48189bd34632fa44ca5f4e193ffa40cc5f4f19ebf4899ebd38665a54c3dd3c645d2664ef51632d4a18fbb9e3c6542fe3fa50af8919573f1632b97c68ca1deaf4b74e3)])
def ph_6_1_23 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x195479614b0a492e71df12a552b0a697194b1c71abbe38ab1c41538a94b6a9727418b2462a2a45e68a2954c59d44a971417fea59492e1d7f5645530972a5852c2912c71ff6177c55882a6a61a4ffb9dc9b6c5cf445ca952a2458abece6bed18dca8e551c33b0a626a2e4b5802e9751716ae589aa9091c0e76d8c5c52ca49486e5a94c48d2a419c1c56ae514e66aa4348cee1911c56ae516288f4a5111fa88e752623),(98,0x9228c97a85cec2e5ac817cd29ca94cc6b5728b14e7a531aa381ced95fd4b29254635cb454e551e5852c29245126c9b26fca52677de925c817c4aa72a5331b16528b14e68a98d51c0e19d852abfa96524a8c6b968a9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_23 : PaidLane paidTarget 7 1 (pr_6_1_23.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_23 ph_6_1_23 (by decide +kernel)

def pr_6_1_24 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(97,0xa2a88ff8cc64e99515328cf1e328aa33fd663253679e831b3cf441532d4f18fb9b10d8c95332e21b2d4c18fb85e27423d38606fa4e997481987a60cb5f4a18dbeaaf4b7413)])
def ph_6_1_24 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x199baf0bcc0d948bde660cf31417bf7820fbd53867f4454a93be579522082befcafb46a68f9f3e51c9df7b12a5c0fd774b9897ca622266966691098b5df1c71c54e2a71529712e293a5c52a9721b26d4b897294d2a946acc5f6bece6bef14794a73b8d5cb334a7360470da936d94b30953ecd811e436e48a924a9096d70fa8b22b0b52c7786db13262c8a929a3bc36d25c3b98adb29645c569532dc2986d44),(167,0x35162b57a8a64dad6a5165a4441a4677d5c54ab6e07a172a54ae24a904fd11216d85218531dbbe38e38a9c56eea715254ae072ba4e571aaa758e3fdffac71d29c710d630b89bb58e2d3d638983412c65a5388835895f57483658db8577ccccc27375cbd86ca45ecbdb697b42f65ed3305f312ef8e77de7dd78bbe6ebe068686ca41b85ef46f9984e357999977c)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_24 : PaidLane paidTarget 7 1 (pr_6_1_24.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_24 ph_6_1_24 (by decide +kernel)

def pr_6_1_25 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(100,0xeb8b98c9d32ae82663274ca8b0e996a44c6b48984be9d30d49994417328ba7e1d328bc7e13a75a43655d4436545c44c368aa12328b3753fa4c64a99510d943bd447cb7463)])
def ph_6_1_25 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x13d4285f5f5b5b435eb5a0abef3d735bd6b7853462ff60a9648cfd3df9af5abeb56a937d3400f6f5d6b590f7ccb3eb2d0bbe53f52e10a96b2b5ac07be66b229cf42ef1eff25cfbc449e2b50b85eb457eefa2a42f5653f0400f1385ab5ea55b3fd6c58f67e0eadc113359a0a8dd57eb9ad642f5bc400f6c8b15b51bbbe45c449c72c442db0a442458b162c58b151451462c5470c9f11cc75162b57a8a6d228a3a467526e),(192,0x25ad6b6b5ad624f02e1293d24fb49cfb4448614d68eef99ad6b5bc8cfe33fd6a7ddcdd278893c49930b89eb5ad6a1614ab6bc4d11095e264ae90c29ad6a170bd686efadeb756ac4e169ad30de270b89b6bb6eb4173d7309cd6e16964b2589c6dd68293ea5496d74b2592c9acf5f5c46eabccc174f7abfff67f0bf4fed9ebea801dddeb7ad05d6d3de57b3fd6de753d6f5b5a7b21289ada007ad0ba0b99ebebebade05d05ab56d6),(20,0xd6b5a0beb99ad6b5bcab542c216d6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_25 : PaidLane paidTarget 7 1 (pr_6_1_25.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_25 ph_6_1_25 (by decide +kernel)

def pr_6_1_26 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(116,0xcb2ae6fefd2882a6515607fe0d95678d195a7a9cff11945501ff98ca2aff7fc465155fbfee328ab7dff1d10f4c99569e31f7a8e995171632ab7aecff298c9f32a29b28aab3fc5b1931b2a2e651566796e91b)])
def ph_6_1_26 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x227a04c6e278dfbb89fafbf95c49917abadb0b9364d936a531bdaff8dfbbf7aa9f162c58ada8cbdf22e08e2c52643ff65ccb118da43748848b162c58b162c58b145ef15145146294e2a398af64f88e487f144715ab44466446238ba908e528b2d22888c4053c11e2bcefa88c925b703b3dc9249e195245b52fce8884b6c53a0efd6e1feb4c69ef8e38e3890be2a71538a9249c0e4fbb271f6cf26a71e1e38f0f1306212e1c8358a91013c319faf0f6793),(192,0x3335a017160b42ab6b6b56b0ad99ad600be1b52c90aa882d6b48ae8afddcaeb12175209fa90ab9141a0d141a0d4a2a4d15762d5e3898258c9488353b681a2d341a260574c4056c0738ad5c53260945929106a76ced1b4d060881815d31015b3b12a5cb3eb2c4a22e4f895d4989529d2e62293d7b9cf493d42e4b9f6934c6c6693ccc5f717229cd7de670bfbd8cfbcc4c6e772170b2b8c4f9efa),(10,0x5578e25b8858b75a)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_26 : PaidLane paidTarget 7 1 (pr_6_1_26.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_26 ph_6_1_26 (by decide +kernel)

def pr_6_1_27 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(131,0x145531ff2995678d195a7abcff119455a1ff90ca2a90ffdc61a9632882a61b94328aba3fe0d969a55b9fe899698328aaa3fea328ab83ff1d28aa83ff1d28abc7ff8e945563ffd461b45591ff7e9455a3ffc74a2a91ffe2328cf5cdcb7403)])
def ph_6_1_27 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xd4ff19c484a6a7e2cccccc63b8b0582ab6b5ad6b0ac22ad9fea7e204c5fce33826666671df25a5628554416b5a58826d933e355e38e3884ed8b71aaf10c425a508276d6ba369a20881b4ae9880ad811aadaba1850c24654209db391baae86a91954a8743102070dd23755e212d28311006c57932aa9f8b11fba33bcd11baae86aa1aa465543102070d723755e21fec25a508035c8dd578eb1c4226e),(84,0xccd6b205f25a96485df544196d6b48e79ac07bab5162e3e49d71cd1a1d0d543a1d0d14d4eb91a1aa4654209db5a9ce2b5714c9b528b24441a9db40c5822a6f7d4fde753)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_27 : PaidLane paidTarget 7 1 (pr_6_1_27.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_27 ph_6_1_27 (by decide +kernel)

def pr_6_1_28 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(129,0x5124f858ca289f0f1943bc70ca33d8fc246519cc7f5f099455d1ffb8c372fa5155c7fc46515547fee32acf1232b4f505fec328ab23ff6186d157e7f9f4a2a88ffd86515787fe3a79e8824650ef1a328cf52dfc46515587fee3288c7cb74d3)])
def ph_6_1_28 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x11a749dd3df7881f0e0855a654acb4ae9881d271569952a6d48acaa8841a749d9ac87be7ad99791689558c361e30d86c345a692aac6c3726b2a1043a4ae9efbc5a3f0e0963c726d28410e906356c3c359508221d120c93bb777baeeec36522f6eef28cec7963368468b49c4424e3c6f0b2b0b89eb868b04489a44d169a28cb5246488841a2b676b599ad40b9bffe6b556adad975ab5ad6),(88,0x31304887221869488128a0707333830960e5830d54d48832cef1b9b48a4f5efe3745268e363389e07d6313e7bcdbf03c4c1ebf7772f8e3ac71917c71c66ee0059fe26ef77b3c9e357992d4b25820)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_28 : PaidLane paidTarget 7 1 (pr_6_1_28.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_28 ph_6_1_28 (by decide +kernel)

def pr_6_1_29 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(114,0x14678fe9969fd12cbb70fe943bc50ca33c68cb4d4a4cb4a1917a26dc39289a7e14328aa7e13a65962f0b194453f0f194593f091817ce4a20bfc274a249f868ca289f848ca209f870ca2f1f84e9567adea5ba1d)])
def ph_6_1_29 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x18e2b770f659fe26ee4fc2a7ea9f4f1c71c7177be21d3b3eb808b4b7286e290948b02bd2e28ac4230a42922c342e97458b862c71c71c6def8e38d9dc002d6b0a4290a488689b26c44df84e13936958163a988224020d29a8ecf31484a12aa80ad6abd3148310969555e21888056b86b2a61830c41120809195557430a1882ce1185214aa80b5a26fa629789c7defadd5617d1364da926d1de),(41,0x73c71e1e2113e18d78e25b8858b46b441d1a20574671fe6d22887dd10f7d349bb1c758e3ef7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_29 : PaidLane paidTarget 7 1 (pr_6_1_29.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_29 ph_6_1_29 (by decide +kernel)

def pr_6_1_30 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(113,0x47d2cf85f4a2fbfc3c661f433e17d08f4fe987a7f403ea392a57c40cae5f1032a97c7f4a1de274a33c68c4b2d3848ca25bfc3c61b537f868c03eaa7c2932c8a7c2862590cfc2865155fe113288aff09d28cf97fd4b7483)])
def ph_6_1_30 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x6b33759b0234d68aa6a963bc34d23e64b7269473a1d0f54372694734706a0726b48341a81c9a57962345111e9111e5411a698bfeb1e1e38f0d588270d35b3451451051451044537603808f501f4a80f2c76de2080ea8af262509147cbcea7e511128891f325c2e1788d78e38e3886362d446b4414514411dd44e63586ebd54142859051055454866730d0620ae1cb1102b87933980ffe38e353c4226e),(30,0x666bb36047ac7130620ae1cb1c441c3f50c988aa6a963bc3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_30 : PaidLane paidTarget 7 1 (pr_6_1_30.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_30 ph_6_1_30 (by decide +kernel)

def pr_6_1_31 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(103,0x65de7e391f749d12dcf1c32d352132f57c40cac5fc50ca45fc70ccb4a1897171432817f1c332c57c70ca79fc70cab9fc68ca37fe24625d2f8e195b3f8e194b3f8d1897678d195cffc44c36897954b7403)])
def ph_6_1_31 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x31069db15232a950e8620d5ab9d5954986c31044958e38e38e3d585b189a28a20a28f561bb8e6bdb060a9638d4c4023638e38e388005ad6560c15247075310680310d0d60a96243100958e0c152c7110626e1c4d145105144003771dd44c0a920d0620d020221a1ac15241a0c41676e907dd0777771efbbba19ae80da07508fcbf2c47a549111a22044a7eb6a23163a69eb60d344),(40,0x1158efe915a469cd7dafb8d46372bb2a8d312147460e8d1441d94aa34be3daed3c716af1)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_31 : PaidLane paidTarget 7 1 (pr_6_1_31.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_31 ph_6_1_31 (by decide +kernel)

def pr_6_1_32 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(89,0x317d3c60ffe93a3640cbdd2263afd24665a78c35fa70cfde2e909dffa48cd5fa70c5dd3663af4f18abf4b199ffa68cbdf3fa1be748193ba48c35f51e3283ff8d195eff954b7423)])
def ph_6_1_32 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x56b62d08dd2a58eeff8804acc7366fa54b1ff788054d4715ffbc9846c6aa48c688146063d629592cb591baaf33cee20317fa7b64a58eef4ac719638e3880005ad6d64400da54b468882c1a34874a963fef1100d7886e86b40f98e777986dc34a6f76c405775de6f3f5ba03a54b1ff788054c362b8af27a563fee58ffbc7100000d71572a3635524634411a3586c0ec06d2a588d7f104561a193),(82,0x331b1b1b291ce5a8d1046a8e069611094a1228f91afab10b435a07116d8baad1287b621294215ac27735bf4c4294b29c476f4a8979638e20112e211e695896cb1c4b710)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_32 : PaidLane paidTarget 7 1 (pr_6_1_32.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_32 ph_6_1_32 (by decide +kernel)

def pr_6_1_33 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(85,0x32e9fd30fe9833b7a50c43fa60c83fa70cb5f4d1807f4f19fbf4e18fbf4b197bf49193bf48183bf4e19dbf4a185bf4a199bf4c194be93a26fd22646fd24606fd3c612fd154b7433)])
def ph_6_1_33 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x252d608321d0e85d2d2a454a8811d0b8da74a52d15101b70b9d0e69b4a966004042094247cfebc5158b4aa37cb1c44188ad6c230942451fd78804a369524511028c04a11545f4b8922b1085290b5e49b26c44d89de16b25296865f041ec9408f2334a9151972a20f0f24715d23292fb9697da220451b38a95d64a52cd691baaf3305c41d9ffa7ea3c94b2bbb),(70,0x4a1152522b166aa599a20811c69522a54406da39c2d09422a9a9c310852909422a4a4562118429485a4d10ef0dc2cd969d2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_33 : PaidLane paidTarget 7 1 (pr_6_1_33.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_33 ph_6_1_33 (by decide +kernel)

def pr_6_1_34 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(92,0x20f49d1b7e9432ad27445f4b8918ebe2a625daf8d18fba68c2b353912c2f1a32d49d0afe7e2265a9e32ad2263650c37cf1332d4918573bc78c64f186be2a606fd154b7463)])
def ph_6_1_34 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2a577410a6e5419a35bb346bd0f9b0359a1266ed4a37635a37559bb3766ec6b44dda37ec6be0fd1721a0e755798577758bcadf284cce776ac51cc6bcaaf332ee7b983ff2bb3066e04375f75ef5bde80e5ca0540f7bdf5583baea778bbbcea77a59ff7be36e8e69b8208cef5c80389754cd962b3256ffb00ff68dd56c1fffb0bbd4c112cabfbaa6ffef26e2aeff6e2a54032a265cb0e54ff7feffdffbff7fee4ee00000055c55dfedc019b9b294b59a20f66c08dd0e),(117,0x3751dd441dddd0040446974446b051451092f77777515002235828a288497ba8eeeeeea31f707777545f777410a78e38e38e3a77000000b5ad6b580083a20e3ba8846ec6ea34bc2946a519cd7da36bed478a3ca53c2a3f7ff691e23d67fba0543751051b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_34 : PaidLane paidTarget 7 1 (pr_6_1_34.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_34 ph_6_1_34 (by decide +kernel)

def pr_6_1_35 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(91,0xfba64c2bf5e6c5f4b538675a68c4ba78c6b49d057d28655a4e91bd22615a74c3534665c54cb4f78a18566c5e3fa5a9c30af778f19dbd3865a9633ad34635a5954b74c3)])
def ph_6_1_35 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xc540188d78e38e2125db1278e38e8be355e38b5df10044bb72be0cdddde3880638e29f7c6abc71abbe2008976e57c19bbbbc71c710710a9805bc6adc71c71c71417000000b16dad6b0067bdeb5bc1ac964dd0583f48efee23b57f8cd00897473625cd023b41bb0037712e8d566ecdd9bb897044bbf79d3747751077776b5c0db4dddd4ddb006ea20eeeed6b81a34764dd20fba0eeeee87052e114dd8ad74743a20eed6ba02777f4),(95,0xa00f3e57d82befca353f3e7ca28e7bc62fba8b67e91e23d67f98e399e03416da3083e607ccd0e0a5c5a2d18e07c0f81f12fbaeffad7fc0fd775b7820de676b4cfcb6fd0f8adbf77c00081164c46bc71c71092ed893)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_35 : PaidLane paidTarget 7 1 (pr_6_1_35.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_35 ph_6_1_35 (by decide +kernel)

def pr_6_1_36 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(91,0x25d3c635a68c64f18569130d49d02e9032774d19515329ce670d18c9e32b67c2a60efc8196a68cb52e97d1b7a7f4e5f49196fee94997ce4b4ad28606f34aa5ba1d)])
def ph_6_1_36 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x79d4c0226ef7b58c4e1656260853d6353c71c7100a9c4dcec9eb58e3ad10b80000044ddad44dc01ae1e078995db78244d226973b9b8aeb4e2a5401112148614d6b1c75a2170000002aed6b03b803771f35befde6dbfb167ea7b0003ef54fc4cf06b256836ddf1fbcdbe675b7832dd4e2a688a00a3783e51a9f944d6adf63ee99cdfc3d6befbd2381bccdc1f63bbedf7a477f7e1d99fa9ec0008cbfbd53f3ade0d64ad),(73,0x7607d3b1afbad7fc0f42ee041bdcdd13b9dcddb6fd62e85928083a9134744f5c3744ca802220ea5cee69ac71cfba3755e38eddf10c44b89f2bb966f36fd6353c71c71)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_36 : PaidLane paidTarget 7 1 (pr_6_1_36.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_36 ph_6_1_36 (by decide +kernel)

def pr_6_1_37 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(108,0x3254ca8a994557be1328ab2713ba8c6b4d186d1044ca26debc3eec31ad3463640c36a2a65459578ee2310f49d1f74f19f3f5670e18c9e30d49d28e7c2a625d2c635d0ee1232da33d4b74c3)])
def ph_6_1_37 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x18724fc040217d6e1084bef0379ad7440ba661fbffdfee2119e753f22f37a28e7139a9d7de2108c3ffdd13f1095d5884e44fdd67d65a4b822eef5cd4973b9c5c8a735f7a5f799c2fef633edd88931ad03f07e9300e4f740e35e3a1add0bd69d0b2ae80e8899ed2e7734d40780f01e03c07c5e75380f01e16ef7b5a80f01f5a7bbc0780fad40780f0b76b521fbbcebfbcda722df76b7a3777723d6fb984d277371b8cc6d22e2a4a456934d62e859570791d134),(121,0x458ada8d03ec3c5b0e8dbbec3e5883976d39748848b162c58b162a28a28c58a8d870a7b0e88d87b77c58b15ab4629914448d8746752b51d61c461222ee7158713b38859310bab126808043b1ee2621d1756247c884a79d4fc8bca31ed140e2175625e7e210941ec481e3d885d3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_37 : PaidLane paidTarget 7 1 (pr_6_1_37.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_37 ph_6_1_37 (by decide +kernel)

def pr_6_1_38 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(116,0xa65e41a32891784e9455bd7d461b455b9fec8d69c30da8a9955bd5ec9ddc665d20675a4e8974f18d751632b57c40cab7fe306545c68cab39058ca2d3848ca28bfc2465136e16328ac7f5f1194552dc4f74a3)])
def ph_6_1_38 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x783de4daa46a26d749b26e47b3c9cec8fd54f1222aeff6ef48ac49e333ac3d8711dbec3c25715b1097f799ce4641ed6f4681e247ade72e134ad397108c24455dfedde2010245624b8ff3356889169d6b8461228f56213a93f11848a221095d5884ea4fcab31575b5b61d81f61c476fa4fd0cdf5a89e5f966451ad4455a95a85588c2444c0fa21efa6213a69c461222107a22108c1efa6282feef1b9ab51ade07f8dd1122926f19d8ec3d8cd61eb455b115b1e374),(82,0x148de621294257bff8839f67931557e79a2283b8846b7ff14edf679310a464d936210944d8bdb3c9c47f0fa3455bfe8dc3b8770fa5d64952fd7934a96f6f7c1fef45b0f15e7ebd5df67f3ef2c9fe4fd3be)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_38 : PaidLane paidTarget 7 1 (pr_6_1_38.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_38 ph_6_1_38 (by decide +kernel)

def pr_6_1_39 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(145,0x32f9c96b1b1031b2e26631b178fe8dbb954ae1318d2ab1dd2631a55a38f792635157c263555e97bbc131a8aa56ef28c6cb2a971be6996b1b17d1a2f4552d778fa35154a23f84635154a5de518d4552e778465a9630acd8a99974fe86d1564f7463)])
def ph_6_1_39 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x76dec31bef7cf9d0fdcdee6f11a7f9ee0744828ed88127bd23f9d0fdcde7dfdcdfe73dc0edefff6c27a343f45d683bd0508248ed8813bb50ffddf50ff121e08979894f899dd7faf7f2bdf8850fe3b47df10f2f7f29f60fe1be221e3eff27f3be29fdefedb6bd9cde909091db102b2cbe7a232d9222184f35ae6f48412476c40ab6f7dead2079bd5a877bdadce78cafde1ef623dedef83ef6f70ee646f479ef6f576f7b7a34eeefbd70e211842164ef7c2119e62f22f37a28e7164f2b),(97,0x5aefbff41cc3fed707f3283d07bd907ca9fb9fe1ddd07f77e83e38b8225e6253e266b38af7f373fc431be3b4b5e83d07a0f7a61fdfffe8ffa0f41fddf3766ecdd8225e6183eb38c88637f6d0730fe83deb43ef6f44b287deded93fb6f618df7b7be0fdee2e83987f41ef6a1f7b7a25e43ef6f741f)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_39 : PaidLane paidTarget 7 1 (pr_6_1_39.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_39 ph_6_1_39 (by decide +kernel)

def pr_6_1_40 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(146,0x5ac6c7f4cbe7c5b909d7988d79f107e4216f64e468bd157c92d62a942dd11a8aa93c3708c62b2a97d91a8aa161bef78918aa5b1ecdf08c62a96c7d37c232d62a97d11a882c37d1e518d4552c8fe098c6954abde1d1a8aa526f8746a2a967bc93)])
def ph_6_1_40 : List Nat := Free.huffFrames ph_len ph_syms [(172,0xb8783c8f448ed101b82c8f00555c3c8a8ffc11e0aab8423f1791c0dc2e1e00aab80388f36fb6b6b7e7f3587fcc29b040cf7e48eaae0a37f07ebfaab9c3d11e0ea3ef9f82cfef9cfe91f82df5efafb02c160b03e7f2ae0b187e0dff3fcab82ec0b0582c3a1faafe8f86ffd0f0706f837c58941fc58a91f8bd188c54aacd6657c3fbbf3dc42b342b1111db6f5967eadf78bc58d6691e42ab32be1d0ac22cd22223b71fdfc59e7b23f7fe32acd3222184)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_40 : PaidLane paidTarget 7 1 (pr_6_1_40.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_40 ph_6_1_40 (by decide +kernel)

def pr_6_1_41 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(132,0x67de2a6302fd5e95c865ad1031a8abd3dc4635155a7b88cb5a3fa315c78c6cb8a18d455f618d557ac77718d455c1f7618d45515fdcc675b448c603e386355d068c6a8b0d196b470c62b2ad1dc26351553bee532d62a8586e1d)])
def ph_6_1_41 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2c3c04fff3dce7f5bf3f98022067bf67badf9fcc29b00440cf715fcfe7f3f9ba3fe7f3a6fe7f3f288a533dfbe7f3f9853600808ded46fef28df17e6b69bf3e7ce2c03bd886fffe7f369fff9fcfcf917aeb52fbdf85ec5e2fcf9815d725f7b17cfe7f3f9f999ffb37f9bac575c97ded46fe10a6b43ffc5802cff840bbd8be7f3f9fcfe75bf30f7cf0dfef9fcfe7f3f9fcfe768ff9fcfe625cc3c3e66afdef166ae0dfdfef3573479ab9abd68537e4d5fc99fef337b05efef5fc528f041147923f61e08ff9d6fcc211fd0fed357),(87,0x7873f48e083e7e7f39af17e7cf985311e888aa755d4a9534dcd6a54b7b8bf3f9d6fcfe61e8f7fdf3f9fcc029b004406f715fcfe7f30a6c011013bdfbe7f3adad0f2cfdf3f9fcfe7f3f9ba3fe7f3f9fcc4b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_41 : PaidLane paidTarget 7 1 (pr_6_1_41.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_41 ph_6_1_41 (by decide +kernel)

def pr_6_1_42 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(121,0xb73fa16f62b8be8c1be2c633ef10d8d971132d49d18ae2f1c8d2bf8d18c5ffc44c615fc58c5ffd2662afb5460cb5b57907c351dfe10d96b136e1896b129ff5f446a2ab8ff9f46a2afcff3e96b156e7f825ad57a50dc63)])
def ph_6_1_42 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x18b808f44445303e009ac01210123b620b7df3adf9dc3d213c91db105a0a47e3ff48ff3557303eada6e6bf99c3c501102f7907cfce9b9afcc97e71701028816ab836af61fd3735d87f61f89748f081440bde48fffcfce9b9afc8bcffffa42090491db102d57f47f90507d22136df6b923fde7cdabf9f9d3735f9c5a426aba476c47ce6bf767fc478781f87b87fe1c123b61c3ff0e091db009b7f0fbf78209fbfdf39afe7b0ff9a98f4445),(42,0x1f79c3f48ff3f0ec8f0b57dfff48e91fe606e6f03eadf9cd7f3787fa02222c7ef3e41f3f3f9cd7e7cf9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_42 : PaidLane paidTarget 7 1 (pr_6_1_42.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_42 ph_6_1_42 (by decide +kernel)

def pr_6_1_43 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(136,0x34436365c54c6a8998c557be6318aa3bff98c62ab6fe5746c634abe431aaf4ac7b1e1d1a8aa5d1fc3a35157b7f7518d455adfdc4635154b7f7098d455cdfdd26354cfc21b2d2df183077da97d2d4bb472372fc68cb5bf78c4cbb15954a1b91)])
def ph_6_1_43 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xb2dcc79682cb631f63d7800044017f8859c2cc2b7c01081105b09529ebc160b52d8f520b532aea63232cdf27ff966f88ca09110c27bebff8d4dcd7e551e28410a3d39ff8c14df9f79c8f5b73fe1ef387ffe6b69b9afc8bce2c74428ed14437f357357ada6fb3ff9179308cdec5dec46ef88ddff237ff56d3735fcd11e8248412476c408def7bde847a2ce2bf31ffdfbcdbf9ca3e01f1fbcdb147c181f35bf39afce2e02223cbf7bdc8ff0ee1fa47037),(100,0x5ce3d282d282d482d482d4e2560e0b187e02f14e25cc60e38f05e02fca6222672af334884c4b98c1fb1e0bc05f94c4655310cabc291080b4a0b6ac160bb02d482c123f05cabe02f0b6c5a0b2d2c79682cb531fe1fc447be185b62d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_43 : PaidLane paidTarget 7 1 (pr_6_1_43.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_43 ph_6_1_43 (by decide +kernel)

def pr_6_1_44 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(111,0x6efd3263454c615f8918d571a31a37c436315c43631b1631b2e3c635464c6d5f1031a2e28630af8e18caff904e8c453e12318bb70c18c4db850c62c5e16318b4ffaf8e8c5551ff618c55cdcb63c83)])
def ph_6_1_44 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x34b82d83b4bc02ed51f82ca3f05f80021020b52d675705b0705e00442444ce12c5aeae5ac1cb7002232824443080bb3560b05834d8382c1768982c160beac0b423fe6ff6b58160b058001682dd5cb6d4dfd83bab82d71e91f96bab80737f9cfe91f82c1760582c160b058202d1d5c165a0b059682c111d5c1760582c16f8f05874cb723dac0b0582ef1f60582db1e0005a0b60e5b660e0b60fb8f26fec1cb583807e7f95780582c1760582c16112af0c1c160b2d059682c232b07),(101,0x2d2d05c13df5e5a5a0b3c7aebf0b4b402b3fc2ebe2d6b58160bac780000016d9d5c16c1c160111fd926c1c16cdfea3f092e016eaf111fd926c1c16cdfea3f092c2016eaf011fd983d983b0705813ddde47ec1c71e51f80973305b0799c047f660ec1d8382ff1eeef23f60fd8f28fc04b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_44 : PaidLane paidTarget 7 1 (pr_6_1_44.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_44 ph_6_1_44 (by decide +kernel)

def pr_6_1_45 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(129,0x2d49d18acd8fe99748196a4e9d69431ad3fa37ef44148d44dbd7cfa3555e95da631b455f246a2a942dc7992d62af90c6aabd2ba4c6a2ad1dd86351542cfbca31a8aa531fcc32d4e19d69c312e93a35b154b63c23)])
def ph_6_1_45 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xbc5b16b416e660b22d16b4084555de96b25849f9ceffb7c4fb16e473bc1da5c627a54b998aef84b9612c429614884a27c478dae089e5776184f5dbed6bb7e13e3d106f0e7f17de4b4de2eede9091db091116edf76f31ddbed4dddbd105ded46f84f31ffa3c5e2ed8ba6eede9da2ed7fbf32232c244430911f82c23f05e02c22c5b1167d782c160b0582965b8fafa6fe0b0582d09f621ff0582e71e0b041b96e137f0582c160b0581ebc00b7d59ffc3f),(39,0x7ada1f049fbbef7a89f1e4f1696beea4748f11f47fc408a96babbc48aef42d7cc2dcc2dc)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_45 : PaidLane paidTarget 7 1 (pr_6_1_45.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_45 ph_6_1_45 (by decide +kernel)

def pr_6_1_46 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(160,0xd45563ba0c6a2ad1f5be618d4552e4fe118d4552a4fe098d96552cb7c131a8aa589fc631a8aa509fc232d6362fa365c4e8d17a2a95fbcfd192caa57318c96948d455285f8fe646a2a95c7f0e8cebe3c635154b63f92635af8d18ce72a95d8635af2a942efbcc96954ae3cd3)])
def ph_6_1_46 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xed45a2ecffc40ef1d81d841476c4091667fe0ef484848ed8810493c38bfe53f0df0fae193fefaf191e30defaf86f8ed087d79278053f9df114fef60ee67bbbbbbba5af1ba9ba910d2f09bad2e9085776148499cbbca954848d1a444476acecb2eb316feb3c059c424434bc22cecb2eb316feb3c059c46559a444309bab2eb3dd0567ba5afe1d669ba8b32ab2eb32a0accaf8759a22cc1c5eeeeace333333189fecd0f9c4f227da2d6b5ac5b6),(70,0x3d5fd5fd5e9bf57f5744cf715fab98fd5fd5fd5e9bf5744177b51bbfbf92dc46584888613de73ff737b9bc469fe7b81d841476c40ad2dfe5bfe293c2671338997c9978808)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_46 : PaidLane paidTarget 7 1 (pr_6_1_46.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_46 ph_6_1_46 (by decide +kernel)

def pr_6_1_47 := paidRows 2 [] (Free.huffFrames ps_len ps_syms [(18,0x55767bd9394131a8aa529fc23)])
def ph_6_1_47 : List Nat := Free.huffFrames ph_len ph_syms [(31,0x625c4c6d2e36a91ab1b91fb27b391faa9fe7ff911960b5222184)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_1_47 : PaidLane paidTarget 7 1 (pr_6_1_47.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_0 p_5_1 pr_6_1_47 ph_6_1_47 (by decide +kernel)

theorem p_6_1 : PaidLane paidTarget 7 1 ((pr_6_1_0.map Prod.fst) ++ (pr_6_1_1.map Prod.fst) ++ (pr_6_1_2.map Prod.fst) ++ (pr_6_1_3.map Prod.fst) ++ (pr_6_1_4.map Prod.fst) ++ (pr_6_1_5.map Prod.fst) ++ (pr_6_1_6.map Prod.fst) ++ (pr_6_1_7.map Prod.fst) ++ (pr_6_1_8.map Prod.fst) ++ (pr_6_1_9.map Prod.fst) ++ (pr_6_1_10.map Prod.fst) ++ (pr_6_1_11.map Prod.fst) ++ (pr_6_1_12.map Prod.fst) ++ (pr_6_1_13.map Prod.fst) ++ (pr_6_1_14.map Prod.fst) ++ (pr_6_1_15.map Prod.fst) ++ (pr_6_1_16.map Prod.fst) ++ (pr_6_1_17.map Prod.fst) ++ (pr_6_1_18.map Prod.fst) ++ (pr_6_1_19.map Prod.fst) ++ (pr_6_1_20.map Prod.fst) ++ (pr_6_1_21.map Prod.fst) ++ (pr_6_1_22.map Prod.fst) ++ (pr_6_1_23.map Prod.fst) ++ (pr_6_1_24.map Prod.fst) ++ (pr_6_1_25.map Prod.fst) ++ (pr_6_1_26.map Prod.fst) ++ (pr_6_1_27.map Prod.fst) ++ (pr_6_1_28.map Prod.fst) ++ (pr_6_1_29.map Prod.fst) ++ (pr_6_1_30.map Prod.fst) ++ (pr_6_1_31.map Prod.fst) ++ (pr_6_1_32.map Prod.fst) ++ (pr_6_1_33.map Prod.fst) ++ (pr_6_1_34.map Prod.fst) ++ (pr_6_1_35.map Prod.fst) ++ (pr_6_1_36.map Prod.fst) ++ (pr_6_1_37.map Prod.fst) ++ (pr_6_1_38.map Prod.fst) ++ (pr_6_1_39.map Prod.fst) ++ (pr_6_1_40.map Prod.fst) ++ (pr_6_1_41.map Prod.fst) ++ (pr_6_1_42.map Prod.fst) ++ (pr_6_1_43.map Prod.fst) ++ (pr_6_1_44.map Prod.fst) ++ (pr_6_1_45.map Prod.fst) ++ (pr_6_1_46.map Prod.fst) ++ (pr_6_1_47.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append (PaidLane.append (PaidLane.append (PaidLane.append (PaidLane.append pc_6_1_0 (PaidLane.append pc_6_1_1 pc_6_1_2)) (PaidLane.append pc_6_1_3 (PaidLane.append pc_6_1_4 pc_6_1_5))) (PaidLane.append (PaidLane.append pc_6_1_6 (PaidLane.append pc_6_1_7 pc_6_1_8)) (PaidLane.append pc_6_1_9 (PaidLane.append pc_6_1_10 pc_6_1_11)))) (PaidLane.append (PaidLane.append (PaidLane.append pc_6_1_12 (PaidLane.append pc_6_1_13 pc_6_1_14)) (PaidLane.append pc_6_1_15 (PaidLane.append pc_6_1_16 pc_6_1_17))) (PaidLane.append (PaidLane.append pc_6_1_18 (PaidLane.append pc_6_1_19 pc_6_1_20)) (PaidLane.append pc_6_1_21 (PaidLane.append pc_6_1_22 pc_6_1_23))))) (PaidLane.append (PaidLane.append (PaidLane.append (PaidLane.append pc_6_1_24 (PaidLane.append pc_6_1_25 pc_6_1_26)) (PaidLane.append pc_6_1_27 (PaidLane.append pc_6_1_28 pc_6_1_29))) (PaidLane.append (PaidLane.append pc_6_1_30 (PaidLane.append pc_6_1_31 pc_6_1_32)) (PaidLane.append pc_6_1_33 (PaidLane.append pc_6_1_34 pc_6_1_35)))) (PaidLane.append (PaidLane.append (PaidLane.append pc_6_1_36 (PaidLane.append pc_6_1_37 pc_6_1_38)) (PaidLane.append pc_6_1_39 (PaidLane.append pc_6_1_40 pc_6_1_41))) (PaidLane.append (PaidLane.append pc_6_1_42 (PaidLane.append pc_6_1_43 pc_6_1_44)) (PaidLane.append pc_6_1_45 (PaidLane.append pc_6_1_46 pc_6_1_47))))))

def pr_6_2_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(121,0x6aabcff398d5539e5a39665ac685cccbe40cb730675e50c6bcc1907b1b18318f78d98c6c5e83863532f2ab8ccb58d8e19dbf2065ac971c3192ed7c70cedec9831a2e93a35afa8d196b39caa50b20c6368aa93c53)])
def ph_6_2_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xccfca6f58f2b7e2365d21d8311ee9cb1feefe236b4fb6063fc52d1e2f176c59bc98f8c7e2de3fc4446cbecba23db006238063f2dfc4ff11b5a055d18a48341f82399555d1f103a3b110c288076c194736c31f91e96fc4cd1018774ed91eb38851001147dd0f47a47ace21440717bbba048f74fe5dff10a24a1dee93b847c4428876c25a32a54377e1e89fe221440968cae8c376e1f9dff110a27db76eda39c3e2266895b5b7b7bb6fc0015ae2fe8b7e22236bdaebdd7b),(106,0x1998af78543a1d0e8743a1e0d3e2218622ebbae22adf7f36fddf8b52a54a952a54d5ea7c4430c30a24403dba760824ef1da3bbb70efd5be97698f38f5c78dbf36fc414b94ba2080deed8e3fadf88dad0154708c7ec7b5bf11b5a0311c3c82ffb63eadf88dad3462)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_0 : PaidLane paidTarget 8 2 (pr_6_2_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_0 ph_6_2_0 (by decide +kernel)

def pr_6_2_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(132,0x3555e947be66c6a2adeae931aab7abd706c636af4a9b82675b454c603e2263559b5ed318da8bf6996b474c62b343e631ef45ed31a8917d5da611e91330f68f18c07c78c64df41533ae9ce1e31a9578436354afaf94c6aa82f2d1cb3)])
def ph_6_2_1 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1637bcf4ff7c7f8888d97d9788f18c3429effef1bdeba7c4447a33fc30c4660bd9b9b0dc37874f88861baeeb881551296a5a7b4f7eda7c4430dd775c40aa8a4b92fcb4f4f69ee22186ebbae214b92f34231c6c6c6e343f11110c375dd71199ef46c370dc444436efdd775c46297a61f84c361e543f110c30c375dd711a92e8663d0a8743a1e143f11110c375dd711998acf0986c361b0d87934f88861861baeeb88),(192,0x15e26c9b88881d1d86188f07bc3df83f07bfca26c9b881d1d861888896e5b054832dcb7539ae6b86188448817bdef7af7cf986e1bf633fcf6fc46d7b5c40bd8bc5f9f3e467a7b4f62bb7e236bdae23de45ef5ef9f325f9f433e23c76fc46d7b5c478421084bfff8b00f033c5b6fc427b4f70c3101ef7bd7bef56fbd98fefa7f96df8829729788bdbd0bdbdc5dec47bdbd6777b7b7a25adbbd187ef4cbff161efe236bdae23c1e168c7e),(34,0x66794e0f14a94a94c94c94e0d4e063f110c310891183f60f07e)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_1 : PaidLane paidTarget 8 2 (pr_6_2_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_1 ph_6_2_1 (by decide +kernel)

def pr_6_2_2 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(140,0x3555e97a785b1ada2c631b4557298d557a569e46c6aabd2af7c6d96b444c62b3429b18dcb08999768d18c6d04363532f2f498d448bfc1b1a8ab7abb4c6b68898c6d05cc6aadeaf5c66365c6cc6baabd2b1c6318da2ab8363555e9707c73)])
def ph_6_2_2 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x4f7ff78def7a39f1111e4cff0c35eebd90dde2190fde529f7839f11103a3b0c28ae8ae2da516c5b4a945be9ba5f67c46cbecbc457baf62dfaf6f6f79dfbde8aefffef3e767fbedf88daf6b88af75ec5bf07bc3de43f783dfe529f563f103a3b0c3108ae8ae9712a9f7b14ba3a9c529531fce0ff3399c4222228752a543ad6b5c4430c422227b57be0000f463fe8f7f1111b5ed71199ec1e2952992953835396cf88861884488),(192,0x3c0001e1e7f8bdfc4446d7b5d7baf799edffc43529c53252a486a73b9f110c310888998f7fea7c43529529c5368ea64a64a486a7071f888618844440adbdf56d6fab1eb5b9fe877e20a5ca5ebdd7bbdbd0bdbd88f7b7bceef6f6f6f44bdb77bd8fded97fce7f9efe236bdaebdd7badadbdf0056d73fc9effccefc414b94bd7baf62dd6b9edd6973e22236bdaebdd7badadbdf000056e73fc0efc4446d7b5d7baf6e021f8caf7939f103a3b110c28ae8aee),(50,0x663c7fe53e8aa7148bb532532538a7179f110c3108888ed7b7f07753ba79f1111b2fb2f5eebdbbdabd)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_2 : PaidLane paidTarget 8 2 (pr_6_2_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_2 ph_6_2_2 (by decide +kernel)

def pr_6_2_3 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(115,0xd8bf1f31bd7f14d8d971ed8c7bc736345e83db2d68c98cfbc5cceb4c9887d39c266350af0b98d573e18d8d5cbc31b1b2c83e63524f85363538fc31b1aa27eaf4a7996b1a19332e93a35b458c6368abd3c53)])
def ph_6_2_3 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x608be2222186211312e6666665b3335d4f83385f821fe2267338844b243c8b99929610d439aa953824fc40e8ec30c4226454b896524a4321b96a1d4a52f13f103a3b0c31089894ce0f22c594a2e0f072d9aa9538c4fc444430c42207af7d5bef7b5df9f9fe6f7f1052e52f5eebdbc7f5be77db75f3e22236bdaebdd7b73c7e00e99bb8f9f11110c35eebdbbd7be00000f6f3fd5efe22236bdaebdd7b),(192,0x1110c31088970d1d2e0bbfea54a96524b998ac577c55297c5e9493fc4430c42236a58b9897d9d8e96c5f113399c4226666458b163636355e8dc317c444430c4226493e6646c68fbe3efc444430c422666666646abd1b854f11110c310896487a8b99a9610cd548628be207476186211322a5c4b29252190dcb50ea529645f103a3b0c31089a4a6707917528b83c19aa90),(109,0x2cc6998dcc8b29458b1b1be531b864fc444430c42262bfa952a59492e46c6b97e529749f88888618844729712e64a5999e8f98acc054f94e44bf243fc4430c422694be0628e7f22b17de5792c5c5fbc12ff027f)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_3 : PaidLane paidTarget 8 2 (pr_6_2_3.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_3 ph_6_2_3 (by decide +kernel)

def pr_6_2_4 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(118,0x1b2cab9bb8363569ea73dc663515407eef31a8abfdf7398d4557efbb3635156fbee4d96b47cc67dcd0b6c6cb096c43dae36611e9d3037d2e665d32661e90d96be9531b7b47cc603e21b1937c636332fc536352fd55e94b3)])
def ph_6_2_4 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x221862112455b492542d920ec9397c4430c4226a2c8ab6c2d354b4f69ee17b2f888618844262c8ab6929a2da6922372565f110c31088e62c56d94b1b62e2b34a9532de52df265f110c31089a4b0b91585f992e1632f4f69ee221862112cc6998dcd4a2c58d8dd298dc697c444430c42262bfa952a59492e46c6b96daea52d4be2222186211094a9ef91548fe7de3effe7cf8a5fe52ff888618844),(192,0x12cfc444430c42215d1a0d06eb06e8181421015167e2222186185133c2ed2f8d1efde0827eff794faedfbd38fec57f91df99cce2113d8af2a1cfd23820eef9f2af794e2fcf9f3eb27e23c3efe186211312e463a5c0c7cc4b99e53e52faea7ca515f0af50ffa1fe67338844526ab1b65de9ae9aabbff529a9af54e9ae34f110c310899a9636e66e94e6a17f42ff8f2f888618844cc6d94b1b7334953ecdcdb7972f8),(114,0x12cc2dc2df06073f861fe22673388442a55068371541a0d4827ea2a6cfc444430c30a225ccd659b61825925220cd67e222218618510a9541a0c2c54c0a1080aab3f11110c30c28991722ea2bac64c128b25220c)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_4 : PaidLane paidTarget 8 2 (pr_6_2_4.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_4 ph_6_2_4 (by decide +kernel)

def pr_6_2_5 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(155,0x1a8a27eaecd8d455d1fbb36325cc6368aae3eea31a8aaa3f766ca739074c6ad3d417bb4c6a2ac8fdd6631b455f9eea31a8aa23f7598d455e1fbbcc6a2ab0fdd9b1ab4f579ee331a8ab43f7198d45521fbb365ac6956e7bb0c6cb8e98d45551f746c6a2ae0fdc9b1a8aa83f289b)])
def ph_6_2_5 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x8512879943a1b9543a1d0fd9eaf888886188baeebcca1b9b2a465420cbe7e222218621112c5c8ba8b66c64da945960830f9f88888618844dddd04db147dc7757e3bf13399a666665b33c19dcfe587f8899cce673344cccc7360c0969420c6e7e222218618510ae8ca950b06e81b4a1080ad73f11110c30c28999943a1bac143091950830b9f88888618844),(192,0x10c2855c57455d22a6d48acaa88405645f888886186144cc927cccc927cc888888861861444b8c361ab186c361a2d2c6be2222186186ebbaec6eb1b0d52726b2a10670bf11110c30c288545bef168fc3806be7dfc4430a58dd63c0939369420c617e2222186185131d98c361830c2586b2a10650bf11110c30c28854a95d15758acb522b2aa21015817e22221861),(94,0x183c1bac670612c1cb061a96d48833c5f88888886144cc766b1d2c96a592c10618bf11110c30c288e2a54aba4565a508405545f8888861861442a2df7881f0e1a2fafbf88)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_5 : PaidLane paidTarget 8 2 (pr_6_2_5.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_5 ph_6_2_5 (by decide +kernel)

def pr_6_2_6 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(136,0x3572f0c98d54bc226325969fc66301f553fee31b2c8a7fc6632590cffc66365c436325976fe0d96b1b1231b2e266345e89b7f518d44d3ff198d4553ff26c6cb2c5fef31a88a7fecd8d4593ff398d4493ff46c6a289ff9cc6a209ffacc6a249fa94f3)])
def ph_6_2_6 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x4097bfe18512d6ccccc4c7b6663a38005ba5fc70ff119bdff3399a278561485214bc1af7bc234ffcd2fc44408fbfe18512c612726d2b02c72d8832a5f8888cbeff86144725a1812d2b303041852fc44463f7fc30a2604b0d6558c3061883325f888886186144758246559430a1883125f8888888614421d921e182443910c34a1d4883025f88881d1d86144),(192,0x92e17f2fa7b4f711110c375dd799996ccccd7f0624bfc88ff11113399a26eeeeeeeeeee83bb9afe1c37625feeace222218513585b985be0c797f023fc4444ce6689addd1950747e1c0adcbe556711110c2880aee5bf04a39e39cbfbefe07bfe668faf61f7e33bf1f5e5dbeb803ebecbf91fc3fc43ebf77fcce6688aec2c22d2dc597e93fc4377fc28290a42522c0a93bc1de8b997e222053dff0c2888b1484614852458689de2077a2c65f888),(64,0x34ac1e60d4184afc44444430a26b48341a80ae2bf10f9fdf3fc4430a26eeeeeeeeeee83bb9aff7fe1ba0afeeace2222185105e4af9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_6 : PaidLane paidTarget 8 2 (pr_6_2_6.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_6 ph_6_2_6 (by decide +kernel)

def pr_6_2_7 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(122,0x6cbd5e15329ceabc3c63562fc2663522fc366365c4cc64b8b0998d40bf0d98d962bc36635d5cf84e8d4f3f0d98d573f0c6c64ba5e1b31ab67e1b31a967e5e8d847b52cffb8cc3da867fdc611e96330f68b18c07d058c6a95fa7a9493)])
def ph_6_2_7 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x12c21883265fc40e8ec4430a26eeeeeeeeeee83bbba001ba2afeeace18622185103454c83054906831015197f110c3110c288eb06e869060a920d06202bd2fe22186221851337335d9b06f837bb95f8888861baeeb126954d52d3da7b732bf11110c375dd799bacd837c1bd265af8888861baeebd154d52d3da7b89e6be2222186ebbaf457cc970b4d7a7b4f711110c375dd7a550e8743d50f295f888888861baeeb),(192,0xb77d11ce95232a950e8620cb97f1111110c28963549ceacaa4c3618830e5fc4430c4430a2687b687c89e6bb3bf7735c0343eabfa1f23f8e8ec44ce6689a1f7743eee6be6b83bb9ae01a1d55fd0eb31d1d8886144310ed83054b325b1066cbf881d1d8886144b5b32d99980016957f123f8e8ec44ce6688250e0b5ad7103a3b110c2881a560c152cc1cb620c597f1111110c288a2186068860a),(35,0x32d9998cef058ffc797f851fe67338899ccd1249e49f3322222186221)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_7 : PaidLane paidTarget 8 2 (pr_6_2_7.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_7 ph_6_2_7 (by decide +kernel)

def pr_6_2_8 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(104,0xd1bf8c6c60dfc736362fc73633afe2e6365c73631afe36665d2265a9733ad2a635a44c6fde2f1431b57f1b319d7c73632afe83e665d9e7c2c633ef1b3192e3a621e9d32b7d39c3265ac6eaf2a9443)])
def ph_6_2_8 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x11b1aa9646883295fc44444430a239b5ada5664b33300002c4aff03bfe2222185102dbbba006977e94565a32a202b8afcaa77fc444430a208ac77f14d735b9d5f8888861447646c6c6c6ab22c6fa372d5f88888886144715ddd195074657c3815357cafa7f8888861447646c6ab3237d1b9137888888873df44c8d56646842bc2bc44444436efa26676ba3bbc7f97e7efe671334),(192,0x4b51a208dc957f1111110c2899a5b9a564b330003055fe0b7fc444430a2392db16e9585b2cc2dc0000b56bf2dbfe22221851145b811ba54b30419caff3dbfe222218510b5c454b5d5de25ad6b577aa7f888886144b169b30b730b705e2dcfc7b4a7f888886144cb46d95982c86e1bb0a7f8888861441584555de0b5ad76e4ff11110c2896d763efc657ec5fec9fe221408dc),(66,0xe915915d2a454a95107872baafca957fc444430a23ac54ae8aca4565a2a5441e1fdde5555f95aaff888886144b31a6636363636528dc)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_8 : PaidLane paidTarget 8 2 (pr_6_2_8.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_8 ph_6_2_8 (by decide +kernel)

def pr_6_2_9 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(94,0x1d707c74c0df4c6ccba44cc3fa43676f4a9887f486c83fa74cb5f4d9807f4a6cfdfa74c7dfa6365efda26634efe2a630efe366376fe266316fe2665acbf1631b37f1331a97e29b1937f455295b)])
def ph_6_2_9 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x10c2882d09422be6b7cab75af8b0bfe222218511ceada564b3041eb7abfc22ff8888861440d08c2508ab6bdaaffeceafc545ff11110c28811aa36952cc1065abf8888888614436b30eb3ae22222218510521484a11545d683bd165af8a4bfe22221851056f2214a42d79f7bc88d3ff66be2d2ff888886144cd964b33359294b59820f661abfccaff888886144),(192,0x63b72ebf11110c288ed2a454a880db733b74ebf11110c2882d09422a9ae150ddc3afc444430a20852909422a4b85c37776bf11110c2882308529268b49ae10a46ee6d7e2222185133659a74a4e96b30418eb1bbb35fc444430a23a5a548a952a20738ddc9afe222218511c6d3a5274b454a880db704ddd1afe22221851334d9a54b30001c4b7706bf8888),(75,0xa00f1b952ef97782970dc36e7a78888873df447666e6ca59b2d66883d9ae3b6edd7e2222185104a11526b4428ee097888886144ccd54b33440e)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_9 : PaidLane paidTarget 8 2 (pr_6_2_9.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_9 ph_6_2_9 (by decide +kernel)

def pr_6_2_10 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(105,0x346f896c62b8f6c6372c31b2d63dc3a65b1cd96a4cc62b362e13a5ad1d318af770f99dbd3a65a98d9d69b31ad3a641ed17319b7f1331aad2c29b19d786b6325daf0d9887b5c6cc4bd6fa2a9473)])
def ph_6_2_10 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xad75a7ad77d7eb5d67110c289bbbbbbbbba1dfc1dddddd000ddfa7ddbd7f7567110c289bbbbbbbbba0eeeee87092f75f5fc370deeacbc4430a26eeeeea803777540eeeee87092f74f5f88dd5978886144b5ad6ccb5b333351c00000002d7afe3bfd67110c289bbbbbbbbbbba0eeee96bf870dd3d7fba19ff76bbfe221851140189a9aa977a6b8135c93773cde22221cf7d12dd8065bb53b2dddbbb760837768dddcb78888873df44),(192,0xb5b30d1fd96b687c57676f49c49ed69fe22673344f5b43e6bbddf7ab7cf6fca4fe277fc69fe226733442d7dd0523cfffa47bd88f06ffcbfefdfea7f88533402d8accd036713e41bf111132f32e89986ec00ddab330dd9bb37600897806ff1cbfe222218513777777741ddddad7036f779deefebfdd59c4430a26ed802dbbbbba0eeeed6b81b7589f740dfdd59c4430a26eeeeeeeeeee83bbbba1c14b86e1bddfd7f7567110c2895afba5afa1f741ddad70),(117,0xcb65b330b1ddde6660638fbc0112f30dfe097fe747f8899ccd132d9980199998eeef3333d1c7de00897886ff02bff1a3fc4430a27ac6d0f83efdd07c00001eed7fa9dff73bf113399a265ad6f7ad6f7dbf193d90dff427f8899ccd1332d6cc)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_10 : PaidLane paidTarget 8 2 (pr_6_2_10.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_10 ph_6_2_10 (by decide +kernel)

def pr_6_2_11 := paidRows 16 [] (Free.huffFrames ps_len ps_syms [(81,0x1df6a58cb52e93a36f68898dcbf1732d6fde24665f2465ac571131837c7cc67dcd0d6cb526675a6cc4ba53635a5cc68d6c615f8998d579655289b)])
def ph_6_2_11 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x798df88f3fbf8886144b5ad99999e036593d875f82efc44ce6689996b5b3333438296defb7bf6a37f2e3fc44ce66899999958f6b666463beb820df329ed46ff0e3fc44ce6689ecb687c7d7ddf000007b69ec46ffb63fc44ce66896b5ad996b66660bb00000000b36bea3fbb7fc44ce66899649e6666687092f08dfb7bedefe4c7f8899ccd132d8a0049e2b333438497986fc460c7f8899799744),(165,0x37733c3fff7ef36ef69dadb8a7d37f41fe26680db76de3f79b64ec29cc6f26fc83fc4cd25b96c196c025b65bcb726fcd735c44ce66886b280140f9adf079c5f84df88f607f8899799744f787dfaefd8efc9c4dff17fa07f899a7872d7ad7df7a47037477c6fd2bfe03fc4280fb3377dbef48f7be1d51dc9d8dfc57f807f8850deb7ad6000777d5be0f03bf71bfe577feff7f110c289ec50079f3e540eef9f783cf9f38b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_6_2_11 : PaidLane paidTarget 8 2 (pr_6_2_11.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_6_1 p_5_2 pr_6_2_11 ph_6_2_11 (by decide +kernel)

theorem p_6_2 : PaidLane paidTarget 8 2 ((pr_6_2_0.map Prod.fst) ++ (pr_6_2_1.map Prod.fst) ++ (pr_6_2_2.map Prod.fst) ++ (pr_6_2_3.map Prod.fst) ++ (pr_6_2_4.map Prod.fst) ++ (pr_6_2_5.map Prod.fst) ++ (pr_6_2_6.map Prod.fst) ++ (pr_6_2_7.map Prod.fst) ++ (pr_6_2_8.map Prod.fst) ++ (pr_6_2_9.map Prod.fst) ++ (pr_6_2_10.map Prod.fst) ++ (pr_6_2_11.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append (PaidLane.append (PaidLane.append pc_6_2_0 (PaidLane.append pc_6_2_1 pc_6_2_2)) (PaidLane.append pc_6_2_3 (PaidLane.append pc_6_2_4 pc_6_2_5))) (PaidLane.append (PaidLane.append pc_6_2_6 (PaidLane.append pc_6_2_7 pc_6_2_8)) (PaidLane.append pc_6_2_9 (PaidLane.append pc_6_2_10 pc_6_2_11))))

def pr_7_1_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(147,0x1a8b4f5f66c6a2ad8ff8b635154b7f66cb729b1aa3071a8aaf7dfb1a8aa43e5736c6a2a97a7b9b635154ac7736c6a2a968ee5d96bec18d455285c19bb1a8aa5830313635154b06fa16c6a2a960f279997cc996e7cc6bcc6c64dec6368aa5095b)])
def ph_7_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x261385c0af09fbee4fdf85ce7413e3889f335b1dce3ac977922b4720ea39bdb9bdb9c04e4bb09cf5c437cd72e11222497209104891db102871d6e25c492277bedbbc8e4472239123b621c29adc7358891124b96b81420910491db1028738dc492e37124b8c9241d8bcf6c4e3178555c90ec94947250504f68a050a8e2f2d6b5f844889477ef3ce6bf5db4140a104891db1028),(192,0x197015e2216f6e6f7875e3bded766b665939b335ce416e5c4888611c919162db65b8dfef563e5ac9cd99ae6d05b96c9110c23923230ebcccdf7b31fabf3b3733789f35ce6c18f2e2466c443080af80af19b0e65dbb37632c30968e75b972d37318e18e98fd2fd3758afa3b1398ae6c68f2ba3a4443a8f0c24642391c75e6e6fb3612bcae057702bc4303aecd427ccda27739becd71d6e0b7b9347177a8e13),(192,0xeb72e5cb972e5ce66f91791638cb89110ba187310963adcafbee5cb93666f91768b1c65b24442e86322130eb72e5cb972e73349cf4458cb996216d852211cc5ec73adcb972e5cb9ccdccd273d38f15cb9f66c588b99471dcc3984d1e1c4cd8c82530ebccdccd72e5ab72ecdccdf42f37d9b1172e262466c44216f853123362130ebc35ad963666e163b9c8d7576ef7929e32b),(30,0x163aedfefe666e6b9cdf42d5bcd8f2f2d9233613122184c)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_0 : PaidLane paidTarget 8 1 (pr_7_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_0 ph_7_1_0 (by decide +kernel)

def pr_7_1_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(109,0x1a8aa59300e3afe74c6a2a948c0396e47631b1fd96e74c60bc5b611f98d997cd996e74cebc8ec6b64b6c6ab48ec63537b182f51cd96e54c673c4763545c6b63563fe41cd8d44b3f52c185b)])
def ph_7_1_1 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1068b423932f922218f4218eb3aec63ad5dfb66e19ce61b2def1b29b2a65cb0e54763b31d96f41a32bb2a444ce12d631ad631b33b1ed6b18c9cc7b921ed1cd063657c7cb8ec7638f4eb758f4d0b725617eeafd015e53d8c81d70ea42d222184c3acd9b6cd7639cc5c7cf67a16855a2602bb815d015c15d30eb761b3733735ce6fa16ade6c797971233613122184),(192,0x75b9ce63b3d919b11e38cae472444308e3add9ae4a92ef23921c795c9110c3a10c75bb35cb972ecf41a32db2a444308e718d600fedfefb9cc767b20d119b11e38cb6472444308e718d63add9ae4a936e37fa0d08e4871e5b244430e84758eb3acc75e1cd65dce61ee7b20d96d9633632e262444308eb7bf1fc63acf737c67255c9cdef3ccde8c7),(192,0x7ea5097f7629d90a8cb09110c218c01fa9425fd4a7618ca529d86329521eaaa146ca68522a321d0e4393d9eb27b7b49fde8a7f7bdef6bbf7a5dc1a22d08911338f427bd6527127f7bde0a7f793ee3de3fa71fdeac7f7b31cf1c31d31cd06f5bc9ef7a05df929fc8e4ce4c75bb1d98ecb653654cb961ca8632bbf6b5ad6b5ad9838f6b5ad63dc90ee8e6cabafc763b1ce),(44,0x1c9afdf7618ce5cefbee5cb972e5d8631ee39726831b2b98c474398730e4390c6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_1 : PaidLane paidTarget 8 1 (pr_7_1_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_1 ph_7_1_1 (by decide +kernel)

def pr_7_1_2 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(154,0x6a2a96fe8d8d455cdfd9b1af2663547f635155ef9f6351564e5776c6bc86c6a2af87635154ac772ec6a2a95377598d4552d1dd9b1a8aa50b731b635154ae766798d4552b99985b1a8aa573d31cc43f25b1a8abec3887e4b63555e954c95c35f6a2a964cd3)])
def ph_7_1_2 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x77b8d22d302708e6e488910850b776659b366ca87dd9b23eecbb1ca854658472444308ec89bd95287da9566c8fbb366cd9b2e49be7b14a559b2a856657429326f662cc598721c999966cd9b3647dd950fb27135d50a8cb110b6c2989099854f66cd91f766cd9b2a50fb5289aa7cf659b2a52950accb91662cc2c378548d4f904a39737efbb1cb9df7dcbb20d1961222184),(192,0xeb7d6337fac4deb5c2bad6a6f5afd65afc14ef0277878369c15b0d20809091db116fafdf5f816b79838090d20809091db10cdfd7efafde4d05afc46f070121a4101212051db10cdf7bf77bd3a74e905aca6fd2e1a40905a70241012123b6051157b6af692e5ad0482448ed8813857372440b716916910858b74d4d72d621d10ec12b8895fb6204e14d3922f9b8b48b4884245be972d6270898),(192,0x48144336493a74e9d24a6a6b8b6b5a12891db0910e1e09274e9d3a74e92469d3494dd3ee9bad7ef69d3e4d25166e4a131a7b74c1289b1e83a7253494dd3a64bfe9726bcdd3494d66d6b6d74d10252ba4212909b1db084a40a219bf02d6b589c624d134dc55455371596bd77c4cd899b155fac367f5c77b8ed87336e66dc2d8b764044848ed8faddf5dad6b336cddaccdb36cdb37d37b582c16004016d1c2db85b),(49,0x2d7a6a5f4e925c64a6d96b102129091db084a4591b197d2e71929acdad6204a574252123b6109)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_2 : PaidLane paidTarget 8 1 (pr_7_1_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_2 ph_7_1_2 (by decide +kernel)

def pr_7_1_3 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(114,0x351564ee1d8d79d3357d2db32f9332dcb6cc3f36675e47635e54cd5f64d6c6ab4f6c6352bb1a97f514d8d4f3f12d8d4e78c6c6a8b8b6c6aa7fc82e63510cf873635169c3e635176f5f26c6a2afcf2b985b)])
def ph_7_1_3 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x16bd2e326cb58810948425123b622c2b2d6b589c6ad8896d7a77ad646f0404881440a10491db10204d25c6e2749248b6b5880484a212b8895d3bdf7b70ee25c9a4a6a6e94d66d6b1081295d21205084a76c433768572494d4dd29b65ad5b10252ba42426c2129db11639a97f726a6e94d66d6b10252ba4242129028ed8866f4e9d3a74e925c64a68b6b5884084a42476c0a3b74f6c387),(192,0x108e48ed88b09c624d169d365ad0112123b620500e3712009bb37752b812e24900b00002220ea3bebb7d6eb127352ffa49259b5ac41e4a57425205084a421291db10cd8acb5ad7e126889fd7f796b79878a6e810288142092123b620500e37129a4e9249245b5ac40242504883a84fd6e1feb739c64929ae3d2e3259b5ac420425205084a2476c433763ae15c94d),(192,0x5ad6b336cddaccdb36cdb3674f6b6bbe2b0ad615ad6faef5ee1feb1387138710834889152b80892416b4441d417d62fac0000295e95c0295e95e95e95d66e00b580000012224415fc41b3bd789344492e5ae0508241242476c40a2c75b937492489c1337b09bfc809028472392123b622c271b84492e5ac5028412420923b6204e71c2bda15f492e244e0ea7b42bf90120508e4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_3 : PaidLane paidTarget 8 1 (pr_7_1_3.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_3 ph_7_1_3 (by decide +kernel)

def pr_7_1_4 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(147,0x36676526765155e847651564e5f56ca2ab1eeba765154b770ee5d94552ddfdbbcc6a2a97dbb28aa5bbbbad9db1b3e65154b75ddb28aa5bbbb2d9a641f9331a8aa5741c6a2a942f364ecadf9b31a8aa5f30571b7e4cc6a2a953641c6b6a2ac9dcc33)])
def ph_7_1_4 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2ae9a97d2d3d2a6fba7e97e9e90a97a972a1f4e054101212222ac476c5587642ba950aeec729c10af0119612221847642ba950aea53b96f998a529c10afe0504870080ccae8522a321d0e40218c75bb1d98e0137cb7011961222184318eb7618cec31b3296ee01379996e07a121c0200d94d188e8c87439008266c4cd89c3b8710b4d96b10beb17d7f5c77b8ed8),(192,0xf2e0379786403942893a0355b9f5cf58cf6793262b278755c4ce0484cf5dd770b2198cc07201c80600e2aec4060301802224290c29a43495034ff0d0667f863880c06030180c000000ab8ab80603000a4ff0d4ff000d0267f8015018adcfae7ac6655c55d55d2b72ae8bb84cab9aee15c55c55da74d4be9d20a6f4044848888ed71573d3952a574e9a97d3a74e9d3a414de6d81e86900402a8e82a8e8d31a60db80ed),(192,0x2b1e180dab01e3c3c54e204f0e76dc3d9e4f18bc3c649f52954807c3c5e9f5007ad15db876d5b80eada19fd938f793e4ff27b3f7cbecee5f67e0f03e3e0ea0caecaecaecaecaecae8ce00000016b5ad6b06cf260d8f800000000489f214d1dec99078add6fc301c56038afd15d338456eefb98f5cbf711daba2b73fdcc01c3d2c1bb6cf278f0c07c3c63dc7b0c52be1bb85d503770dca2ea00d7780ed3a03067758fa8034441dfaddf5a42e84277375ce1),(69,0x492030180c060327864a5528ce888036d06741dfad2fd7a49d24c5900c92419f500c0603c7878a901a9c5492480c06ab72787ed9e4f1717a98a0392901e382fed6ff4fa9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_4 : PaidLane paidTarget 8 1 (pr_7_1_4.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_4 ph_7_1_4 (by decide +kernel)

def pr_7_1_5 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(106,0xa2a96eeedb6598d94d9467896cb72db3af35b1af366366b655e5361b97302f993277c999495d94e74c6ca8b486cab3a6cca33945cca2d3c6365176f50b994552dc31b28ab9b96ed6c73)])
def ph_7_1_5 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1e048ad2c9aeffaf27159a2b2415f9e9266fe37fa5718ac078e31ec2ce56f671ef10d0680d42d159203b126b726c0ada0376f97c99255e89d2bd4ae315e3880f1c710000b38976cf27880006218e3c3e180f878e209c34b6cf278f97c3c615f570f1c97ee5e2731af8603e1e216e1ecf27159b87884bf570f104ff500597880c064c564f0d160896401ecf264d8cf49417d87201e9274a375580f1e1e2168af67938acd8e31cfd0e4038af1917e600),(192,0xb2e7456ee180c925110751df5dbeb24090337c3483a2b770c06030180002220ea00febb7d7a434921a0d37c240731ac078e3884976713b3c9eb1d220189b58e94671c78603c71c5e75300b3bdb3f62153a9e21e6fc010b70c0649360429ecf26498f49737ea30d2b8f0c078e388054ece76cf26153a9e2166fc310c786030180c0603000000b4576e180c061b3c987abe001a0537c00240041f86038ac9),(142,0x1606142d5739eb19e382bbd6f55d8152ee16a859bb85712ec5c49200008883a8efae27f5b80cdf24090c71c71c71c6700000025c4bb03b8367930b37e00162f803b860324973803c915d9367673825cc004b8b5f98f5c16ff35cb9d1580c925ce0052c7786961dfae3de9da50013e3d3b4a)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_5 : PaidLane paidTarget 8 1 (pr_7_1_5.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_5 ph_7_1_5 (by decide +kernel)

def pr_7_1_6 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(134,0x512f28a6ca2d3c5b65176f50a6ca22dc33b192072a3a63660e513d0c1ca2ac9c31b28abc72fab65154ac7f56ca2a9537f26ca2a968fe1d8d9ed94450bbaebd8d9c394552fbf65154b770eebd94552ddfdeec6d94552dddd8ecd3)])
def ph_7_1_6 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x69d5abd32e73ed5f176e7b279f426130984dc7eed6d6adb79db5367765b3ab3c213b984ee70bcbdabcbc3084ce5c2716b95d9612212d65288602613b5b5b5b5adbdaeb384c76e133f67eed6d659c261309dacfbf6b6a130984c2797b6f6b88e2dbbad6d652b59db54dbe6dc59c2653c75a8cf1d8132170b2b595ad509d0b84c26e1fbdae08cbeeeb594ad6d6d42c0c285aae06ecf58cf02c8663381d50b89585708bc0eaba072940e07039db58dbd5b57ac6613aaeabc7557604c6ee16a84d6ee13),(192,0x6cf27995e48c4155d60ee17709b3bc2d57dbc9d6ab73eddf13f75aa5ce5b77ac66eb2700bead5ab55d2b79d7ef73de9f72c57709e0593f4fb6c7adfbb3b6cdd70b7087542ceaeb3b7d03bbcea67dc0b2be84deb19d826133660e75c0278e8f804c30299616f7abaa7dc0b232cfa14fd857ac6760b8630aa0aaaa0170e1f00a1bb70e7ab56a9f6f6f56c7db0470b0ab3dce184faf2f6797865292a3da7d3ab56d65d7ab9cf5ce7daa7d5db9edcfb54fa1539c59e59ead5aa7dab72e333ec73ca3ead5),(192,0xb5ad6b36ded693d633b5b085f763a5294aab9b44ee96f9db78ee142ce856d0174bdcf3b3b3a152c2da6ce94eee1614b0b6833ca5296053edb942f0b55b68ee17f9c0eebce148ee9b7d679e7c6c28f3aaddf9fc9f8dba1dc85e160ee2b79d9d6d0b02e142859d0a142850b3b3b3a142c33b734b73842c216d68619d94a58d5a5bc285b582b1dc2850a1676742e1dc2850a142ceced6dc29f3850a171b19859d9dc727e742b57bce142850b27795785aa5675d479ec13b05b7ede4eb66e7bdab972e33),(97,0x604f259eb2770bebbcecefaa7b573d64e7ac679815deb7aa573028572c2c82b961616ad85aa7ec1b0a0dfabd6e5e79615415417d7d6ae2731ac2d9616565d50b542760af58cc2660aa0b909fea0aaab8cecedad6b059d9d9d9d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_6 : PaidLane paidTarget 8 1 (pr_7_1_6.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_6 ph_7_1_6 (by decide +kernel)

def pr_7_1_7 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(122,0x2f491329ce550d994552dc29b28ab9b86cca2ac9cbe3328aa563fbcca2a9537f46ca2a942eeb8765154b770ffb0765b91d9d791d8d79ed9579dd8cfa261b903817c86cf3d2736539d35b2a2d23b2ace552dddd89b)])
def ph_7_1_7 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1d6cef2e72e0c6bee6d7fd6fcf42c905c1d3b833a0ff3bcea77a0e73d73dbd9dcece13cdb8eddeb19de882ee1afe2e667457f977ad7e6297fe45b776b7e160b20d9d0d23bdaaa7384ca6f58cc34d8a381795c0b920daaf035f9c2ef3af9778e70d0d94826eedbbd63309d5755e600bcae0597f677fb7cf82e130e784261309c21b7385e5c670ebbc266098686e46ff3ca9e84e47a6aa770a6b877eaead53f76742deb199e8562677eb1706df47ba50b13fab7e1609e4adeb2770bea7cf6ab0bab80ddb1b19e157eaa72aa95),(192,0x1a6d381a208a0ea9e0a011a223ca539f76708d2b917540d2b81a568a574f74ad2b1ac6b11da88d111a562390788d4a705939cf9de75c89ddd9577ddb84ed6d6c137adcb9948d6b6b8e1d7e6ccd9c7dce09c9d65cee16cc0bbb32ac30375a179719d994950381e78f4ed2aab9c1370593b4d9de77480bd5700dcf2e33b38529000c0971929a270dbf0398d729d326770a658ee7b98baf63f6e9db84f1eb19eb348bb99f33b5f9b59a52ebe2eb55de74acededede1),(192,0x1503c51db151e5298376c5186a8fca38d540d2b8d452b8dca95e551dced0a571a95c6c2bffec6a31b0381e256c3530d4c345da01bb45a2078c3940ecb0ecf9868dd5703a1aa868a560da07b25695d0e5034ae879cfd0d4a468723b25723548d503cb03dfd23f97b6cf279237591880878e978d89ee9590d5a5aa07606ed16891e2437e90f10b10d71fc1bcea7a5e0d5034ac1b40f64ad2b1ac6bc1df7068825783f47c1410369c0d1d2c3df4d1471ee95a0d5a5a81b40f56ce45072),(1,0xa3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_7 : PaidLane paidTarget 8 1 (pr_7_1_7.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_7 ph_7_1_7 (by decide +kernel)

def pr_7_1_8 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(124,0x6ba4aeca8b48ecab3945b65169ea1ed94552dc2bb1b2fb2930728aaf428728ab272f8765154ac7f4eca2a968fe7d8cfac65154a17770e3ec6cceca4c1ca8b2a96ea1cb32acf1ad96e6b635e4b61b4552ddfd83b)])
def ph_7_1_8 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xe1e38eb86af7c71d70e5ef8e27aed0376f7e1e0777b66ec793fdc6d68deea6ff0e078c9c1b7c54e0d63ac71eaf1d9eb660de81bd9e215eb5a51ae220d5903a07d5acc2e8f740e81f5687ba0740f6b5ad6b292dfa94a52b71f566e6a9503ccd763ecd811da01bb3b3759aa5666cebfcd739becd72569a9aa540caa6a68ef0ee76b0e893740a025374a689356df879f2a540d147cbcea7e7cf946ce441b40fe1794d7fca948f907c8bccdbf0),(192,0x2d72d1f7cafdbf7ca53b67b27995fe3f2375cadd72b16573af0c2df68b96dac5cd823b5b6529a645a32b20e5b98f90dfa5afd2df16963e162d3c7cc62331a29f7ead13188cc5c476a23ca534119fb11d8fee231198f21f51966332cc6898fa1f01198df9f808c3476a1f775b772ab3c239cf7ca3de10f85ab4ed7468fbdc3df4f468cfdcc888f294d2d459e59ece474628f41cad656a8e8f51e08e8fc1f03038f7513e1ebddc7b0b763e1dcf64af132571d1d77d63bad68f4da769bf0393941a),(192,0x215687ec47e5a2bea11f9752fdcbf2dcbf2d1f2fedff976b6b633608fc8bb6529a445ad9b6f16b09963c17d872b595ab9b1b9f58dedfd8e2c58b16d6d6d6d6d70464e7b2a5cb16ada6ce9108e62b995acad722b0bf57a2ddbf8b6b6b6b144716bef16d6d5111c5ca53b5b5b54dbeb3e208f09b595acad6d62c13f1519f11aa2a0be29dbf8b16288ed5abb58a2345111a223ca534c411daced6dd2c82311c5527d42354ad656a238b0cfa846a462edbf8b99594ca66b08ed9f7),(116,0xe37198ce11da9527c915e5b23ac827184b8180971c5bf4dd2e3d2e3138d1df80566b545147ab47294ece485a1fb1057a0acc6d057a51a8566a15882b877e05598abb5b637df3d6f42d0a73eec9964d157a57a957ea55f8ab077e55f97e588c476a23451444794a6823)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_8 : PaidLane paidTarget 8 1 (pr_7_1_8.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_8 ph_7_1_8 (by decide +kernel)

def pr_7_1_9 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(121,0x5e935b19f68ca73a4f6545a7ccaa5e9f32ace513d945a78eeca2edea1ed94559397c9b28aa5c9e16e6d94552a4fba6ec6ccecabcc6ca2a96ea8f0571b2bb0dc8eca2a96e9ae4ae365761a9dd9d74552ddc39fb)])
def ph_7_1_9 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x8b27fefe79d4fc40fa7913c9ece2f603f1378c41fc39ffe41c45e3013159315924d03fe8ad5bf22ea92915928e25cecfe407e4dc4fabf15da93a007f67fb944c9cccfe3403cce0f5bd6f228fbdeadf68bf83ef1684488b678ad84f194df98130260451451451afba28a7dd147defe29fbc88a39b71dbfb7efe318c604c098c6354fc7e331ad731d9ec811e51ad2c910e84d78f4a11ab5e3d2acf8ecf8fde3c77fe3),(192,0x1a9e1dae156e5eadcbdcbdcb85cbe38bf5fafd7ebf5fa0e2e0000004afc2f5f8006802d6b59fafdb00043ab92bd24c46c0fbb31d999627da4e7dc43a33deb5a55ae9c681c9de0398d7a451d228e5d65cb3ef53ecfda8dad694651451d08d14af423107a295e847c0f451cca95ea7de83c468ba76f8e45495daeb4a0f308e068c9dcce8de3ee07456e25c492eadf5fdd1133da3bd5a40f473825c9b5d3a73fd52719c6056c9),(192,0xab8d5abe047466ad3934cd5a66a880007be9a202af800055c6ad5ed701d7d197bfd6557d661ed3f5b47d50aa1efa65423b4bf2af557554035574a406d03d5ab6b1545141b96d372dcb949cb4514403df4d14415ff2d068e2bea41a232fd4008834f5ab6c4e635d96d3b2ecb94acbd1a0d1747807be9e8d1b97cc83520d1e97ea00aa83ab98bab4dd411fa3aa83aa30f93ad5f17347baf4fdde182f0ed70abb3c9ba83ab4dd7a1e1efa6f0fd1d541d5907e4eb57c5c0221f0),(102,0x75d072d8786ac3c35a61a08f0f4787be9d9e1f636c00aa23d75f98aa8f294d39ec54e1ffd9263cad8a9508cb0c22283feff652feb4ffba3d1a318f00f7d3d1a26af9b468e2bf300231b97479435210e786c551d19ab4e4d335699aa3d58137d344155f035)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_9 : PaidLane paidTarget 8 1 (pr_7_1_9.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_9 ph_7_1_9 (by decide +kernel)

def pr_7_1_10 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(100,0x1441d31b3eb94550eae5147b651564e523b9b63640e1b455f6ec6cbec4b48ecb733b3af37b1af29b20fcf6cb5b34655e67633e86c372db19f64c4bcaec60bd154a177423)])
def ph_7_1_10 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xd20058fe97e9950bd7c0a8202435614aa80870f9399c7b81d6dd8cb0c21cc6b69c9a664cb4cca208c961efa7a4748802289ebe6d2a4b50eba25ef5d7cc6afc3f91e0f4c1ac7874cdb006122184844507d3974c104105a60854d1007a7d30401044011f551ce7347878211f70fa47a20c810412a010996218445068a20ca40820820b4c104010040100f7d3000441e1fff7a23d15dbc43e1fdc4786d52b6b015cb0e54),(192,0x11041ae7e87a43e0c8f2478474410410416982000f4bf4f742f5f000dd08448869708ed2f09011e1011144104105a608200800007be980abe00a0f803e11d10413db800353c02bde8373293972d373543b1fc8f5c7f4bf4dd08f9d7f000ad23c0df315cd8b5c47c6edeceaf7e8da7269d9b2d3b3541b1ea5f4bf4f55758005423febfe3d294b5440e2ac558b43aae8eaa0fa72e9e9d2d3d358fe97e9920faf81208156aa58211fa3aa83d32969d2d3),(192,0x43ac4328731d5d5d649eeaeaeac4f75e27a93ec1fcab8eaeaebe2f829ff86cd629c1ea7575750b65b1d5d5d5b9dd6abababac9757456b613c56b013ed04f1653d744bb8bb8ba20f8aadad6b5b6793b59d575d575d689f6cb65bf1eea275bd155ccaf247890f103adb679375751c7863e71fd8f5c7e8db1e8820820f4fa5c1041698258fad071705e7e6132c07de12236bbdbed715b088a28e8c1e987b04104104105a60820820f3443ce63c81ff47e8fdef68f),(69,0x29fa4ff27953d09e64f7c7b93ea1fa0ff83c21e44ff17b47dec0f7b433d9b9f2d96757575b3ad9d575d575d449f56d7aeb564eb20b061b4ac53a8658b9c43ac436863eb)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_10 : PaidLane paidTarget 8 1 (pr_7_1_10.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_10 ph_7_1_10 (by decide +kernel)

def pr_7_1_11 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(115,0xa4a1cab3954b03eecd8d9bd86d157c3b3ad23b3ad93e63647655d45b6365b6545c4b65b91d8d79b30dcf9817a4f994e72a85765154b70b6ca2ae6e12d945593968eeb328aa5c9eec38d44523dd257)])
def ph_7_1_11 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x3fb1b94c7954691b0dced738dc32ccbc31b0f2a1f57babf783187232f18792fb0c0218713b065d9866346eab32e8663287d463ead131a374f031d0e46598e8692fd0c0287863ca1e48f0c723548d465e2ebe3fdd58603a848f6793b0663abababababaf921f0f03a85ad635b565594eb27575b593dd5d402d6b5aceaeb72e33750b97b253ed6b183f6b2eaeda29f6b2eb83ebababaeaeb6b62ee2ec43ead5b65b45ae768b45bebb45a1),(192,0x23eaa01e00000cb103be1d88600df7389dce04b4f4514448f53c019e00000001e4458cbdd1aa00128f86669d3d5865e66f83defa7f57e766aebf9a0199b06fe6b9cd811e466db37c63126ed3d5e32eaa6fbf5e048690404df25805e569ea44cb451f2153f200cf441100433c8f9f078146a352b0cbc51e07babf594765180628c354794a6a3b28cc6638d687d46598e34c66345e9e1d5a2638d31c6d2bf8d00),(192,0xf3e7c87979f984af71e84578f311b599beb4cdf1e519fd5f9f30cff28a288c3e63f3e7cf9079f90f3ef78c69f7f3e7ca37be751f0d1d3f35934fccd6d3d4bf633d4b90ea5a94b5296a542b3233314b5594bccccccf794bf294a5a950a8cb110c01bee76b9c668e9e8e18d1ccf497d5fbca5496a39ab2c646588862ebb9a4ee71a4469e898f5d5ad3e4b4619f25a325aa4b39aa4b5691e07e18d1cc92d4a8fc97e47c2da7e3e),(90,0x1a667f0f1c75c326782c3e011ec0000253fc00340a6f8004802ded70e1ef6aa193005006883eb5aab4cff7b27ac9c7bd6ebc92af5ad2bd6aa0376c9aadef7bdf4f31fbce33fcfbabf23ebd)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_11 : PaidLane paidTarget 8 1 (pr_7_1_11.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_11 ph_7_1_11 (by decide +kernel)

def pr_7_1_12 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(119,0x1b2fb02f90d94552d77dd7b18d4c6cebca6c6ba4c995169932ace512d945a7a87365154b70e6c6c81ca4aeca2abd09eca2ac9ca9bb94ca2a94a7bb571932b9550e9949ed94559396377798d4552c0fdd357)])
def ph_7_1_12 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x16b1fdd4af9755ad6b07cbd991fb5ad48fdad996247ed6f0b3f243d55294a5294a52956cb68b45a1b4587557354623e08fa23e28fbc3f08f8c3d4a5294a55b3ef6fdbdb56ea5660ad6f87c56b7e3ed04f1723f82ab923c91a43c523b5ad6b6cf27691e48f247646462b5b2c04ff0a479237591882d23d9e4ed23f5adae67f0fd81ede0000f11bc3486900024341a6f8481112e76b9a5cee76b9a5cd573404),(192,0x31872becafb963a97ec601113b17db58e2c5bedf6fb7dbee60fca5e72d93791665f154c595f657dc56588867614884ca972c458bedf6fb170715e753bea9449b537d95f64a6fb1589f52a8b16fb7d03be60f14c5367a98b17077d6aefb1706f3a9a2a49b449b0c1c5117a94aa57d95f70717c5f500660e7730791732b3660f1e1fbee2ea13f2ba9e03a86cf276052a3eacc5295ed47c1528f84870b5ac657aa94a55a56c87d8a1f6750),(192,0xacf0798000007abe001a0009005a2bb636aa1930030054e5b777ea68d4e5b0a9cb6126fd4c18448886132c0478cd7dccf03cdddf52f5e3d78c034ab3e38c1c645bc6e337b077d9d7f3cc090d2081e4b00566bea28bcea7d58137a0350cc7de02acc55df73259f8f3a9e07b455e8ab00d157a57a95680da07b157e5f9783c1df706f3a9a28860fcb257d583f2d65fa801cbf2d306855dbcbbedf6c66cc1bcea7e),(66,0x3d15fad81ede000079e90d20004868241972a65cb0e5b654ca6ca8096c6d57d93b64de6498f5461a6de529e4cd6c62bc62bc71)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_12 : PaidLane paidTarget 8 1 (pr_7_1_12.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_12 ph_7_1_12 (by decide +kernel)

def pr_7_1_13 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(108,0x65a6765b9f33af3e635e77655e5b61b9cd99796d949fd951698d942bca2e65176f5096ca2ae6e12d8d9bd9498394557a563ba0e3677655e6cca2a9707dd7b28aa5eefb9f651564e5a9f74f3)])
def ph_7_1_13 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x18a8bd4a5527ec9fa43c425f5002521ced8870caf0eb863d60d1cc00f756e00d7e000a0d04832c244430996d96020e635e9147abd7568f5725a8da5496a328e91d623ac1a263d60ed9e118f807560000a000d00048030c7ac1a38001600318c6cc36799e61e090e060d31adab2ad2b343ecea006365b5ad6b06cf32b2994ec8dbe1fb65b09f958b59f92375cac595cebc0a7b3c9db2b),(192,0x18c4e0205896bf71c71000c4255f0000c42c43b40458e63590dfa432d21e29cf02dc5e5f310d443c665fa802cbc6c438657891a3755bf71219696e31cf02dc439f3634393f4b71297cc0162d8657875c4afd7ebf5fafdc21a5f7b3fdec4a8af8b27ec9fb8acb110a58522112a43ac3f5fafdc4878bb3d4bf54e358fa9c625e98fc2bd4c57ec9fb252fdc449f52a4b8fd7ef73a521a58528ce961d7121bf5ab7ee243c715243c439e18e3c2f8a43),(192,0x2de2df10dfb57de03dff027787808df056c34820658488862d080902398d6fdc71c43192f58e9100c71c37cda5496a338db1270caf19890dfb8e38854f10c4310ed78620085bde8ad80816243c717ee38e38e219cf0c42b9e00018862162db5a022d890dfafd7ebf5fa19cf000000ad7836bc0034001200b16d886fd7e8400043ae25afdc71c7ab0c710d57c340006a16),(90,0x18e38e38e298f8573c00000255f000e97c02d6b5ad6080008b610dfb98ef173c3de6e7e5875e6ccd73682db445a2d85afdccf0794bcb51bfe3d294b559b410e2d1168)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_13 : PaidLane paidTarget 8 1 (pr_7_1_13.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_13 ph_7_1_13 (by decide +kernel)

def pr_7_1_14 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(113,0x28bb7a84b6515737096c6cdeca4beca2abd93fbf63675728aa27f21c6ceae515787fc871b38728abc72ba572dcc6c6cc1ca2a97a7b80e75e536367f65154ad3dcfb1ad3db1b3db0da2ab1ee93b)])
def ph_7_1_14 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x16720871a8759599a21e07cc704f3c3dd5a81400181a0906584888610121d62023443c71d10fb9e03cf00eac000055f8006800240199a21e07c000075007173c55dc2ae2ae2aee157157157157157f67dac160b00205ad6b5ad68b56f8b9f5b5be6e796fab703d6defab5e7e6b612b52bdc56c22bc46d715b18e3896e38e3d8f96e38bb3f1ae783cf10f38838bd6fafef5a5ba2f5b8d6ded6c4bbf),(192,0xebd3cb17388861d61d6528faddf5aebd57575757575106bf68f985aaaad87d4293aba913ec9e26b7f3ae2ab7f544eaebd381797dead5757513abac855499f31c731debe7fbcfcfcc1d79b335ce416e43ac6c2dcc703e6380f9e1e03018002c160d04832c2444308090eb1011896e25b8e2bcf0de7d4c000002b5e0daf000d00048030b731c0f80000ea01a20facceaf5d5fbab52f3c7a5296a),(192,0xc66eff61f3bfc7bf2c244430eb08e48ad847218c63228a0bc4098c2d22a14913c788c630a1dfa3d0f88f3fd1d4798de451aa275f3fdc53aff533f915294a47cad0b41881e98d54a54aab84b6ff1f756a47ffcb17389dce22187581d70ec0eb8754a451529424d7d1308d54a528524771e29b7e8895d5a84b9fe8f9156e3ea46a89d715171631ee71ffe7d5aaeaeaeb21482a846be6d2aaaa4eb56ce10dbfabd6ff13f),(192,0x16548d565e2ee93f2b91885df85a47b3c9a3755bae48f2b3650f011f93aaec93f2b158d959b2bcac5cefc2d95ecf27895d5d5d5d5d7246fd4afd4b164ea9449e95495497ce6fa5f7b2c4429614b1f5a5fadd5d5d72469525f915d64eaeb44fe27a5617c8d490f57acdfc7575f13bf91a5c75751e74b99fe47ed9e4f246ead5bae48f22c8d2e8bd523549d57589f2315952357bd2391899df82591cec8ed691ecf266379147de70825c3c009b4a9557091dfd6f8b1f),(13,0xe635c8dd647959a46a91aa462)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_14 : PaidLane paidTarget 8 1 (pr_7_1_14.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_14 ph_7_1_14 (by decide +kernel)

def pr_7_1_15 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(96,0x6c81ca8b88ec6c9ecab3c4f65b9bd8d793d86e50e05e927b29ce5195c6ceae556f50eec6ceecaaecf7befd96e7b675e4b635e73655e4b61b9dd949bd9516559396e8db)])
def ph_7_1_15 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x32cb8fdbc7a5595672c60f883d91238b447d71ec5958a462abe138c49a2247c554514f1785e155fac367f5dbeb398d6eb99a1691cfe7f86d2b146717429e20f65b127b3c98a462abfafe10ac2118461185e4488f8949e2f27e5753178468f10bc80ff6cfd923757575757515b2b30b5235594293abadac9e2977e020105b2bb48dd5d43679316562abe10562168425094250aa88c9e2eac042d9fb6713d9c7b),(192,0x1a9a9a9a9ac8d54a52bdec6b1f26c9b26d596212c0e923b10cec29e488f422252f4629a9a9a9ac8d4d54a45126cd4d49b5136af23e617e377735355e75633eaf13bfc712fafafafafab96a72d2c597aa5a17a55733eac252a5f79113d529ddc95d44ae953d7d7d52e4bf22facbd7d505f90bd54cfabd9ebea9585feb07ab19f525c4f5f5c6e79f1b5636a4b99fc9c91bae6658f1fb5ac6b66d991f73964a7b85e6f87bc16fc65768d9db32b75cc),(192,0x18fa179becd8b5c8ccd9db66931494dd97a6a944a6cb4e96af48935b5f4d52894d6d74d10200c94d9d4b226b87447c8cbfca948f99020820b5608bce6bfe54a47cb1bfe5e75347cf9f208bc879c251f799df79f2551f4bd46a5628e581a84f86b561b651d946a5628f75fa8f3185a8fca3ca534aa39db28e2c6c58d697c6a95fdfeca5fd6affb1636d5f8d8b1b2afe354a462a31a8c6e58b943512a46c33b0a59237c893e597a5c789ff45),(176,0x42d185eb65e971917c2e29a9a9a9a9ac8d54a529b5f10cb1096076163b10cec29134884d0cbd18a6a6a6a6b23535529144d4d4d5410b475a2fc55ee6a6b8775133eaf63895cb5396962fafafafafac92fad0bd2a8adfab094a97de444b9a5b9a5cd573b9a6ba5f917d7d7d7d65ea04ffa90bd596fd5ecd68bfc4cff5f5544bea4b89ebea7cfeaa52527335e5f9aa5666b9949cb96adcbb3775fcd52b3349)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_15 : PaidLane paidTarget 8 1 (pr_7_1_15.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_15 ph_7_1_15 (by decide +kernel)

def pr_7_1_16 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(91,0x14975cab39554fe6d96a5f675a6f621e915c6b49ecb72bb3af2bb10fcaec6b64f6c6c8ae55a576365d71f74bec6cbae1a97d8d95d817a8aec6caeca73d5e96e907)])
def ph_7_1_16 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x40640820820820a252ff2a46c9ff315e753041051f3e7c92ff503fe8b5f7041fe7f79f59bf8ff62ff52e02be286868686c9286d13e1b8a34aac252a5f654b972c29614cb9503641a44f86e13e1a1a1a9725ea3567cbd469525fe567fa28686f94717294c34348ee95469494b16c5ffdfeff7fbfdfeca5fdc8dcc51297d172c458ca1b96214b0a4427f7fbfdfeff652feff6298be362993f1aa8b16284be2c5feff518d8b962c58b9437fbfd86f9e14a91a949),(192,0x4658886761449a442196ae464c993264ca8e7a197a36cf4629932a52b5d2f4441f914c9963ba999f56639972f4a8e93f9914c5e64c9932665232657da94a51cd7d938fb3caca972c6465ccb110cec298910864cca464c9932657da8e6bed1297a218fa364fc532654a5664bd1a07e7cbe299334775533eacc49f1cbd2fbc5fef62be2820820c8104107de7caf7bd8bb3de72d83e612c2129963d110cec2911e8),(192,0x3da74f9349401924e9d202e4a26f9cdf2512c5b17b9949cb972e5cb9c56669384e7a2d632a5cb110b6c2910991731ab959b366cd9b3654a542f09c5440e32c442db0a59221322e65994acd9b366cd952944e138a881c658885b6144a91084c5249969d3a74e9d24a894d4bef67a00d32c442db0a442584cd3cbd2a352fc8a64c9932d5c8c995294a39938c2f15952e58c),(192,0x345fd50b627a85617f5f5f593bfafafacac4eb35eb9ebebebea17d409fc2afd7d7d7d75575eb56ad5406edeb6f5f572e65272e5cb973972fcd56669272fc5e7fb15f15cb9f66c58b5c057c5872e44ef99b84e9e5f916cb572b366cd9b2a56b65f9dcff659b2a5295103cc8b36605d565613972fc8b66cca566cd9b3654a2565f838ffb2cd95294a881e6459b30f1de15733ea8c824939793174cb4e9d3a7492b2f4d5129be),(33,0x1aaa7c2fafafaf2bfd7d7d42fa90bf153ff0debebeb2f59153f9a15785f5f5f5987d5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_16 : PaidLane paidTarget 8 1 (pr_7_1_16.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_16 ph_7_1_16 (by decide +kernel)

def pr_7_1_17 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(112,0x33e8986e5b65156e7f85728aa27ff9f63660e05f266515647fd073af29b1ae929b2a2d366559ca25b28b4f5cdfd9b1b3ab9494395165539fe7328abb3fc6b8c9b5ca8b9956720f6c6a2aa9cb74cef)])
def ph_7_1_17 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xf62899f57afadad60b593d558dabd7d71b19dad6b2d3f6b6adaba7c285d1d3e17d7d4285ccd05a17da69fb5b5bcd1abc2d5ab64b26902c3686c9686d0d9356af0baaf017fa0a42f557cb3f5b4f85ea7cc1f66fba682a3ded277b1adf5ad0d3fad05ccd05027f5bcd6b54cfd682d5ab6b20506ed6b5ad96b69a9f0b9ebebeb6f5b7ae7a85f5a17cbd64e58572f0deb2f5913685fad5aa08890da14f5486d0a7aa4328614),(192,0x2af45598da2af4acc617e2ad01b40f62afcbf2e868dd56e5c9cba1f974afaa87e5dcbf550d48a34347cb4a1a7adbcb2a8e8aa0cd9f3535353535699ab8ac6bfb6362a63591ac89c6a9a9a865842a911095862d10ba184d20cd4d4d4d5a66a6a8aabf44c6a6a6b23592289aa0fa9e6a6a6a6a6a6a0551d5b3e83353553b95b621b7ab8e9135699ab4da66a88566a6a6a6bd5a22106b1d1e9ee2a667d5ebebebebebeb6b58debebeb2f597acbd7d6d2af),(192,0x1b646f03689f906cbfa13fe86cb4a26d56a865ca997286e587286e58650e54b60cc34668de06913e1a1b8a3b55d87d8bf36f294c661a1b8130d46c34343509f0dc27c34343659ac5273e133dc0d0d587d5317f540342796d81a330d0d0d0d9589f19a5651b197b3af1ebc6636947b8e7bc71038c8b78dc6e3318f6872d28d8cbe9138fb5f7198c4a6881007671b8740acc8dd57235351057a0acc6d2bab444198c2cf42b2acc55a3755cb3d795feba),(140,0x24ababc1e9826de20e20c24430908a3d307a60820b4c104104147cbcea68f4c11020095251417f634efd1d1820d56082d30410410410648e91503a345107a608208205746551041d3b95b62ccf571318351b0d0d0d0d0d0d0d95b56506c83434c63dc0d0db5ac01a6cb6b0686bd76b604f2c1b6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_17 : PaidLane paidTarget 8 1 (pr_7_1_17.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_17 ph_7_1_17 (by decide +kernel)

def pr_7_1_18 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(105,0x75e5363655728aa0bfc871af3663640e5157e7fbf65b98d9d798d8d79332af3db037e7361b497d94abd366545944b65176f1cd94593f52dfd66367572af2e65155e7f90e35156e796e887)])
def ph_7_1_18 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x22762cb45d8cf587a74cb4a2ec8bb74bf4bdba5e24038b469b645d650fd5e733264c9932d5997666bfb236332332332271cf06584c48886761cb6cb0e884398d6d5996accb5664c993264c99d228a28e91d4ee226686733264c996acc993264cc8c99332332462ea8634f32651697d10c8ba7e7e8664c99df2c8f33e6257465510410410465da60b8aa6bfb636041065a5138f4c10cb0911095862d08e484),(192,0x4080388b469b21cc6b919326759a46d6c36949351ee622f1b464424e2760ce30dcca4e5c8cbb9b18cb8cbe59179e45da516b1688b4393d61c81041041122cb5fc6d6f7b8df37bcbcea7e0455a0e2f642523d113b00d6e58eccacd9cb30ed63dcc45da2503b45a2c9ed8cd646a6a7a1588f758dada544d5d5f841163d89c4ec1a9cc6bb2ecbb2e52b2ec6661a987872fd4c3579868bc62cc3),(192,0x2cd9458cbf81991a117d8766cb9decc98703c2492a7a57a7a7a7a5a7a4971929bd310212ed20e1d0a952a574e9d3a74b4f4e9d3a65a6454da569abd3d219612221743128404842a574e9d3a5a7a7495d57e54c5745541af9d73daba7a7a74e9d2054a952ba74d9df4c8a85527186e65272e5cb93666939e45da2d62d116873963959b3673c7655651ee622ed1038b445a2c93633d61cb4e9d24b8c94d),(99,0x1ac6aecb5765abb39e3b366cd9d6622f21871a8759566594ac38d7d9b366cd96aecd9b366566586b32b32273116196112a4442e86251103884d30ecd9b365abb3670d5fe1acd9b32b32f6698734f)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_18 : PaidLane paidTarget 8 1 (pr_7_1_18.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_18 ph_7_1_18 (by decide +kernel)

def pr_7_1_19 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(111,0xaba8f6c6ca6ca8b8b6cb731b1af2e61b45a709ec368aa7c3e65135fe17d95672e9f86b605e892ff0a98d745db85cc6cbeca2c9f0dec6cc1ca245e1038d9d5ca2adebe4396e6cc6cbeca2ad8f96e8fb)])
def ph_7_1_19 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x709b5fb636f18d646b235353591a8bd8873c9b26d44de584f2445a075c3b10c7a114a166be89846a6b23591a9a9a9a9a8a46a6a2449b1289b508d49bf22a897d42b62f773535133bfc731cb972e5cb97399a4e791791638c8739339b1e63972e5cb972e5cb993993996944e22c32c24442e8625116b10996372e5cb972e5cb9732cd62bd633dc72e51732fe0658e331cb9f3bb9958ed709),(192,0xa39a4b893475f4d52acb2a9ba534409c3b26b87445d9176d22d32d32459b4ad3a74cb48ad6b74be5848894202443168445a2c45afa2cc2d22d5a74e9d3a452d3a45e1785a7a5ec8bb22c5245869d22b22cc6f22e176bf6c6c0cb4a04119706408bd8c73de7e072c2445a11c910c7a10c61020c85a4540d560820822902088cf312374f102098de4456c7eee0822e77f8f915294a),(192,0x1684cd4b13e5b93735ea2494d72caa6e94d56c409c344d4b5911f29af5222f35aff95291f226ff972d147c83e5e75347c8bc87946c4a29e53d5a2f3f2fa28f945147c83e5e7531791790f28e128f9f79f28e6a30698caf5528c65295695a05f98ca55ad6090f54c645281bb5ad6d14ca7a1ac6bd6b4ad6b069fcf52afda20faf15653406eca42ad0e6a3399cf1476c5186a8ed8a8cf54794a76328dc664d),(112,0x29473d23eaf47cb5295a4d7a28f96a52914748b03e93f2d49a49e24f185c4e27acd7c4e168c4caa95b89865881d898ea692218037e935e8a948a3a44d9f52948a2a50228c4d1d63af7526a270b89e2ecd2d7ab3335cbccd739a4e3e85ab79b023)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_19 : PaidLane paidTarget 8 1 (pr_7_1_19.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_19 ph_7_1_19 (by decide +kernel)

def pr_7_1_20 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(102,0xae5f17d8d90394cbe3fb2a2ce7f1531b2fb2a97c6f65b92d8d792d86e40e559e37b1b2ab943bc4571b2872897c50e3655728ce4115cb68967c36635d10cf84cceb4cec6abad3d4b74f3)])
def ph_7_1_20 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x35ad44f870afea1781cf645750b240d4340889ea83ae1d4d25cdd734b9dcd35ad1b5ae184bfc71d4b44afd6b8724fe21a3500d6803103d3dd7ae945f5ae1f0be073df03b3795fcccd47335ce6938fa16ade6c08f2336d9a4a224d657c9253512a9ba5344204e1a6d81c3a68b5f8a56b235f98a52b59afcf6294a90f5550ab5949ab5ad649e8b5e93cf2ce68a4f144a4e16acb0938cb09a48862eb),(192,0xc6d6b4e588dcb326d6b49311a2bfa32392cd61241f41accb09ea90e84d243a22e709a33a36b423318da96a29fd6846a4f98dad6835a11e43e8a2636bd7520fd684722e8e6107cc97ac9cb0ae5e8dad682ebd7d65af5b357ea4e6834d3444f548650a42e85218535ad1b5a0bebebeb2f5d7acabfd7d5abf5297f9ad6835a0bebead3cc4f5f5f597a85117f5f5c24f4f75ad397c372f46),(192,0x442e85349110c26b5a369066a6a6b23535353535440d4d400d400d40aa3ad699efad20cd4d7b5c32d52fec676b4acf5c736c5a7f09cf5bd0b42ad2c80dd892ac9b64bfb38ddad289f52ba6c4cd3e48815b4b25cec96416b441c9c4fff1bc6f6b4af7a95fd7075b2a7d55fe79d4c5e0587fde6d1f642513c80da07add6b465695ebebeb2f5d7acabfd7d7d7c55eb5a05695ebeb62ad140dabd7d6d6),(172,0x68ce8dac19ccc6d4b52cfeb0622f3068d4034008818dad685efad60d1cc0319c21d7ed8d8132946aa47d22aa17b14e7bcd5572c45a11c89110c7a104098ca508d54a318524459f5294233cc4a509174798c2b63cf75291aa2177f8e86b1ac6bd2b489a8568d4c41d5a3ac4f42bd15475ad5b56d1b455078af9a9ac8d4d4903500cb11a)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_20 : PaidLane paidTarget 8 1 (pr_7_1_20.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_20 ph_7_1_20 (by decide +kernel)

def pr_7_1_21 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(98,0x16a7b675e4b635d39e266365f652af8bec6cfeca95f17d950bf8d6cb739b1af25b0dcf6c0bd26cca73c5c736365f650af8dec6cbecaf9fc6f65240e545dcfc5363572f2a96e9fb)])
def ph_7_1_21 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xcb02b76d22d36b595b32946aa46d22aa15ad6237e588d4202244431684156be8994a11aa948a22922acfa94a122257ebc48d9116b1052acad8ad8dbd5fd8da21eb44372f1c6d2b5b443917e38d9560d10f1c6d6d46b4843b5ad16d638857a89a95ac4d71c441d5e31a8c6049a4831b5ad5b56326d660c95f39a392cc240d4032c65d65874269222184),(192,0x82b10b421284e31094a11e8896d7fd78200875c3aad89042d084a11aa7531094a122889145e753f200cf444ada22c7c2b0b47b8927f9e9b4a353d0d2b0b10757eca53b1ec4c2b30562d182b36946a15ff514441d5a3942bca7b63d489a4396b3ab36d5b46d58876c0f69662b606a0196235110384d2444309ad68da21e38ea5ad67f443517e21a3500d006216cd688703d68876),(192,0x440e1349110c26b5a3698766cd9959b366cd9f66b5a0d30ea1fb366d91664c381eb4c3b366c498dad6adab1996b2874af9ccc99919324e3a0ccb1975961d09a4888610c99332334339993266464c993264c6d6b41aa1943e64c98dad69defad50cc99cc45ad1b523cc14b5a767fd9fd48f45e2c148c556d6d48ed6159c2d663b2fcf4da85a946a7ae4ac2c41eeafd0159ec59d0b),(115,0x3b0c67618d9962f76190df31ee4873879a0c6cb6b5ad6b593c66d2bfb967c787b9ef1e446e58f1c65b2592221847198f63494dfe95d2e32440915e571e5b24364cb59b3665665a359b30ed66ccacd926da0ccb1128)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_21 : PaidLane paidTarget 8 1 (pr_7_1_21.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_21 ph_7_1_21 (by decide +kernel)

def pr_7_1_22 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(89,0x6e67645d3871b2073774fec6ceae25a50e5b9733af26635e74cabcd6c3735b02e91d8d9c39f3e9838d9d5cf3a5571b287277a8feceba25fc53635d3cf954b74b3)])
def ph_7_1_22 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xcb94372c3953358aced7e130d906868686d561a1ae4f86f93ec9fe1af9a3e08afeb5f84cf70343651e1a1a1a1b290684f28fdf3034661b84b89097fec57fd7125afe2b271d2b039322a4924d68363e080650dca8e4cb95d9532e5872d6e54c758ab18af1963c2ff1b4ff8af1c5c5f882018854f10c4090d25fee4c57df7271c0e4fb26092fa497497d2b5967c79a20fef1e446c78e2d0a8d409c6eaf9ea24929a89571e971922102456e3b03874),(192,0xf57cf547ef21a5414e7fd3ffc27983cde753f7a3ec84a65356db4a3519461b20d0d0d0d0d0d0db5ac0631ea8c3434d94a76518686dadacd7f52bfebb275fa56a529465492e8e4b3144e27a18aca1b961d1961d089348886114654a5286b464888bf45d3fd2b52948a6be8822958d6a5291470351907e25635a92dfa91ccc641b2fe84ffaec1d7e13ccd2b035dd8690bf20d0dc0d0a7c9c8d7c1b5faa3f286e50d94b2e57654),(192,0xdf2ba3357caa3a56e95041902082092008021168472652b9637612221844748a913d7f4772f83204104104104104104001040110040ad8ac03e5575fe8e7ee551041f778628ed9b860dc73986c272def1b29b2e5365cb42bfc36941b96730f72deccaa3ca35db2936057e498f54764d0d2ba49244096cb6b26ada562b47351cce63586e19ccc3dccc46bcb65ccb946b498ad6c49),(173,0x7b1ed798f7083f9657e541c60dff855a19cf79cb7e0c7c5a3d02cbe4862b62d6ad7b6bcb7fb6d59585b695ad85b99e2fb1ac1e2d3dc597fe1f68b5b296dac96b5a1b459d8bafd91b6641be63528ca925d1c966289004032db2c3a32c642444308a32a529512e8c912e7d1037e635294882008844ba8110cb2380fe18cc5d4a47301c5675fb15b6e95)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_22 : PaidLane paidTarget 8 1 (pr_7_1_22.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_22 ph_7_1_22 (by decide +kernel)

def pr_7_1_23 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(86,0x6cfec4de97d9579cd8cbe9838d9fd81bd2071b26b8fba6573d7a47665f3a65b93d9d797d8d79ed807e74cabccecf5e6a4cc6ceae65a50e366570f7a2a96e807)])
def ph_7_1_23 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1e79d4fd98f4f2784e71cdad6b60ebec5b6cb6959981ed2ccccf0021e08b445ac65b658b424443098eb156386f96bcbf8cb16e7f1437e5a1cfe38c4bf104031ed780621885ac5b6b6b16d8bdb1b658348b4dad6b190df3026f5b4a46d22be15ad679f931f168404cb068488862d08204c61691518c29235cf98c8a212f119e6245e9e24631e2b780c63591b60b8ade),(192,0xa9f871e9e12393c270825f31ad7fbc9ee6f8c0f9c95637e6f0bc1bcf799bdd8f83591c9e8347b42d6107e57fe36bca503eb257f5fc2f00f3de6eeff9f633db1f1e6c8e48f47a3c2104b8846108c61791268835e227f5fcf30f563d0048e4f0905e7e5f122245145e753f22467a22f095b47c2d0b4a455a454a39c4b8289945144488463ef3897f28c33d1f23849bde10bca27f8b0429e7f79f1158cff),(192,0xb6584888613358acb1b993972e5c8cbb972e5165afe07b8dfb19ee3972e65638b5b5ac716c72e6c4bb375fb236cc8b6afa94a51933291cd7d9933232becc938f83cacb6cb0e8cb9961312221843264c99948ca8e6beccc8c9932657d9932651cd7d10458df8aa528c99cb22c0fcdd7f15596fd464ce622d5aca56656295ac3cfaf3f995e624bc5958b0408fb65653b5ad61585e4448b45f113c6ffcf3),(185,0x167566dab18c64dab46d8e68da5984db419975962071961349110c268ce8da8d39ea5a3e7cc6d46b4bf5ad018da8d687d1475a8d8198dad46db2c41d46d24d4a39a4be91328a3a451451cbaca8e5d654d24365797fdd6a35cbd46da56b23e5ea36a5f6757f6047cbd46a28eb2ead97cbd246dad0dace5cb9939939b58ed96d29cb9939197724d9161e89445ac65)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_23 : PaidLane paidTarget 8 1 (pr_7_1_23.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_23 ph_7_1_23 (by decide +kernel)

def pr_7_1_24 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(87,0x41e983847e73665f3e65b92d987e73675e4b63afe7cc35fcf9887e67635e73636fce6cadf9f320f64f98d9dd807a5b656fd2db2dcb6c6bab4d6c6cfece5fa2a96e8fb)])
def ph_7_1_24 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x2d3c488b5ae07cf42bd6bca27a2c74a3d4b5afe7c05fc2af4a3e97eb5a0f157a51c871d7b157974a3b5ad676b58a56b14a39d1bcce39cc2713dcf641ad0e8c8c16b44a36afc924c6d12a51cd25cc95d249220f2636712e1d1ce39b5ad96f2eca519551bd1b4b144d95b0f65d658b58cb6cb09110c228ca94a551bd19237cfa3e5a94a46b5f4411137fcb529146daf2ed6d6f2d4ab65b1),(192,0x14a959b366cb81d8a881c65844a9110c238ce71e94e4d969d3a74d82c80996122218b4239318da53b258eccd20e096e0232c2444308e33b2ca94a963b15a41c1011961222184719c574a715969d3a74e90d20809961222184d0b56d58f42bd42fca6bd13d915858b1eafd1a8cf6ecf7961349110c26bc8a5a817d10af5e465e20ac5e7ab),(192,0x21349110c239c7a538991571248ab7c5cf472658488862b610c63694ecd93972e5cb81d6f45ac65b65848886134671eea269b9af91571ec2c5ef0eb8772c269222184d19de352952b366cd9d03aca881c6584d2444308e4c635952952c7629c0ec8546584888611cc9c9b4a7649cb972e5c0ec8b58cb09110c238cecb36652b2a),(63,0x1d3af9533b455454ae9969d3a74e9d3a74e90036c0f4348020157154769d309b608ef1e9279a5af963b3340ecc87465)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_24 : PaidLane paidTarget 8 1 (pr_7_1_24.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_24 ph_7_1_24 (by decide +kernel)

def pr_7_1_25 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(86,0x971532d0bc7b611e99d9974f6c23f26665f2a65a9bd987a4765b91d9d697d8ebe90386be903887a55732f9932dcb6cc3f2a675e47635a4f636f4c1cadf4552dd057)])
def ph_7_1_25 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x380f9fe871a3ad164138c47a24d657c4488f4910eb8751ce12685a5394e71bbc7a7295a49b2549138279fe84d4745a22c8209771985a4d5129a2969d3a74e9d3a440201002059c764dd3a45604339319dac518ce9630be63664cbdda400d26f81e8487008031a31d8ec0472ebf865595294a74b285fcc5294ed201e0504870080c74295190ec04),(192,0x1ef1a94ab3655103b78e15a5459b36719c98cab2a5294e9670be63294a70ebf806329521eaaa1463429518ec73972e64ed628c673272e5cb972e5cbbb5fc0318f71cb9345a98d18e72e61c73b75fc359b366cca4a559959b366cd9b365cdafe07b14a559b2a881e3a1456fd5166cc390e138dd5f126889112224947223848e104b99c6738c6726bb37492e4a922),(192,0x38c924e5e2718bc2aae47fb92e325c4b85e6fb9d9bcafb9c7663b1d9ec874478e1d0e766b897255c492ef5f3fc8e4871ba1ced66a8d9ae64e5cb972e5cb9704be0194df98f735cb9345a9ac68b66b973670b5a3693452d48be7a7ba4dd978bc24dda78aae87545cf5dad269eb84e76b46529ce31b4e52ace39cc763b3d91e388cdb45a35ad194ab32b366cd9b366ceb5a0),(100,0x3ebf897e0820820820aaf802019fe80fb4bfc7b820e0bc0ce4364ecb59d96b6602bdd96b58f7243e23cd94a76b5ad6b6b3752d18bf9e3d66bcbf5ad07bc7acd3a7c87af7ea241f9e38d6b371d8e1689512e31489517c9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_25 : PaidLane paidTarget 8 1 (pr_7_1_25.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_25 ph_7_1_25 (by decide +kernel)

def pr_7_1_26 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(105,0xd4552dcabde0ec6b4cec6cbec368ab27701c64a1ca2a89dca675a6f63647655d45f6367b6545d9c37b1928728770a98c94394670a996a7f65ac6c5763250e65c54c64b2a96e887)])
def ph_7_1_26 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x717faeef8f87bc3afed7b6bfdef7b4df83e137eeaff97fec57fbcfcfa9fbdf4f397f91eb8f341bd6f27bdeabbf82dff5bd6f5bd6f781937fef783d5be6e7fa71f0688b422444ce2b612c3afb5ad46fdad996a37f6b666622bec46f807834383eb85a2d164b45a2d33b40211bf497f86ffb9f797fc2f857f6bc355f0d97c2d62f627bd8aef60ddfd7fba7aff77f5fdd057f77741041041041041ad77d7c0010d0e0086ec6ea6ea6ec0300b4bf87804),(192,0x14ad6b4df85c4caea166af56e2646f04442578992ba5cee69ad6b5ad6b5a537e170bd6ad9fd6b42afda7fded6b75e156ac4e169ad0376f789c2e26ad98c636b493457f467367fa4f05f31b5942fdd16fd2798f98dac90f9ef36534691d093875cd270e4d18c6d253f94f98da987fc5f8a3cc6d283d45f90bfe3eeb7705bf8999bfd6a270afea16eacff89a0bf0b85ea16caf719be01e0d022c2268e4d23876268eb9c4ee609af8ff2cff8e7f442fe95fe6fc340e2fc1cdfafdf46f7),(192,0x6fdeb7d5b7a6318cec77f5bf6fcc67017fd6bdbf31ac3d87bb7ee82ffad2c7cc66eff61f3bfc7bcd94d15a8e8ad871cbd6c390c631bf3ff6df9dbf319f3fee1fbcffbc798c0efe9efb9ff42f3af807eb5a559f596b5ad08bf99ad69a9fba7f5ad7b35ae67c87aaab9aad64b5ad6d6b5ac2ad4a56b4639d1bf1279ac3a7c949ebc93ed273ed112e7734d6b5a36b4731af5a7e7f0abd6b554fdabf5ad78abd6999f21cbdfad4fbd07a4cab449e24c985c4f5ad6b4a),(146,0xb58ed92ebefb959b9736359acf2de45da2c7119566911085be18b1c420bcdf70e270ee1dc389c3b8770ee1dc3b9be2d2eb215856b0ad6b7d793b5ad6b5ab45e6fd6d6f82dfcafd5b7b5b7beadadce79ab4cf3adf35a2cfbdad707e3d5a40fcb15b066f8839717bd958a9dfdea17fe577beb37c4234ebcc2cade7acf17bcf23e28f8af6c1fca7953c5ec07e4eb72b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_26 : PaidLane paidTarget 8 1 (pr_7_1_26.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_26 ph_7_1_26 (by decide +kernel)

def pr_7_1_27 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(151,0x1a8aa7ebe5d8d4552dfdfb1a8ab73fcfb1938718da8e6c6a2abd2bb571927b18da2af9cc6a2a958eeed8c97d8c6d157c5b1a8aa5a3b9763260e31b455f76c6a2a942c371f635154a1bef79db1a8aa50dd47f17635154a1be8f2b63250e306fa2a957bcf3)])
def ph_7_1_27 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x876b824202476c0a2347db8bedf0d7ffab69b9afe76efd0488248ed8817850dffe1637f881102210b9bffde6d5fcfce9b9afc8bce2f3dc0e8bbd8bbdf6c40bc27aff17840dfe088110854dfe6efc10723d3735e2c116bbf263162ef700881815d7f8b162faffc5884226ff7363b3fbf96cb1b972e5cacdcb9724dbcaefec67b8e5cd8e2c6e62d95678990e61cc3908b472e5cb9b3fbf98e5cf8ffb945e7a2c71196d95222184),(192,0x1f30f7e63f3e7cf90f3e429bf21e7df3040f29e7c9abe2fcf7b5afff7cfde179bb7fcf8d5f178bf3e69bf2908089028ed8ef7eef7ef7ad5fcf83c84d7e436df3570f0780104840481476c418fbdfbbdb5bf36fe8eadfc5e2f46082082082082082083eefc22df0410a6f161e5ddfdbbf040c5e2c1ed075dfe2fb66bffadfcb7c6dfc5e2c11020820820820f81a6fca42022476c0a3b717da96f82082082095be0084d78b0040136c010),(192,0x3c9e622c45f7bc082082083ef3ef5373583e5213c9db0911163def3ef208208325fc1f79f797f7fe7e74dcd7ef3e7c822f21e521355d3c91e63b613c902888bf3877cb7e75bf32df9d6fcf3df96fcfe7f6ffcd3df8537f30f3f308b7fc95a081ef9e47c8fecf6cdffeadf7be791f23ce7fef537e7c9080891db19efd9efd6afef71bfc135f832387829df0f0020908091db105b9efd9efe6b6f98fcbdbfe7c9dbfe7e7f3),(157,0x7bdef79f79b57f20f9f9d37358bc8bc879c5a426aba40a13c9db1063f58c15f7c104107deff7e6f79ada6e6bf9822ad08b7d3c909aae91db09e4814458f1df04104104136fc082083dafe723d3735e2c408810052131691db028ed07b6347e477e2820820820820fbcf87dff9f7bedf062d373582083ef3e7c9e8f277bf07b418)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_27 : PaidLane paidTarget 8 1 (pr_7_1_27.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_27 ph_7_1_27 (by decide +kernel)

def pr_7_1_28 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(110,0x64cec6cb496c6a2a958f63c3d96b45f65ac6c4763257631a0bf18d997ca6cb737b3af3fb1af33b0b7b24f6301e92d8d569bd8c6a636345d2fb1817ea2db1aa2e3bb1aa5ff20b6c6a2d3d4a1b8fb)])
def ph_7_1_28 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x42022476c40a3de277fdea77cdef79f03ebf7fe1568ab401dfa6e6bf9e5be90284f227923b620b43de3079f183176ae6f053614d853614d802220ea62dbd99bdf85e11a6b9afd6ae2c5fbd4dcd7e436dfc5a42040a20508248ed8817bde0f3ef62c1c5fbd4dcd62f21e45e716889eef62ef69defbda8dfdeff7fdef381ffcdabf907cd6d3735fbc8bc879c5a426aba47984f240a3b623cb),(192,0x7d6afe17cc0bdffce9b9afcf9edfab7d3c90284f2426aba7923b623c629acd35f85e453efed5fdee37d3735f8adf81440a104908091db102f001bde60ffef793afff0391fc8dffe17801df17a9b9afceefd0489e4cf684e7b8ac5ef7858bc5fbd4dcd7e4576fe2d2205082412476c40bdef79e7fecde0fb17ef98be611efe9bb37f9f1dbf8b484048142793c91db10617bc2f2204107d4dcd7e414),(192,0x7bd0effbcb6fefbf4b7e6dff07a3cc1ffd1ef6d7f9bbf341bdef53bfef789dff78140ff8effbd35fbc36fa0242792123b620d0001aafaae01aafaae001aafaafdefc00029b9ac000003c2f0ad5c40decc2f0080116ab8b161e0a6e6b004441d4137b137bf0bc897dfc07ff7a9b9afdd6fc0a104908248ed88118e7ffde7c607c01fcde17cc2bdffcfd4d9be6d6fa0240a13c909e48ed88378def1fbfdf),(119,0x5ad6b02c17c1fc2c7af0000048fe000e1fc02d675705b0705800044b7fc5aceae0b60e0bcb48fff819df0c0c08848899c2024645aceae0b60e0bcb71bfc0cef860547f000c0c088ca09110c202416c7bdef507f07c41ffc7effc8effbcdefe6b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_28 : PaidLane paidTarget 8 1 (pr_7_1_28.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_28 ph_7_1_28 (by decide +kernel)

def pr_7_1_29 := paidRows 18 [] (Free.huffFrames ps_len ps_syms [(124,0x6a20a1c6a245f52eb7c731a882071a8b27ebed31a8aa5b955be798c971438c955c64ba2a95de6325a57635154a177de0ae3270e31b4552b8f0f63250e31ef45529f78e63454c6cb8a1c64aae365d154b63cf3)])
def ph_7_1_29 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x17be3f8b16f1ffc828320a3c828c5f68a050615bc230bc2c5fad4dfb16909091db1028b8ff638ff628fe21ff43fec7f0c8fe1e1fc163fd8dbffabff5bfdabfd5bfc305dfb5b2d931ff223fe5b3a3fe587fcc50ffe0f73be01a1c3238645a3132323267900982ef96db2d831fcb423fe5b1a3f96987fcc90ffe0f73be007a191c0b62d01943132323212d804cb65b333333333c1e088ca195222184),(192,0x891111dab374feb2eb34f7c104159b4c104015983d3dd0dd0484888c5c476876c62e1678b59759a7be0820acda608200acc1e99500401059acca82422cd22231711da1db1a38b5a53fda7f2db0a7fb616dad6c2dcc24ff6e4ff6f169ee527f44ff68b5b296c5ac968b45a12d8b2784a9fedef1a7ff1ee7993f95d4ffe15696cb7ec4ff024f2658f42444305b08684fe6f58c6c5d8c6c5f813f8ad611a9b),(192,0x2d61785e169d28b41422d0508b41469ed140a2c2d22458917a45a6da5212123b620516d37d17fd37e945d9176b6915ad6484848ed8445a45b7567ba19ff77777565f75660820820acc1041ad70041059e87004375376375376018063c3c0769559e8fd3f952a5565f46b3041041056608209200820b33d0040aa15804599542b00c031a380ed2a5774a952bba541041041040104840),(84,0x637bc630208208208208bc99fc46a6c5e8cfe2041f20a0c828f20a01ed140a0c2f08117810440fa9bf02909091db102845d917645a2f4e9d3a74e9d22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_1_29 : PaidLane paidTarget 8 1 (pr_7_1_29.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 7 0) p_6_1 pr_7_1_29 ph_7_1_29 (by decide +kernel)

theorem p_7_1 : PaidLane paidTarget 8 1 ((pr_7_1_0.map Prod.fst) ++ (pr_7_1_1.map Prod.fst) ++ (pr_7_1_2.map Prod.fst) ++ (pr_7_1_3.map Prod.fst) ++ (pr_7_1_4.map Prod.fst) ++ (pr_7_1_5.map Prod.fst) ++ (pr_7_1_6.map Prod.fst) ++ (pr_7_1_7.map Prod.fst) ++ (pr_7_1_8.map Prod.fst) ++ (pr_7_1_9.map Prod.fst) ++ (pr_7_1_10.map Prod.fst) ++ (pr_7_1_11.map Prod.fst) ++ (pr_7_1_12.map Prod.fst) ++ (pr_7_1_13.map Prod.fst) ++ (pr_7_1_14.map Prod.fst) ++ (pr_7_1_15.map Prod.fst) ++ (pr_7_1_16.map Prod.fst) ++ (pr_7_1_17.map Prod.fst) ++ (pr_7_1_18.map Prod.fst) ++ (pr_7_1_19.map Prod.fst) ++ (pr_7_1_20.map Prod.fst) ++ (pr_7_1_21.map Prod.fst) ++ (pr_7_1_22.map Prod.fst) ++ (pr_7_1_23.map Prod.fst) ++ (pr_7_1_24.map Prod.fst) ++ (pr_7_1_25.map Prod.fst) ++ (pr_7_1_26.map Prod.fst) ++ (pr_7_1_27.map Prod.fst) ++ (pr_7_1_28.map Prod.fst) ++ (pr_7_1_29.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append (PaidLane.append (PaidLane.append (PaidLane.append pc_7_1_0 (PaidLane.append pc_7_1_1 pc_7_1_2)) (PaidLane.append (PaidLane.append pc_7_1_3 pc_7_1_4) (PaidLane.append pc_7_1_5 pc_7_1_6))) (PaidLane.append (PaidLane.append (PaidLane.append pc_7_1_7 pc_7_1_8) (PaidLane.append pc_7_1_9 pc_7_1_10)) (PaidLane.append (PaidLane.append pc_7_1_11 pc_7_1_12) (PaidLane.append pc_7_1_13 pc_7_1_14)))) (PaidLane.append (PaidLane.append (PaidLane.append pc_7_1_15 (PaidLane.append pc_7_1_16 pc_7_1_17)) (PaidLane.append (PaidLane.append pc_7_1_18 pc_7_1_19) (PaidLane.append pc_7_1_20 pc_7_1_21))) (PaidLane.append (PaidLane.append (PaidLane.append pc_7_1_22 pc_7_1_23) (PaidLane.append pc_7_1_24 pc_7_1_25)) (PaidLane.append (PaidLane.append pc_7_1_26 pc_7_1_27) (PaidLane.append pc_7_1_28 pc_7_1_29)))))

def pr_7_2_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(128,0x6b64aec636a2071a9ce55f6ae35154b7f0ae35157372d1c15c6368aaed5c64b8cae5b9c39d79b5c6bcdec83d93071aad3ab8c6a657192ea26b8d4e78eae3545c40e3552f2081c6a2d387571a8bb7a942cc38d4552a4f257)])
def ph_7_2_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1110c2888956aaebe8ea9a9a9aca46a6a6b8b0003502a0540b9c0002aedde22186221851112aa0cbdf8b41b96e5b96e5b97293978bab541cb72cad8a847b67f2d0755d9d483aa7b7500559bbc44444430a22268d07550765d9765d9765ca565e8d075651c2cbb2cae68c23eb39906a41d5ddba802a90bc44444430a2225ad6b663f5fafd7ebf5fafd7ebf40016d8000007f3830b8006802cd7788888614444),(192,0x63de2222221851112addb8763ae830452902082082093b000c5802009b6008021dae08f7617c5e73f11110c28888f6ced83bc5aeba0d33f08e08329020820820820802008020081500002a10f707be2da5f88888614444db7a33cfc75d07fdfeff7fb297f7fbfdd1e8f16a8e1fdfe95b68f17877368f16477300158dbbb9dde2222221851112ad51d7d1d5353514a46a6a6b8b003503d03d003b81a80055a17881d1d),(192,0x1d62a0ee45cc573651e1d93de9ef11110c288895efd19e7f55076652b366cd9b35429da9766ceaaeb001d55eef62a11c45fc7a5296a86e1bab22f11110c2888957475506294b4e9d3a748013bd21a4090e170242ab13d5117888886144447b7a3aa83aba652d3a74e9d3a40031de900002a04f702a15566f5785e22221851112bde3ae5efd1a0cc99948c99326475c3172599325734bafac002a99fa3dcda5496a5d7),(192,0x3de0c61e30e465e30e36ec300c4fbc444430c30a244618ccb32ccbc31d0cc6e8ea31d0fc63f6638650cc743919663a186de860191f78888861884488e768ed9dea3e8e9de2f178bc5e8c10410419020820820820820e3b05b608206c587997b8bdcb9fae7e22236bdad1051fed84708e99f84704104104104104100004000010027b8001738073dd9efd2face2218511136de8ebde8373293972e5cb9aa0cee1dea3b972e7b7b77c0),(142,0x3c63126cbb57bc65d54d00f26838090d21ee27f57de22221851223d9ef0bca63abc65d5fd7f3e000f20d8e23fc3c1e0043c5f7f373f11110c28911863c8d0c73198e3631d586598e34c663f163846fb23779e34c71a638da3bc6807f63733ef1111110c28911998659966599786361e7a3abcc3)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_0 : PaidLane paidTarget 9 2 (pr_7_2_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_0 ph_7_2_0 (by decide +kernel)

def pr_7_2_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(140,0x1a8579077635176f5f01c6a2ae6fe038d51b5c6a2abd2b1c51e326d71aae8aa5c1f0f631b1bd9d79bd8d6d51ad8d51641ed8d45a7afbf635154b7f7ec6a8aae35155e95371d718da2aba573ada3071aae822b8d51610396b5154b47257)])
def ph_7_2_1 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x79f21e4fefbf7ee7dd5f1111b5ed711a57799818facb47ccccd4bb52fca5fa71d4b90ea5a94b5294b5296a86e1bb175fbc4430dd775c4695de618f33582ef0c7e92f5a4c792fdd8f25c8792d525a9525a9525a8c5e7ef11110c375dd711ef0a5df8498feabe7effe1553470006c7000000000001fbf7de213da7b8614488c31e66abb56619799be0f7b5de6f9d9b42f9a00ecdccde7be6b9cdc4778df788888614488),(192,0x307e5dedd400e5f97980f8888888614488b1df6fb7dbed8cd983b1cb7e0cb1e30e57d95f72c7ccf6300c407c444430c30a244458b7dbedf6fb7dbee60e2e0fca62c55c7bea9f6e3a98b3375316fb2bec94df6288dd4aa01e00f88861884488cc1c5c1df6fb7dbee60e2e0e2cb7e5383f1e38645c1c531ba94aa57d95f7071699d4019ff78888861884488f7bdaecc7e671fcf91c7f3e7cf63f9bdf08ffc5ded6398fcf9f3e43cf9),(192,0x66b5af6a4bcc51b4a92d46732c1f1111110c28910296e5b96c52dcb72d8a5b96e5b5c70000000317000004041f539ae6b888614488f19bc7983bee6783c72da97af1ebc600ef1e9567c70dc379c0f88888614488719bd83becebf801c60e0243487849fcc0f88888614488f60566f5f675fc158006f7f3d0d01a87a81f103a3b110c28911983f2fcbc1e0efb83f2e5bf7833cbc1f97ecea),(192,0x16e1d39b28727e96e3339803221f11110c3108889895fafd7ebf5fafdc21e10fc44e04fec2752fd53e42753993782779ba98afd93f64a5fb9a3752a087f83e221862111130878437ebf5fafdc21e10c5b50fef2921fa89c33329e290f1c6ea52a93f64fd21e7add4018e0f8888861884444c31eb07ac1e6618f5837c7000fc700d000055dc0014001a000900083e60f88888614488d6618f07ac),(93,0x5ad85b67ee6583c00180fb70000c0b643e207476221851110b48784321bf4862da872d21fb89c0b70d9cc43510f2b9d40165e6243e2222221851111fafd7ee16e10c5b50e5a5be6270)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_1 : PaidLane paidTarget 9 2 (pr_7_2_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_1 ph_7_2_1 (by decide +kernel)

def pr_7_2_2 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(118,0x5b9b5c6b649ae31b512ef1a9ce41ba3556f57a53572dc9ec6a2a97a789de75e6f635154ad3c75c6b68dec6368aae15c6cb8c1c6b49ecb737b3af27b1ad93fb1aad22b8c6a6f6365d44571aa2caa56387b)])
def ph_7_2_2 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x53bc09de1e08fb82b61a43ca4f6f1788888614444cb24cb486fdcc16d43f83d25eb3580198ef7369525a8ce638bc44444430a2227adef10dfb57f5fde000f06470f028b878010f343fc3cfc444430a2225ad6b610f31fb999960f0093878349c00030302d50fc517f11110c28889eb78b626fdabea7787802a9e8773868000d43c50f881d1d888614444),(192,0x3783cde82dbd87ac3e79f5e7e22236bdaebdd7bb5ad6ccb5b333209c2c01a4e000000fb70004db805a61fe2f84bf113399a22209438943a8750e250ea1d43a8750e04e0000000000000b5ad711110c2888962db610dfb98ef29385bdef593e5b45cd99ae6d8a8f6187c444430a222616dac437ee6782df1ff94bcb67dfc7a5296ab3686e1bb743e22221851113c5beb7887f1fd9fb56adbde),(192,0x4a70000000300029dc03ee001a000900423c11f11110c28889accc21eb335ad3bda52d56cf1e94a5aace4370de7c3e2222185111333443d10f3333443f2708a7000a700d0000280034ee001a0009003c3ee1f11110c28888e52716ed670b76b0b62db85bb585b16c5b16c89ed60b0580c9f49ec70f8888d97d97af75efca4f5beb272df56fbde2dbdadc8f91ef4c9cb6f7d84fed27),(192,0x14af792fbf9f4596fde7cf9045e43cf971fede7e2222186211322e46953c6c58d8b1a3378d52bfbfdfeff652feff7fb91a7cf1b1636f9e362c6a0bc6a95e8b0b8df46e0e3e2222221862113def2cdfd237f34dfd14d4d4d4d4d4d4d646a6aa5294af7909fdedc73535355295d8f6c7c40e8ec30c422616e66663bcc3777bdc3735b3345cd99ae7331de223e222218511130b7330b7330b73086e14370),(128,0x191733669f354accdccd73293972e5cb9766dddf354a766e66939e85e6fb3729de1e3e2222186211098a4a68d3a6a944a6929b2d3a74e9d224d2174d529c9a0f74d25345b50edae9a2025c9c9dc7c444430c422139ef79f79ea7f2a57bc832041041041f79179f3bf9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_2 : PaidLane paidTarget 9 2 (pr_7_2_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_2 ph_7_2_2 (by decide +kernel)

def pr_7_2_3 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(123,0x6a2c9fa96ee5d8c9ba355d155e7baf63251be31b455b9ee95cebcdec6b6a8dec6a8b209ec6a2d3d73777ec6a8dd1aa2caa73dd7b2d4aae75a55710f4dae35b46571aae2ab8cfbc5d718da0bae3539c26b8d51757a5257)])
def ph_7_2_3 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x64c993329193264c9932a5294a5139e69be5e3fbe6f14c99529424fe27c444430c4227b66fe89bf969e2820820c81041041041f79f34dfcabdf37f3ef613c58ab8e0820fbcf9627d13cf9fbe7e2218621122b53c5feff7fbfdfeff7fbfdfeca5fdfee04de362d53c6c5a9bc6a894b162c549bc58bfdfefa3509f04f8888861884485c2f434f0bb1beba9e1714d4d4d4d4d4d4d646a6aa5294a6d7f7bc6a6a6aa0027fe3e213da7b8618844),(192,0x2566cd9b366cd9b3654a52b434f9e4e4e7b2cd952943ef8fbe64f0a7c4430c42261cdf22e604decd994acd9b366cd9b366ca94a528959be39393737cf659b2a52809ff1f41ff27c4430c42213b37262924e9969d3a74e9d3a7492b374d5137374d2537c44e04fef69d3e4d0a7f27d27b93e221862113534f9d37c8a64c993266464c9932654a5195289cd753e3e3fa29932a52949f24f88888618844c39be14df22d5399),(192,0x3cbf2e86e5b96e5c9cbcf2e87e5cedd543f2c79d543542d5ba1fbcbc6a7c44444430c422152ba41e2df483353535353535353535352ad772b62a6772a635353591ac89ab8b9d735419a39a9a9a9a9a9a8443e10fc444430c30a268ae8ac2cd4d446a6a6a6a7a7a7a159a9a9a9aa0ea88407be0fc40e8ec4430c30a2456a78ae5cca4e5cb972e5cb9738737cd5666e6693b37c21b939e5a78ae5cfb379db3bb27c53e221862113534f91730a9ecd9),(192,0xd15513541d19ed50410410410e87d69f11110c30c288495ba73d2a088104104104136fc082083dafe723e8e5bc5881102009d3f69f8bf57c444430c30a278cde3ca1cacd9b3675e3d78cc6778f4a3dccf78e1b86f269f11110c31088e37198c7b43969d3a7489c73777198ce71929a2da87101314e48d3e22221862110f702b342cd4d646a6a7a15882bd0566369543f080f7a9f103a3b110c31089943),(160,0x5b4c917633d61e9d3a74cb4a2ec8bb5b4dad6b7d3e222117b2fc30c30a2645d50c56e668714c993264c993264c99c1bbe58c993323264cc8cc89cf45d50c5d9933e167c0187ee9f11110c31089acc8b433264c993264ce6193264c9933accf663d3e2222221862110ae8ca952ba304104104104104104af5dcad81041041915)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_3 : PaidLane paidTarget 9 2 (pr_7_2_3.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_3 ph_7_2_3 (by decide +kernel)

def pr_7_2_4 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(123,0x35b5176fedd8d4593feb5c6a245fe4ef1a8ab7abae96e67635156c7dceb9d79bd8d45505eeba35e57635157e7bbd72dccecebcaec6b64f6c6ab4a1c60de9038c6d46d729cf155c6a55f15d8d51641038d45dbd4b729fb)])
def ph_7_2_4 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x1ef35b6396fc08ab416dfb19fe7e7e222218618512c763b1d8ffbfdfeff7fb2feff7fbfdb1d8edfdfeff652fed90ef6b1d8ec7633dcfeff6d688888886186144b599658ed66cd9959b39661dac7b988bb5919f110c3110c30c2887a7b63db1c4cd4d4d646a6a7a1588f747b6b69513530fc203d867c40e8ec4430c30a258ec6c3c61d9765d9765d972959763330d4c3c83ba986af30d17980cf88888886186144),(192,0x22222186185132c76b30e566cd9b3673c7655651ee622ed0dc376667c444430c30a21363b1eb0e5a74e9d3a4971929b6b080921bda99f11110c30c28996cb58d276361993323264ceb3596b61b4a49a8f73117984cf88888886186144732732b58ed8c372e5cca4e5cb97363b5b2c8bcf22ed6987f039f88888618614426deb7ac67ac3041902082082245e0bfad6f7abee6),(192,0x59b3acc45e4370de7c3f11110c30c289998cf65868cfa61d9b366cd9b366cd9b366cd99639df0d66cd99599139ecd30ed1ecd945e6df01e1fb87e22221861851092a7a545a74e9d3a74e9d24b8c94d16d4388404a539270fc444430c30a2152a54a952ba74e9d3a74e9d3a74e9d3a6456cee54c574555a6ac33ceb9ed5d3a74e9d3a4361f587e222218618512d63c61b9949cb972e5cb93666939e45db351edccf),(192,0x1045204117989c4630bd98e2041647e91f8888f17f72fc30a27bca5294a110bfac2f3bf8c2353591ac8d4d4d4d4d4d4d452353517a89c5e3c71294a11a9a923f88fc4440e8ec30a2658f31cb972e5cb972e5cb9ccd273c8bcc347c447e222218618511cd8ec79996372e5cb972e5cb972e5cb993972e659ac5139eb19ee39728b967c0847c11f888886186144d66630ecd9b366cd9b366ce78ecd9),(112,0x1c664d538d3449ab774d529c9b65954dd29a2da8710134372459f1111110c2888bb22ec8b458b4e990b05d16616916ad3a74e9d3a748a5a748ad61785e169d228ff23f111072fb8bf8614431bde3185377f584083216bca041041041)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_4 : PaidLane paidTarget 9 2 (pr_7_2_4.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_4 ph_7_2_4 (by decide +kernel)

def pr_7_2_5 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(128,0x1ad920718da8e1c6a73c585f6350af0dae357cfc36b8d51b5c6a8bb9f0eec6ae5e175c6a65e1f5c6a8b39f86763552f2f5ae5ad44b3fe5d8d6d4433fe9d9d6d1fd8d5741038d5161fd96e57635b267631b45a7f1ae31b4553f52807)])
def ph_7_2_5 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x42e17a85e2dd4a52b713f794a0ab55d1fb47e213da7b8886144b796ecd4e755b373335cbccd739a4e7a16ade6e0bbb2b3e222222185109f2dc9b1ceab26924a6b9655374a6dacad880961bd8d1f8888888614426def79f790e75785e4aefe54af799fbf972cafebf907cd6f972dfbc8bc879c5fa59fe017e222222185109cf785e476fef79f7990e57f5fc83e7c6396c5e45e43ce2fda8ffbf9f88888886144),(192,0x6a4876b81a9a801a801a8363e9cf888618886144cf2dd9b9ceec366e66e666b9cd273d0b56f372d1f2d9f1111110c2884e093576ee25c9a4a6f3bcaa6e94d16d4388404f0dc90c7e2222221851349cf96b295ac467b5b314a56a39f2d6f6294a90f560df06fb1b3e2222186ebbaf49ce93cf2d4a5624f582b7cf2d4a51293d073e7bcb529521cbdfacff47e222222186ebbae1713d473c4f41cf0b52a1713),(192,0x226a568a9a9ec2c42021f8f471f881d1d1d1d888614431b5ad5b46746d60fd9f58336618da96816fac198dc903068d40340121c1b9fd8fc44444430a218c25bbfac204c65294a11aa9557c630a55769d4a50bdc4e23184a50aaca3d73cb9f103a3b110c289acd0b47a15c2f5a568a9a8570b108307e3dce7c40e8ec444430a2152bad6adad68da41bb3e9066a6a6a6a6b235353535),(192,0x3493c4f4a3d350affa5616208df1e9f3e2220747622185132dab3ab6b5a368876d10f2d99a96916fa21b8dd5b0f068d40340154379ebcf881d1d888614456ec2d36b08aeead994a52846aa52b7656d5b1495b85ba94a15ac2f094a1559e78f3e2074762218512d6b65dec6d6887a21eb44372ed6ccb4ad6d10ec6f66e7b7b2cab0688756adbb9f103a3b110c289a16b587a15ea27a),(100,0x415885a10942b09b9c4e31094a56c47a225b5e9de09a0291bab7fcf881d1d888614411ef85e10b421284611bc2129423dfd7162fde0ac3c8363e2fcfcf120bf103a3b110c2887a159ed82b30562d182b)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_5 : PaidLane paidTarget 9 2 (pr_7_2_5.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_5 ph_7_2_5 (by decide +kernel)

def pr_7_2_6 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(111,0x2dcaae75e6d71ad9287180f4aec6ab363ab8d971ba31ef14ef193746362f195c6dde3eb8c9741ba75b512fc27b1ada9e7c2bb2d68deceb4fecebcaec6b6a7387b6352af0bae354af0bae5ad5165529fb)])
def ph_7_2_6 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x21b86ed78fc44444430a238cd6719ec6924a6ff4adb4b8c9b58404e8dec82f88888886144cb21decd9b32d6b46b2c3b698766cd9b366566cd9b3649b7b35ad06987e8f66c9e3fb8fc4430c4430a218dad6ac64c9996a873b733433193264c999193264c99270c6d6b41aa1ba39932b8fce3f1111110c2887a15b85ac3dfdbbac7a6d42d4a859a9eb92b0b107b37c7be8e7a02f881d1d8886144),(192,0xf4010e27d89f197e65f888886144d6b4ef1abc7e3f1e46eb4ad659f1e6b3de3c86e1bcfc7e222222185104e37e7739c67b84929bcef2ae3d2e3245b50e2101394e4be3f1111110c288ecb58c6765ac6366353bb2d6b1b5ee63dc90fb6e31c31ed82f888899ccd1249fc7e39278d9278d5493e633f8fc7e3f1c93c6953c93e78fc7e3f1c93c6863c873cfe1b86e2222221b77d13c66b78ed1ba57f732d67c787b84dbde3c),(192,0x16b29dc3ee5bfdb71ded6d59585b6b5ad2b5b0b73226f6017b58d60f169ee2b3ddbb70bed52fc444430a2784277f7a5efef28b9bc7b9ef3e63b9507c2f7f0ab455a024e5b2df91dfa49ff10bfeb17f11110c289942f96ce7b98d4a5195294a56664b096f8cf731a94a243c08078014121c185e24fc44444430a215dbb95b15917d1e1dca952ba2aa2a8f7d1eb382083204104104104104900410004100),(192,0x162c47b8bf782b17910e3e2fd62f86e1b106be222218513de27342d2bcaf7b5e528de41f192b8bf785e0fc731bcfbb1f17e317c47985f888886144c736b668b96db2d9ac563bdcb4d9f2d92c65be1bdcb4e9f3326fe0f0201e517003d0c8e0a2f917c4bfa2fe2222185105a6d636bdcc204c6f585af28c6c5d852c5d2dcc6c5f926e2b584630bc58e2c5aa388bd49f297cc5fc444430a25ad02eaf72d),(153,0xe11ddf3ca7775bd02e637bc9ee6f8c0f9c956fb9bc2f0253f8c6f33bf4bbf04bfd22fc444430a2685acf49ddd6f71dfc6f78fde75e5281f592bfafe178029fde396fcfa71e9dc370dfbc5fe117e222218510423bb8846158402e2118de1791268a19c44febfbc0e30f13b158dfce2f146be2222185105e11efbc2f23b7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_6 : PaidLane paidTarget 9 2 (pr_7_2_6.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_6 ph_7_2_6 (by decide +kernel)

def pr_7_2_7 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(97,0x75f4dae1afa6d710f4dd32f9f32dc81cc3f25b3adad22b8dbd2eb95bd3eb907b45d7180f88ae5b915c6b6ab8c1c6e5f8bae326f8bae325d71aad97e37b1837c5478cfbc73bccbb1b45529db)])
def ph_7_2_7 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x11110c289ad6b146d24f49352bcb8dcd619ccd62b7998d2f888888888614472e5cc9cc9cd8ed63cb66b1596372e5cc9cb972e5cb972e49b22f05f03d5f7b19ee397252fc97c73fc2fe2222185132eef96c8b7cea528c9932665232a528c993323264c993264c99273de77c0f17de2a94a3264c9fd27e22222218513c213bf85e4448ad6e227befef38c5ee7625b7e8978945f888886144),(192,0x2d689c8bbbac49263689528971a6992ba49245b50e20f12e372765f1111110c2898e6d6cf2eca528ca94a52b2d92cfa7cf2d4a513656caef81e9fbf96a5487c5acbe65f1111110c289ab3ab18da33a36a36da8d365b52d3d398da8d19b936d6b40636a3631e438eb8cbfa5f1111110c28960bbf9765797fdd6a375a8d72f51b6b5ad2b5b3cbd46f4ded6b25dec1ef2f51b21c75ed52f888),(192,0xa17c33b379d5654a5294a53a58ab777ddf3314a53b4803803c0a090e1337ea7857a53f11110c288edbb95338abb4554e7bb952a574cb4e9d3a74e9d3a74e9d3a4034801b607a1a4366e34e0af8a7e2222185105ad58f42bd790e7d793d3d14b52b73d0af5e7a9c5e10562f3e531c43aff2f797c370dc444430a23b5ac529d6c0bb98dac52b0d9a671ce61387b9ecc577872f88888886144),(192,0x891122249708476c49377553f11110c288e11ddcce339c6359c6e4d766e925c95244e0a1bdbde7663ba26ee157c444430a209c623d126aeddc22447a4b84286e1b1353b8a9f888886144d0b4a729ce3778c9d394ab26e926c95712270453dbe3ff4370dbaa9ddcaf888886144339318c633b58a7618ce96033bb0c6cc99bbb4803800c62e07a121c066fd37457e53f11110c288e),(164,0x19c98c63195654a5294a53a59ab77618ca529cb77c07618ca5487aa78fb8fe4f8d3f11110c288e5cb9939319dac53b0c673272e5cb972e5cb972e5d377c07618c7b8e5cbe3de3b93fd4fc444430a23aeef86761f3d9b366cca5654a529566566cd9b366cd9b366cb885f01c0f7cf6294ab36509e09f15ed4fc444430a209c6fce24d)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_7 : PaidLane paidTarget 9 2 (pr_7_2_7.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_7 ph_7_2_7 (by decide +kernel)

def pr_7_2_8 := paidRows 9 [] (Free.huffFrames ps_len ps_syms [(47,0x5ac686d71b2c35b192c35b08f48ae65d20708fcd6ccbda92d987a60e5bd6d4552907)])
def ph_7_2_8 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x10a239c62d12a7124b8c5225d6ee24971924ecdc5e527138c5e1557b7b6e95e6af888886144778dd9b9cee738ecc763b3d90dc36e6c776d3f11110c288e71bb35c4b92ae24977986eef3aedbb5db969f88888614416b4671ee93639f49a2968d6ee3d3d3dd268d38bc2f09365d8aac370d92bf55f11110c288ed68ca539c635bc7a72956cdb38e731d8ecf638b1e1b86dcaaf888886144),(154,0x3ded175170fbfbd697babdfdef7bde5fb83eb17f0fdee9d79fcb4fef70dc3deb27f7b5dd6de1dea3ae3ce3c33e8cfd8bee2fc44ce6689a2f6cfbdbdefdb74fbdadefcb79e7ca779bc7dc145c3b9c0b6e00cffd3e92fe4bf113399a253de1ee22f6cf8f76db82082082083c2e00801dc0107a7ee9f597d67110c288ef1f8f59a9cfacdd4b44ceeccf1eb3669f5ad03b3de3d66abb90f5ef86e1b657dabe22221)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_7_2_8 : PaidLane paidTarget 9 2 (pr_7_2_8.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_7_1 p_6_2 pr_7_2_8 ph_7_2_8 (by decide +kernel)

theorem p_7_2 : PaidLane paidTarget 9 2 ((pr_7_2_0.map Prod.fst) ++ (pr_7_2_1.map Prod.fst) ++ (pr_7_2_2.map Prod.fst) ++ (pr_7_2_3.map Prod.fst) ++ (pr_7_2_4.map Prod.fst) ++ (pr_7_2_5.map Prod.fst) ++ (pr_7_2_6.map Prod.fst) ++ (pr_7_2_7.map Prod.fst) ++ (pr_7_2_8.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append (PaidLane.append (PaidLane.append pc_7_2_0 pc_7_2_1) (PaidLane.append pc_7_2_2 pc_7_2_3)) (PaidLane.append (PaidLane.append pc_7_2_4 pc_7_2_5) (PaidLane.append pc_7_2_6 (PaidLane.append pc_7_2_7 pc_7_2_8))))

def pr_8_1_0 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(127,0xd99ef28aa563bbf63674794552a6ee1d8d931e5154b4776ec6cf37ca2a942ee8fb1b3a3ca2a96ee1c838d9eef28aa5bbfb2763667bca2a96eeec3d8d91ef28aa5bb5b17635e53bc6a2a95ccfd96e5478d4552c1807)])
def ph_8_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x49372729dc489a9c9e1bb892491692529f493a49d24853f8c9d6b1785e1557214dd0941412828d3da281434de226fa37aa761bb8de86fa486fa629f4b93f93953a93e93ad763712791bf13e962709ba64dcc6e944f023742278d3db84f164f153734639d6e6c7cb4776619cb9c347738e4ce739dbb5de63b767971cc7b8e651cd068cca38f9711d0e61d0e4392b1cc18e759638bb576673a8ee4ce69db3bcc754797738e6f47476e61d9a0c98f97b1dd1d051e1cc03b849dc7db4),(192,0xb4876f294a46cf2edbb8b9ecacfbb7c3dc94936f685dccf6b9ba193cbc9e5ed0bbe6f294a5804fb8d998fb955491eeb9b9eded9e5294b59e4db7ce79670e7cdbca42cebb78dbb33cedc36f27ac675b779ba73a0bff5b9bd9d31fa67516df11e7379a775adec2b771adedcb72490180ed4b701920324e9dd8ce16005bf815b0018591c96470e80d1df37b7d76fadd64fe33d0bf2605f8189fe7e4cf8cf8280720b9beadd96e0325b80d16f8b78670fa70018033ed3bd3ad380de6f0b7d9e4d56e02fc0d74f18fbadd85f82807209a7),(192,0xcb6cb64745ac3b99ed0e4310bf34d3e6ac7cd4cf9956b2348c63723cc6cf98c635a9ad605c4ee6f3b98ceec77b5fe736529a0ba373dac6dd99f8efb4e62c7cc4cf9956b2348c63323cdacf98ce3e7b21dd4a5294a52a0703b0f3c0f206a53b79ec077f6294a81d5b65742ae76b9c0e1d0da1c3aa0a7d52af550bd4a81c94a5523d4a52a0707781a94bcffb75295037dbcf3b73a81bc3bc0c36fdceb4ea217a95039294a507d4a75eded1ceeae7b3b3e64a52),(192,0x2150a9fba8cb8fb996a517df7ee0aeafbee6582849f0519720568bb1dd4a51979b70fb82a81f0513de9ef7773bbd5917ab3775d7ab294a5294a52934e52aa22e008f797b8550974bf4ea82bf85e29f0b035de1efc4ff3dde9f03556c7c15f77cb4778aa95625128536f0d5804ab16804b9ba63dc85e52949a72930b8bdc285c241efa60f7627d9ef74f81b6ee9cf053ddff9d6eefb794859c6ee1d77f7b84d398c6318ce73bdb4ee635adad94ef6a6b5c93bbacef6017360b98f72d68ee6),(192,0x6bbd805ec0777eab3da0016f6874798c636703f301e635f6fb880fbe9afb900ff303c00cf3107f82fa064579b29f03018cdcf055f64063653462645f6321c804365b65083418d7d35f7fee00f33cea740f0be81bb1f055f640631881ffb7becb3bfdc0dc0f81b1bef99f7558ba97eea528c5d46599789f732f0cb52bd5f700f1fdc15d58fdccb0542bd494f82814a617828cb902b32e429150a832e321c80455ced730),(92,0x2c30fb5add0fb5b31fafdb59fb8fdc087dade2e70ff6c3c3c0fd0b28bec0cf81adbcf053f6416b65b4592d0fd8b436804b25a2d0e2e90f7ec43dfae0ff07b43d61e050f07e8543e45f30ffa7c0d90f5e7829fb2)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_8_1_0 : PaidLane paidTarget 9 1 (pr_8_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 8 0) p_7_1 pr_8_1_0 ph_8_1_0 (by decide +kernel)

def pr_8_1_1 := paidRows 20 [] (Free.huffFrames ps_len ps_syms [(103,0x6cb7794e78bec6cb37ca8b8cec6c937cab3906f63647bca2d385f636747945dbd7c3b1b3dde5154b7f3ec6ce8f28ab9bf8763270e54436366fbca2abdf7ec6caf794559396e97b)])
def ph_8_1_1 : List Nat := Free.huffFrames ph_len ph_syms [(192,0xc707fb1404f52a525123ea5665c8523e3d150a8944a1367854964542a320945493d4a94a526ae4ad27d4a5c7ffdd5f8f52a525623ea54e3e05d578f52a52d675553d4a147a2ded98fb5ac98fb5b31d5d6d675c75c547dad6907ed6b1ad6b2ad7f775958def677bdad18ff67ed6f3b3f9ec75ab6cb68b5ced0eb1686df5dbeb0c79a3dd751eea28f947d925fa0f35a05e80fab01f207dd64af7517d7bdbdfd1f6cfbfded1e1f7751bbdb8ef6ee775adbc2df6793),(192,0xe4f9ba9f318c632e3e651234fc88798c7b9291991f318d94d18991289426cb6ca68346412863491baae5291a71f328c6ea7c7de523523e6318c90fc1de523343e636a3c96f64f8a7a13e09f294a5294a52d07fc9ea5093d5a4f727843fc1ec4f807ca5d8f5113f2c9de251287b6f0d63d150a8f83a7494a5c4f5513c01f29363d584f13bca4db72c7aa51f8b7c3c7e0e3d464f5053d4a5294a4f52a5294a5294a526ae4ac57a9a9f5294a5193ea513b8f),(192,0x194a5573d4ab2ea9b29a148a85259150a8b2e321c82514731aecb3596a55972528c652945cf52acb2173194a52a3ea55976ce68f65bdb99f6b5999f6b664a5294a5294a56297d8d63c7ecab533ed6f61ee4a56147ed6b65b4592d1289436865128b459099e0cf94a5294a61fc97d8c8cfdc7ecac67a03e19e9f794be9fc8fd9aef653bc5879e5121dbca256a5b98c6364d3f1a9e634a529491b19794a46),(192,0x2e76b9faa5ae76b9d93572f947cda167d5ea90ffac8c1fb07d29e54ff555e3fd9e40fd40bffef007f4ccfabd56ef641745037877f59dbd9e9ecacfb595651b3d5acf52965ea5396e5dace5e396a5397252ac68fdadec53a3ea54f3d4a72eadb2da148a854292c8e5c5a1b45915e8fa9532f529cb6a7b96a5397252a59f80f55a3ea50f3d4a72e6ef6d3ba914a523b3dcb767b72dcc63194a5294734975793ea1a7d4a52acbb2f019f659acb52acb929448b3f121e6),(192,0x38f82798c6527cc63e7e7dffa777365318d9705fd910effd8e786c2b73d0179e9f3f44afd6abcf6c38ff73f5f2f3d36b4a747d568fe946a6a7b0cf353d3591ec43e6aa027ab7fcff143fde57563f735aa7b94f6351683d1d23b8ee9399f4541ac1ec3e856d34f2fce79b4a35ea79acbc1f087cd55f8f7e7d03d5d5f7dcd685ef9e677d40bef9df9f4ccfa8d439ed1ff4f68e7daca5295ab58dab6959f52b52cfabd7d6d6f5cf595ad94f707fd54f8fb073ed6f66ad6807f5ccfabd6ad92c8a),(76,0xd6360bed78fdac631865e657f7fb6b7f4dfd918dfdc427d905f6b18c611798c7b9fdbbb9b29a0d06cb6cb64b47f62d0da2c8631ba5e657f4dfd918dfd)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_8_1_1 : PaidLane paidTarget 9 1 (pr_8_1_1.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 8 0) p_7_1 pr_8_1_1 ph_8_1_1 (by decide +kernel)

def pr_8_1_2 := paidRows 14 [] (Free.huffFrames ps_len ps_syms [(68,0x3265718da2a94370bbcb537b3ad2fb1ad27b2dcf779d79eef1ad92dde3677bcab4aec6cd8f0d4dec6cb77817a2a96e83b)])
def ph_8_1_2 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x7d8cf06474fe87c104c0f989fe717fb61ed0f58799e620ff78fee0a3de5efe8b47912ee9eca68c178f27a018ddbc3e8767e3c962f797ea3ea31798196d3d69e08260571f44f33cea6fcf2fbefdc161717be8bd25f1770bbc13e6f3bfb3d79c1ce7f47db3f0ce6318d6b513e74f98d6227ed6b5acac30686dac1b2b543e1a60dc227db09fb5ad6b283fc63dc0dfbb9b2db2d92d94372da1b65b25ae5efcfd484f9836450fe43e1a60d9c7e13ec92f907b03f04f9af9fa2e1af7736529da79c3576f6067),(192,0x105ee25792a772bec68f924e9913b0fe9d36a67e927493a4fb5bc5ce1fef2b7ed355c88ce96cae8b23a34c3a1b45a1c9a657ead5f96697d4bf0e5e636b4ad67abd1f51cd25cc99c26799960c3e64c654a4f2765f8e2faf97e083fe369462e6575f596d9722aef1994d1a4967d15066321c82514731accc9e9f74f32632a927e9e5f60f30798bcda54fdcce3df572f2bbe5dd09f36859f5193db863f56fea57c4bcd5feb493fc2ff433e12f467cc6f78bfd2cff7cbfcaf181),(192,0x1a52fdecc8baa1444fb9de34acfaa2cd73a63cd6f54f9abdf1f3153faaf0c7d5b2f167e991c3eb0fe91a7e9dc7b93dc5ec0ffe7d7df488be33a4adf09fb3b873f79f4973c63fd9fc674358d82f732bf14e557d959f86732c847dcb9b733dc99ce593dd4afc847b855f6187fa19f31ee3927b9a0d16cb6ca68b23a1cc3a1b43934cafc33955f6bc7d5651b3f4ab32c787ecd9b333ece595193f44afc787bb95f6e87fb34ab17b35550a8b6574692c8a8b30e86d0e4752bc933855f6),(165,0x48bee2f9845f017d85f302fcf820981de7ef9f8d78f3ebcfd0be6a6e6b417db9f757839cfd73fc2fa48bf8c17d0c5f817d139f807b445fc1a0c2517fc42ffac5f37bc20d7fbf9ff181f081c5fabc104c0f8f9f17a79f3537358bddcf8b165cff9051e4d17d3c82807b45028346d3f6afb67a8e5e6732447c11f7267278f8a7ad3e6af447823c25e8cf9805edf7734f7341a89f3a7cd11cf3e7737b7cc7dadf56affc7cda55997c3f70fd99a7d95053f5aaff87dc3fc5fc0f)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_8_1_2 : PaidLane paidTarget 9 1 (pr_8_1_2.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 8 0) p_7_1 pr_8_1_2 ph_8_1_2 (by decide +kernel)

theorem p_8_1 : PaidLane paidTarget 9 1 ((pr_8_1_0.map Prod.fst) ++ (pr_8_1_1.map Prod.fst) ++ (pr_8_1_2.map Prod.fst)) := by simpa only [List.append_assoc] using (PaidLane.append pc_8_1_0 (PaidLane.append pc_8_1_1 pc_8_1_2))

def pr_8_2_0 := paidRows 17 [] (Free.huffFrames ps_len ps_syms [(118,0x16a70e75a5571ada32b8d57155c636836b8d4e70aae354597b0e35169fcab8d45dbd5d2b8d4552ddcab8d455cddd2b8d412d8d4557a53d71a8aa5639ab8d4552a6e4ae35154b473571a8aa50b1d7)])
def ph_8_2_0 : List Nat := Free.huffFrames ph_len ph_syms [(192,0x104e78efdb3f771dfb38eb8e84e24f44e04fc4e0f8e0fd0fc76dbb13ff381af1ed6e0a7ec816d8bb3478888861444431b5de6398d7d5777d35f531e5dd63818cd8e58e17d033edc0c6d5b82afb2036a3f3b88888614488b47d475063a95e8ea32f9d996ceccb5285d81a3c638294e8e65829b9c14a2db828cb90299dd3b88888614488c77f6d51cedc3bdb7294a5294a52923b0147a760f6c25294a3dedc16d83b567276477035db55b8289de3b88888614444),(192,0x2b1e2222221851269edd4e737b0d3b4de5294a5294a4b378e7b1866f1b7b2b66f699babbe9bf3b94aa6f8b7b2db2c7cc7888886186144319a9c26e634a5294a529190ee631836e65553ee398c54ecee52322dcc65772ee22221862110c6f43794a5294b46eae1baa46eb8ec3797729393a931e31e22186211086fe4eaca7529423752a5294a5294a4a1e752941cea5453ce3853a63a929d4a94950b752831fd1e2222186211089ed84f6),(192,0xa3d3b827027d27327888886144326dcdcce2cf6318d9ce657f6dd4ffd37f64637f7c9e86eccf6318c6ce633adf51ffbf6ef1cf1e22222218513d6eeb7d6f3a33e33eab9c19cda55d3e946bd37352a735958ddc6e6aa4a7a677c72672c7529d1cd5edee3ae3c40e8ec4430a272decafa7529e9d4addba94e5d9cb09bb96a5397252996f6a5be63aae9d4a35ba94e59dbec76c7888888861443194a5194a9e752acb69bd966b2d4ab2e4a51d39e398ca52a19d4ab2f6debb),(192,0x31dedb5b6c4ea4f11110c289a7e796732f3f338b3abe9d5a55992d3fcdec9cdecb53d95653eb79f49d49ff6f84eecfaef4a0c7b2a8f0dc3744e24f11110c289077be7cdb9bb9d99c0efbce2b757edd96e7b73a7d3279bdcdf4ecdf4d53e98a791ba13893d13db3d63d338bbd28eeed9db227e27888886144d3f3a73aedcb9cda53d3a8ca3234e66593729b99319508dcf6f04faae7ec71c7edb9b4af47330ef09d09e2222221851276f7cf5b7d67f67a3b99d9e96e3b7ae725babb6e60666e0ca26e93704130214ec37b67027e27319b1c99cd1e31c1),(34,0x1936e6c3bbf3cadd4bcfcb72e7339902df69dccd3b933921b98dcf9ef9ec9cc9fb9c89fd9e8ee6f5bda3b9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_8_2_0 : PaidLane paidTarget 10 2 (pr_8_2_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_8_1 p_7_2 pr_8_2_0 ph_8_2_0 (by decide +kernel)

theorem p_8_2 : PaidLane paidTarget 10 2 ((pr_8_2_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_8_2_0

def pr_9_1_0 := paidRows 2 [] (Free.huffFrames ps_len ps_syms [(12,0x3250e5154b7453)])
def ph_9_1_0 : List Nat := Free.huffFrames ph_len ph_syms [(66,0xc4ea4f78e78f44e24fd8ed8f84faee522c7cc792bb9063a63913f138bb347827d47dc76772277f8f9551e271d251e25028f0ba3c7db4427ac794bb97a3c63813f3b5c7a772c76f8e8ec71e1dc81dda3bdb)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_9_1_0 : PaidLane paidTarget 10 1 (pr_9_1_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok (PaidLane.empty paidTarget 9 0) p_8_1 pr_9_1_0 ph_9_1_0 (by decide +kernel)

theorem p_9_1 : PaidLane paidTarget 10 1 ((pr_9_1_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_9_1_0

def pr_9_2_0 := paidRows 1 [] (Free.huffFrames ps_len ps_syms [(8,0xd455295b)])
def ph_9_2_0 : List Nat := Free.huffFrames ph_len ph_syms [(31,0xe76a8ecee51c9dc3b90a3c81dc9edfdba7776f1d9db477b6e4b6f6dadb888886144)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc_9_2_0 : PaidLane paidTarget 11 2 (pr_9_2_0.map Prod.fst) :=
  runPaidChunk_ok pd_ok p_9_1 p_8_2 pr_9_2_0 ph_9_2_0 (by decide +kernel)

theorem p_9_2 : PaidLane paidTarget 11 2 ((pr_9_2_0.map Prod.fst)) := by simpa only [List.append_assoc] using pc_9_2_0

private def essentialPair (i : ℕ) : ℕ × ℕ := [(0,1),(0,2),(6,2),(9,1),(18,2)][i]?.getD (0,0)

private lemma coreEssential (i : ℕ) (hi : i < 5) :
    opposing Free.full paidTarget (essentialPair i).1 (essentialPair i).2 = true ∧
      allEq (paidInputs.erase (Free.xN i)) (essentialPair i).1 (essentialPair i).2 = true := by
  interval_cases i <;> decide +kernel

private lemma coreMask (r : Free.Row) : Free.full.testBit r.val = true := by
  change (2^64-1 : ℕ).testBit r.val = true
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true r.isLt

private lemma coreNonconstant : ¬ Free.Constant (viewWire (fun r : Free.Row => r.val) paidTarget) := by
  rintro ⟨c, hc⟩
  have same := (congrFun hc (0 : Free.Row)).trans (congrFun hc (1 : Free.Row)).symm
  exact (by decide : paidTarget.testBit 0 ≠ paidTarget.testBit 1) same

private lemma rootsEqual {k t : ℕ} {S : Finset ℕ}
    (hs : (S : Set ℕ) ⊆ C Free.full (paidInputs.toFinset : Set ℕ))
    (hm : Min Z0 Free.full paidTarget k t S) : S = paidInputs.toFinset := by
  have allFit : paidInputs.all (fun w => (w &&& Free.full) == w) = true := by decide +kernel
  have suit : ∀ w ∈ S, w &&& Free.full = w := by
    intro w hw
    rcases hs hw with h | h
    · exact beq_iff_eq.mp (List.all_eq_true.mp allFit w (List.mem_toFinset.mp h))
    · have h' : w = 0 ∨ w = Free.full := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
      rcases h' with rfl | rfl <;> simp
  obtain ⟨hz, hf⟩ := hm.proper (by decide) (by decide) (by decide) suit
  have into : S ⊆ paidInputs.toFinset := by
    intro w hw
    rcases hs hw with h | h
    · exact h
    · have h' : w = 0 ∨ w = Free.full := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
      exact False.elim (h'.elim (fun e => hz (e ▸ hw)) (fun e => hf (e ▸ hw)))
  apply Finset.Subset.antisymm into
  intro w hw
  by_contra outside
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  obtain ⟨opp, eq⟩ := coreEssential i (List.mem_range.mp hi)
  obtain ⟨mask, diff⟩ := opposing_ok opp
  have same : RowsEq S (essentialPair i).1 (essentialPair i).2 := by
    intro z hz
    have hne : z ≠ Free.xN i := fun e => outside (e ▸ hz)
    exact allEq_ok eq z (List.mem_toFinset.mpr ((List.mem_erase_of_ne hne).2 (List.mem_toFinset.mp (into hz))))
  exact Bool.noConfusion (diff.1.symm.trans ((hm.1.rowsEq (mask.1.trans mask.2.symm) same).trans diff.2))

private lemma coreBinary {k t : ℕ} (hm : Min Z0 Free.full paidTarget k t paidInputs.toFinset) :
    9 + t ≤ k := by
  let row : Free.Row → ℕ := fun r => r.val
  let stock := (Free.rootsW Free.corec_R).map Free.observe
  have started : Free.Reach true stock 0 stock := Free.Reach.start
  have supplied : ∀ w ∈ paidInputs.toFinset, Free.Available true stock (viewWire row w) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    have ir : i ∈ Free.corec_R := hi
    exact Or.inl (List.mem_map.mpr ⟨Free.W (Free.xN i), List.mem_map.mpr ⟨i, ir, rfl⟩,
      funext (fun r => Free.bit_W r _)⟩)
  obtain ⟨q, bank, reached, found, budget⟩ :=
    hm.1.projectBinary row coreMask coreNonconstant stock hm.2 started supplied
  have normalized : Free.Available true bank (Free.observe (Free.W Free.corec_T)) := by
    have view : Free.observe (Free.W Free.corec_T) = viewWire row (paidTarget ^^^ Free.full) := by
      funext r
      exact Free.bit_W r _
    rw [view,view_complement coreMask]
    exact Free.avail_inv rfl found
  have lb := Free.corec_L q bank reached normalized
  omega

private lemma coreInversions {k t : ℕ} (hm : Min Z0 Free.full paidTarget k t paidInputs.toFinset) :
    2 ≤ t := by
  by_contra short
  have small : Nat.ble t 1 = true := by rw [Nat.ble_eq]; omega
  have chain : rejectsChain Free.full paidTarget t paidInputs 0 1 3 19 = true := by
    have verified : rejectsChain Free.full paidTarget 1 paidInputs 0 1 3 19 = true := by decide +kernel
    simpa [rejectsChain, small] using verified
  exact (rejectsChain_ok chain) hm

theorem signedFloor : ∀ k < 12, ¬ Sol Z0 Free.full paidTarget k (C Free.full (paidInputs.toFinset : Set ℕ)) := by
  classical
  intro k hk hs
  have existsSol : ∃ n, Sol Z0 Free.full paidTarget n (C Free.full (paidInputs.toFinset : Set ℕ)) := ⟨k,hs⟩
  obtain ⟨n, hn, t, S, sub, hl⟩ := (Nat.find_spec existsSol).live
  have hm : Min Z0 Free.full paidTarget n t S := by
    refine ⟨hl, ?_⟩
    intro p hp h
    have subC : C Free.full (S : Set ℕ) ⊆ C Free.full (paidInputs.toFinset : Set ℕ) := by
      intro w hw
      exact hw.elim (fun h => sub h) Or.inr
    have found := Nat.find_min' existsSol (h.mono le_rfl subC)
    omega
  have root := rootsEqual sub hm
  rw [root] at hm
  have hi := coreInversions hm
  have hb := coreBinary hm
  have minLe := Nat.find_min' existsSol hs
  have hn' : n = 11 := by omega
  have ht' : t = 2 := by omega
  rw [hn', ht'] at hm
  have blocked := p_9_2 (pr_9_2_0.headD ([],0)).1 (by decide +kernel)
  have inputsMatch : (pr_9_2_0.headD ([],0)).1.toFinset = paidInputs.toFinset := by decide +kernel
  rw [inputsMatch] at blocked
  exact blocked hm

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace Bridge193

section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

def highMask : ℕ := (2 ^ 32 - 1) <<< 32

private lemma highBit (i : ℕ) : highMask.testBit i = decide (32 ≤ i ∧ i < 64) := by
  rw [highMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : 32 ≤ i
  · simp [h, show i - 32 < 32 ↔ i < 64 by omega]
  · simp [h]

private lemma fullBit (i : ℕ) : Free.full.testBit i = decide (i < 64) := by
  rw [show Free.full = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]

def duplicateHigh (w : ℕ) : ℕ := (w &&& highMask) ||| ((w &&& highMask) >>> 32)

private lemma duplicateBit (w i : ℕ) :
    (duplicateHigh w).testBit i = if i < 32 then w.testBit (32 + i) else if i < 64 then w.testBit i else false := by
  simp only [duplicateHigh, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, highBit]
  by_cases hlo : i < 32
  · simp [hlo, show ¬ (32 ≤ i ∧ i < 64) by omega, show 32 ≤ 32 + i ∧ 32 + i < 64 by omega]
  · by_cases hhi : i < 64
    · simp [hlo, hhi, show 32 ≤ i by omega, show ¬ (32 + i < 64) by omega]
    · simp [hlo, hhi, show ¬ (32 + i < 64) by omega]

private lemma duplicateOp (d : Bool) (a b : ℕ) :
    duplicateHigh (op d a b) = op d (duplicateHigh a) (duplicateHigh b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hlo : i < 32 <;> by_cases hhi : i < 64 <;> cases d <;> simp [duplicateBit, op_bit, hlo, hhi]

private lemma duplicateXor (a : ℕ) :
    duplicateHigh (a ^^^ highMask) = duplicateHigh a ^^^ Free.full := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hlo : i < 32
  · simp [duplicateBit, Nat.testBit_xor, hlo, highBit, fullBit, show i < 64 by omega,
      show 32 ≤ 32 + i ∧ 32 + i < 64 by omega]
  · by_cases hhi : i < 64
    · simp [duplicateBit, Nat.testBit_xor, hlo, hhi, highBit, fullBit, show 32 ≤ i by omega]
    · simp [duplicateBit, Nat.testBit_xor, hlo, hhi, fullBit]

private lemma duplicateRestrict (w : ℕ) : duplicateHigh (w &&& highMask) = duplicateHigh w := by
  simp [duplicateHigh]

private lemma duplicateSol {T q : ℕ} {S : Set ℕ} (h : Sol Z0 highMask T q S) :
    Sol Z0 Free.full (duplicateHigh T) q (duplicateHigh '' S) := by
  induction h with
  | done ht => exact .done ⟨_, ht, rfl⟩
  | @un q S a ha _ ih =>
    refine .un (a := duplicateHigh a) ⟨a, ha, rfl⟩ (ih.mono le_rfl ?_)
    rintro y ⟨w, hw, rfl⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · rw [duplicateXor]; exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩
  | @bi q S d a b ha hb _ _ ih =>
    refine .bi (a := duplicateHigh a) (b := duplicateHigh b) (d := d) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      (al0 _ _ _) (ih.mono le_rfl ?_)
    rintro y ⟨w, hw, rfl⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · rw [duplicateOp]; exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩

def raw : List ℕ := [highMask, Free.xN 0, Free.xN 1, Free.xN 2, Free.xN 3, Free.xN 4]
def stock : Set ℕ := C Free.full (raw.toFinset : Set ℕ)
def coreStock : Set ℕ := C Free.full (paidInputs.toFinset : Set ℕ)
def reordered : ℕ := 0x80d5ffd9ffd9ffd9
def target (x : Fin 6 → Bool) : Bool := (15372460513921332163 : ℕ).testBit (tableIndex x)
def row (b : ℕ) (i : Fin 6) : Bool := (raw.getD i.val 0).testBit b

private lemma row_bits (b : ℕ) : raw.map (fun x => x.testBit b) = List.ofFn (row b) := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private lemma reorderedBits : ∀ b : Fin 64, reordered.testBit b.val = target (row b.val) := by
  decide +kernel

private lemma rawBound : ∀ w ∈ raw, w &&& Free.full = w := by decide +kernel

private lemma circSol (D : Circuit) (fit : FanInTwo D)
    (ok : ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x) :
    Sol Z0 Free.full reordered D.size stock := by
  obtain ⟨gates, out⟩ := D
  have bounded := ex_sub Free.full (gs := gates) rawBound
  have maskOut := getD_mem (S := {w : ℕ | w &&& Free.full = w}) bounded (by simp) out
  have hout : (ex Free.full gates raw).getD out 0 = reordered := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases h : b < 64
    · have hbit : Free.full.testBit b = true := by simp [fullBit, h]
      rw [← getD_map, ex_bit Free.full hbit gates raw fit, row_bits]
      have he := ok (row b)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row b))).getD out false = target (row b) at he
      rw [he]
      exact (reorderedBits ⟨b, h⟩).symm
    · have hmask : reordered &&& Free.full = reordered := by decide +kernel
      have hb₁ := congrArg (fun w : ℕ => w.testBit b) maskOut
      have hb₂ := congrArg (fun w : ℕ => w.testBit b) hmask
      simp [Nat.testBit_and, fullBit, h] at hb₁ hb₂
      exact hb₁.trans hb₂.symm
  exact ex_sol Free.full gates raw stock (fun w hw => sub_C _ _ (List.mem_toFinset.mpr hw))
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fit ⟨out, hout⟩

private lemma pinEssential {k t : ℕ} {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ stock)
    (hl : Live Z0 Free.full reordered k t S) : highMask ∈ S := by
  by_contra hn
  have same : RowsEq S 18 50 := by
    intro w hw
    rcases hs hw with hr | hr
    · have fromRaw : w ∈ raw := List.mem_toFinset.mp hr
      simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at fromRaw
      rcases fromRaw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hn hw).elim
      all_goals decide +kernel
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> decide +kernel
  exact (by decide : reordered.testBit 18 ≠ reordered.testBit 50) (hl.rowsEq (by decide) same)

private lemma rawProjects : ∀ w ∈ raw, duplicateHigh w ∈ coreStock := by
  intro w hw
  simp only [raw, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Set.mem_insert_of_mem _ (by decide : duplicateHigh highMask = Free.full))
  all_goals exact sub_C _ _ (List.mem_toFinset.mpr (by decide +kernel))

private lemma projectedStock {S : Finset ℕ} (hs : (S : Set ℕ) ⊆ stock) :
    duplicateHigh '' C highMask (Im highMask S) ⊆ coreStock := by
  intro x hx
  rcases hx with ⟨z, hz, rfl⟩
  rcases hz with ⟨w, hw, rfl⟩ | hz
  · rw [duplicateRestrict]
    rcases hs hw with hr | hr
    · exact rawProjects w (List.mem_toFinset.mp hr)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact Or.inr (Set.mem_insert_iff.2 (Or.inl (by decide)))
      · exact Or.inr (Set.mem_insert_of_mem _ (by decide : duplicateHigh Free.full = Free.full))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Or.inr (Set.mem_insert_iff.2 (Or.inl (by decide)))
    · exact Or.inr (Set.mem_insert_of_mem _ (by decide : duplicateHigh highMask = Free.full))

def CoreLower : Prop := ∀ k < 12, ¬ Sol Z0 Free.full paidTarget k coreStock

private lemma circuitLower (floor : CoreLower) (D : Circuit) (fit : FanInTwo D)
    (ok : ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x) : 13 ≤ D.size := by
  classical
  by_contra contra
  have existsSol : ∃ n, Sol Z0 Free.full reordered n stock := ⟨D.size, circSol D fit ok⟩
  obtain ⟨k, hk, t, S, hs, hl⟩ := (Nat.find_spec existsSol).live
  have hmin : Min Z0 Free.full reordered k t S := by
    refine ⟨hl, ?_⟩
    intro p hp h
    have hsub : C Free.full (S : Set ℕ) ⊆ stock := by
      intro w hw
      rcases hw with hw | hw
      · exact hs hw
      · exact Or.inr hw
    have hsmall := Nat.find_min' existsSol (h.mono le_rfl hsub)
    omega
  have inSet : highMask ∈ S := pinEssential hs hl
  have nonempty : 0 < (S.filter (Cst highMask)).card :=
    Finset.card_pos.2 ⟨highMask, Finset.mem_filter.2 ⟨inSet, Or.inr (Nat.and_self _)⟩⟩
  obtain ⟨q, hq, hp⟩ := hmin.const (n := highMask) (by decide) (by decide) (by decide)
  have result := (duplicateSol hp).mono le_rfl (projectedStock hs)
  have ht : duplicateHigh (reordered &&& highMask) = paidTarget := by decide +kernel
  rw [ht] at result
  have limit := Nat.find_min' existsSol (circSol D fit ok)
  exact floor q (by omega) result

def witness : Circuit :=
  ⟨[⟨.and, [0,5]⟩, ⟨.not, [6]⟩, ⟨.and, [2,7]⟩, ⟨.and, [4,7]⟩, ⟨.and, [1,8]⟩,
    ⟨.or, [1,8]⟩, ⟨.and, [2,11]⟩, ⟨.or, [4,11]⟩, ⟨.not, [13]⟩, ⟨.and, [3,12]⟩,
    ⟨.or, [10,14]⟩, ⟨.or, [9,15]⟩, ⟨.or, [16,17]⟩], 18⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private lemma witnessEval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem result (floor : CoreLower) : HasCircuitSize 6 target 13 ∧ ∀ t : ℕ, HasCircuitSize 6 target t → 13 ≤ t := by
  refine ⟨⟨witness, by simp [witness, FanInTwo], by decide, witnessEval⟩, ?_⟩
  intro t h
  obtain ⟨D, fit, size, ok⟩ := h
  exact (circuitLower floor D fit ok).trans size

end Bridge193

theorem assembled193 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372460513921332163 : ℕ).testBit (tableIndex x)) 13 ∧
      ∀ t : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372460513921332163 : ℕ).testBit (tableIndex x)) t → 13 ≤ t :=
  Bridge193.result signedFloor

end PEqualNP.Outside.V_meta_127193__k13


theorem PEqualNP.Outside.V_meta_127193__k13 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372460513921332163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
      ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15372460513921332163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  PEqualNP.Outside.V_meta_127193__k13.assembled193
