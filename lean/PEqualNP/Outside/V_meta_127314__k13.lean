import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127314__k13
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
inductive FindBank where
  | leaf (values : List (List Nat))
  | split (width : Nat) (parts : List (List (List Nat)))
  | branch (leftSize : Nat) (left right : FindBank)
def FindBank.entries : FindBank → List (List Nat)
  | .leaf values => values
  | .split _ parts => parts.flatten
  | .branch _ left right => left.entries ++ right.entries
def FindBank.find : FindBank → Nat → Option (List Nat)
  | .leaf values, i => nth values i
  | .split n parts, i => (nth parts (i / n)).bind (fun vals => nth vals (i % n))
  | .branch n left right, i => if i < n then left.find i else right.find (i-n)
theorem FindBank.find_mem : ∀ {b : FindBank} {i : Nat} {v : List Nat},
    b.find i = some v → v ∈ b.entries
  | .leaf _, _, _, h => nth_mem h
  | .split n parts, i, v, h => by
    cases hpart : nth parts (i / n) with
    | none => simp [FindBank.find, hpart] at h
    | some vals =>
      rw [FindBank.find, hpart] at h
      change nth vals (i % n) = some v at h
      exact List.mem_flatten.mpr ⟨vals, nth_mem hpart, nth_mem h⟩
  | .branch n left right, i, v, h => by
    simp only [FindBank.find] at h
    simp only [FindBank.entries, List.mem_append]
    split at h
    · exact Or.inl (FindBank.find_mem h)
    · exact Or.inr (FindBank.find_mem h)
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : FindBank)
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
    match nth perms (Nat.div d nl), FindBank.find nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : FindBank)
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : FindBank)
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
    (perms : List (List Nat)) (nx : FindBank)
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
    (perms : List (List Nat)) (nx : FindBank)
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
    (perms : List (List Nat)) (nx : FindBank)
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
    (perms : List (List Nat)) (nx : FindBank)
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : FindBank) :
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
theorem hint_sound {u R T t k o rest a b ja jb i} {next : FindBank} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next.entries, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.entries.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : FindBank.find next (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.entries.length) with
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
          exact hn s (FindBank.find_mem hn1)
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
    {next : FindBank} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next.entries, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : FindBank} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next.entries, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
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
  set nl := next.entries.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := next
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
    {next : FindBank} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next.entries, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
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
          t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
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
          t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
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
    {perms : List (List Nat)} {nx : FindBank} {s : List Nat} {P Q : List Nat}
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
    {perms : List (List Nat)} {nx : FindBank} {s : List Nat} {P Q : List Nat} :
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
theorem stStep {u R T E t k s hs hs_out} {next : FindBank} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next.entries, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.entries.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.entries.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next)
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
theorem levelLoop_ok {u R T E t k} {next : FindBank} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next.entries, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.entries.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.entries.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (next) s hs with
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
theorem levelStep_fast {u R T E t k Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx} {next : FindBank}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next.entries) (hnl : nl = next.entries.length) (hnx : nx = next)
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


def a4w3240_T : Nat := 0xca80ca80ca80ca8
def a4w3240_R : List Nat := [0,1,2,3]
def a4w3240_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
theorem a4w3240_B : baseOK a4w3240_T a4w3240_R a4w3240_E = true := by decide +kernel
def a4w3240_Z : List SliceD := []
theorem a4w3240_Z_ok : ∀ s ∈ a4w3240_Z, SliceProp true a4w3240_R a4w3240_T s := fun _ h => by cases h
def a4w3240_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w3240_t : Tabs := (a4w3240_C.map (mkCut true a4w3240_Z),[],[[]],[3,5,7,10,11],[0,1,2,4,6,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w3240_tp : TabsP true a4w3240_R a4w3240_T a4w3240_t := mkTabsP (cutsGood a4w3240_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w3240_PM : List Nat := [8,32,128,1024,2048]
def a4w3240_QM : List Nat := [1,2,4,16,64,256,512,4096,8192,0x4000,0x8000]
def a4w3240_C16 := toC16 a4w3240_t.cuts
def a4w3240_K16 := toC16 (a4w3240_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w3240_cfg : DagCfg true a4w3240_R a4w3240_T a4w3240_E a4w3240_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff a4w3240_PM a4w3240_QM a4w3240_C16 a4w3240_K16 := mkDagCfg a4w3240_B a4w3240_tp (by decide +kernel)
def a4w3240_dict : List (List Nat) := [[0xf0f0,0xff00,0xcccc,0xaaaa,170,3084,0xfcfc,0xffaa]]
def a4w3240_palS : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def a4w3240_palH : List (List Nat) := [[3,0,2,1]]
def a4w3240_d3_0 : List (List Nat) := readStates a4w3240_dict 281479271743489 4 [] (decHints a4w3240_palS 24 [0x7140021460021350,0x8213002])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3240_l3_0 : LevelN true a4w3240_T 3 a4w3240_d3_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w3240_palH 0 []) a4w3240_cfg (LevelN_nil true a4w3240_T 2) rfl rfl (by decide +kernel)
def a4w3240_d3 : List (List Nat) := a4w3240_d3_0
theorem a4w3240_l3 : LevelN true a4w3240_T 3 a4w3240_d3 := a4w3240_l3_0
def a4w3240_x3 : FindBank := .leaf a4w3240_d3
theorem a4w3240_n3 : 4 = a4w3240_d3.length := by decide +kernel
def a4w3240_d4_0 : List (List Nat) := readStates a4w3240_dict 281479271743489 1 [] (decHints a4w3240_palS 6 [0x21340])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3240_l4_0 : LevelN true a4w3240_T 4 a4w3240_d4_0 :=
  levelStep_fast (nl := 4) (nx := a4w3240_x3) (next := a4w3240_x3) (decHints a4w3240_palH 4 [0x3210]) a4w3240_cfg a4w3240_l3 a4w3240_n3 rfl (by decide +kernel)
def a4w3240_d4 : List (List Nat) := a4w3240_d4_0
theorem a4w3240_l4 : LevelN true a4w3240_T 4 a4w3240_d4 := a4w3240_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3240_L : LowN true a4w3240_R a4w3240_T 5 := lowSearch a4w3240_B a4w3240_l4 (by decide +kernel)

def a4w2096_T : Nat := 0x830083008300830
def a4w2096_R : List Nat := [0,1,2,3]
def a4w2096_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,3,11)]
theorem a4w2096_B : baseOK a4w2096_T a4w2096_R a4w2096_E = true := by decide +kernel
def a4w2096_Z : List SliceD := []
theorem a4w2096_Z_ok : ∀ s ∈ a4w2096_Z, SliceProp true a4w2096_R a4w2096_T s := fun _ h => by cases h
def a4w2096_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w2096_t : Tabs := (a4w2096_C.map (mkCut true a4w2096_Z),[],[[]],[4,5,11],[0,1,2,3,6,7,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w2096_tp : TabsP true a4w2096_R a4w2096_T a4w2096_t := mkTabsP (cutsGood a4w2096_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w2096_PM : List Nat := [16,32,2048]
def a4w2096_QM : List Nat := [1,2,4,8,64,128,256,512,1024,4096,8192,0x4000,0x8000]
def a4w2096_C16 := toC16 a4w2096_t.cuts
def a4w2096_K16 := toC16 (a4w2096_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w2096_cfg : DagCfg true a4w2096_R a4w2096_T a4w2096_E a4w2096_t 0 0 8191 3 13 8192 0x4002001 0x7fffffffff a4w2096_PM a4w2096_QM a4w2096_C16 a4w2096_K16 := mkDagCfg a4w2096_B a4w2096_tp (by decide +kernel)
def a4w2096_dict : List (List Nat) := [[0xcccc,0xf0f0,0xff00,0xaaaa,2570,0x8888,0xaa00,0xfafa,0x4444,0x5500,0xc8c8,0xfa00,0x88cc,0xf5f0,0xbb00,0xf4f4],[240,0x3030,0xffcc,250,0x3232,0xb0b0,0xff44,0xa0f0,0xddcc,2560,252,2056,0x3330,0x8800,0xf030,0xffc0],[0xc0f0,0xfccc,204,3840,0xfcfc,0xfff0,3084,0x3300,0xc0c0,0xf000,0xcc00,2252,0x3b00,0x88c8,0xba00,0xc8c0],[0xc8cc,0xf800,0xfb00,0xf4f0,0xf4fc,0xf5f4,0xf7f0,1028,1280,2730,3276,0x2a2a,0x3f00,0x4400,0x44cc,0x5454],[0x5544,0x5550,0x7700,0x88aa,0x8a8a,0xa8a8,0xaa0a,0xaa22,0xaa88,0xaaa0,0xccc0,0xfc00,0xf0fc,0xf3f0,0xaaee,0xaafa],[0xbaba,0xbbaa,0xc4c4,0xeaea,0xf500,0xf8f8,0xfaaa,0xfaf0,170,8738,0x5050,0xa0a0,0xeeee,0xffaa]]
def a4w2096_palS : List (List Nat) := [[0,3,1,2,4,8,14,7,5,6,16,18,12,19,15,11],[22,23,24,25,17,21,13,26,20,27,28,29,30,31,32,33],[34,35,36,37,38,39,40,9,10,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79],[80,81,82,83,84,85,86,87,88,89,90,91,92,93,94]]
def a4w2096_palH : List (List Nat) := [[17,29,38,25,13,10,0,32,35,1,4,7,8,11,26,27],[12,2,3,6,20,23,37,19,21,14,9,18,16,22,15,28],[30,36,41,24,5,44,33,34,39,40,31,56,99,46,45,47],[57,55,66,79,59,73,68,80,58,85,91,81,52,84,48,74],[64,75,62,71,63,90,100,83,82,77,49,76,53,50,51,92],[101,93,43,98,89,72,97,78,65,69,54,70,60,61,42,67],[86,87,88,95,96,94]]
def a4w2096_d2_0 : List (List Nat) := readStates a4w2096_dict 281479271743489 42 [] (decHints a4w2096_palS 184 [0x4b2028db002cb9b0,0x10bfb0028eb003,0x10c201ab800131d,0x1c00322d001b3ab0,0x2012c2015b9002b3,0xb00133d003c306b3,0x7b001620132017bb,0x32038b2024c70027,0x324d0023b5b005c,0x135d00a30323b0,0x136d001301b34b,0x9d208d301b307d32,0x201ad206b301a201,0x8b001cd201bd2016,22])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w2096_l2_0 : LevelN true a4w2096_T 2 a4w2096_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w2096_palH 0 []) a4w2096_cfg (LevelN_nil true a4w2096_T 1) rfl rfl (by decide +kernel)
def a4w2096_d2 : List (List Nat) := a4w2096_d2_0
theorem a4w2096_l2 : LevelN true a4w2096_T 2 a4w2096_d2 := a4w2096_l2_0
def a4w2096_x2 : FindBank := .leaf a4w2096_d2
theorem a4w2096_n2 : 42 = a4w2096_d2.length := by decide +kernel
def a4w2096_d3_0 : List (List Nat) := readStates a4w2096_dict 281479271743489 102 [] (decHints a4w2096_palS 516 [0xc201289b001396c0,0x324db0032720247,0x2dd00324eb005322,0x132fb00132ed0013,0x20120b800132cb00,0xc13018c301530132,0x140bac00132fd009,0x13210f0013400f00,0x20134ab001390b00,0x340c00327bc00153,0x3230f0032420f001,0x20125b20139cc001,0xa306b1013220323b,0x3250f0013240f001,0x127b2013bbdc001,0xb201630132203272,0x70f0013260f00138,0x21c0013280f00132,0x201322013ec90013,0xbb0013290f002b13,0xf00132013220134,0xb0f001247b00132a,0x1013303fc2700132,0x2d0f00132c0f002b,0x2f0f00132e0f0013,0x323b20125b40013,0x30d20134b20124c2,0x12c2201301f202b,0xc106b1011f101b33,0xa30131f30121f303,0x5c320138b2016301,0x3251f0013241f001,0x323b0013261f001,0x281f0013271f0011,0x30153201324b0013,0x301a3201391f2001,0x301b1f3016301a1f,0x301c1f301105101b,0x16201a2015301d1f,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w2096_l3_0 : LevelN true a4w2096_T 3 a4w2096_d3_0 :=
  levelStep_fast (nl := 42) (nx := a4w2096_x2) (next := a4w2096_x2) (decHints a4w2096_palH 108 [0xc817b96b796665b0,0xb27b898ba6a725cb,0xb9b31b8b18baa0,0x8ab3bab2b842b3cc,0xc0c83bb3b6c36c43,0xc7c20cbdbcb1c21,0x5eb15ec02dcdb7c0,0xeb45b59b2b52c7cb,0xb4cfb838c3c02cdb,0x74b71b4cfc129c16,113]) a4w2096_cfg a4w2096_l2 a4w2096_n2 rfl (by decide +kernel)
def a4w2096_d3 : List (List Nat) := a4w2096_d3_0
theorem a4w2096_l3 : LevelN true a4w2096_T 3 a4w2096_d3 := a4w2096_l3_0
def a4w2096_x3 : FindBank := .leaf a4w2096_d3
theorem a4w2096_n3 : 102 = a4w2096_d3.length := by decide +kernel
def a4w2096_d4_0 : List (List Nat) := readStates a4w2096_dict 281479271743489 30 [] (decHints a4w2096_palS 179 [0x13246c001324e1f0,0x132480013249b00,0x7c001324ac001322,0xb001324f1f001324,0xc001324bc0013240,0x402f00132201324c,0x132201324dc00132,0x2f00132201324900,0x3220132470013241,0x1320d20132ec4001,0x3013fc301322f220,0x4032f11018c10153,0x1532009c402b])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w2096_l4_0 : LevelN true a4w2096_T 4 a4w2096_d4_0 :=
  levelStep_fast (nl := 102) (nx := a4w2096_x3) (next := a4w2096_x3) (decHints a4w2096_palH 144 [0x9ddcd6bdad9d8d0d,0xbfd51d4edfb46b7b,0x6b1b500bfb93c2be,0x20f02b9b10f00f2d,0xf60fab50f40f30f,0xf72d4b4b90f80f7,0xc0f1fc3b4c0bb0fa,0x1f01ff0fe0f1dd0f,0xdc31f21f8ec3bbb1,0x4b0dbb6c1b51f41f,0x3d71facfb61f5c4b,0x81fbcacbb5b64d9b,0xb91f7b6dab5d2bb5,0xf5c7d3bac3a1f3dc,0xbd1f40cc1f6d1cb1,0xb02fccf1febae1fd,0xf3c7d7c12f5d4d28,0x62f52f8c42f32f22,0x92f82f45b2c0b72f,0x1b9ca2f]) a4w2096_cfg a4w2096_l3 a4w2096_n3 rfl (by decide +kernel)
def a4w2096_d4 : List (List Nat) := a4w2096_d4_0
theorem a4w2096_l4 : LevelN true a4w2096_T 4 a4w2096_d4 := a4w2096_l4_0
def a4w2096_x4 : FindBank := .leaf a4w2096_d4
theorem a4w2096_n4 : 30 = a4w2096_d4.length := by decide +kernel
def a4w2096_d5_0 : List (List Nat) := readStates a4w2096_dict 281479271743489 1 [] (decHints a4w2096_palS 6 [0x13240])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w2096_l5_0 : LevelN true a4w2096_T 5 a4w2096_d5_0 :=
  levelStep_fast (nl := 30) (nx := a4w2096_x4) (next := a4w2096_x4) (decHints a4w2096_palH 30 [0xb18c02b50b2c1c3c,0x9beb463bcb0c5ba7,0x4cabfb94bdb1b9c3,0x8b6b]) a4w2096_cfg a4w2096_l4 a4w2096_n4 rfl (by decide +kernel)
def a4w2096_d5 : List (List Nat) := a4w2096_d5_0
theorem a4w2096_l5 : LevelN true a4w2096_T 5 a4w2096_d5 := a4w2096_l5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w2096_L : LowN true a4w2096_R a4w2096_T 6 := lowSearch a4w2096_B a4w2096_l5 (by decide +kernel)

def a4w1056_T : Nat := 0x420042004200420
def a4w1056_R : List Nat := [0,1,2,3]
def a4w1056_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
theorem a4w1056_B : baseOK a4w1056_T a4w1056_R a4w1056_E = true := by decide +kernel
def a4w1056_Z : List SliceD := []
theorem a4w1056_Z_ok : ∀ s ∈ a4w1056_Z, SliceProp true a4w1056_R a4w1056_T s := fun _ h => by cases h
def a4w1056_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w1056_t : Tabs := (a4w1056_C.map (mkCut true a4w1056_Z),[],[[],[0,2],[0,1,0],[0,1,2],[1,2,1],[2,1,0],[1,0,2,1],[0,1,0,2,1,0]],[5,10],[0,1,2,3,4,6,7,8,9,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w1056_tp : TabsP true a4w1056_R a4w1056_T a4w1056_t := mkTabsP (cutsGood a4w1056_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w1056_PM : List Nat := [32,1024]
def a4w1056_QM : List Nat := [1,2,4,8,16,64,128,256,512,2048,4096,8192,0x4000,0x8000]
def a4w1056_C16 := toC16 a4w1056_t.cuts
def a4w1056_K16 := toC16 (a4w1056_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w1056_cfg : DagCfg true a4w1056_R a4w1056_T a4w1056_E a4w1056_t 0 0 0x3fff 2 14 0x4000 0x4001 0xfffffff a4w1056_PM a4w1056_QM a4w1056_C16 a4w1056_K16 := mkDagCfg a4w1056_B a4w1056_tp (by decide +kernel)
def a4w1056_dict : List (List Nat) := [[0xf0f0,0xcccc,0xaaaa,0xff00,170,204,238,2730,0x8888,0x88aa,0xfafa,0xa0a0,0xf0fc,0xcc00,0xa8a8,0xffcc],[0xfff0,0xffaa,0xeeee,34,0xf8f8,0xeecc,0xff88,0xcc88,0xccc0,160,0x5500,0xaaee,0xf3f0,0xaa00,0x33cc,0xff0a],[236,0x44cc,0xc4c4,0xfaf0,1228,0xfccc,0x4444,3840,0x88cc,0xf500,3598,0xee00,0xfc00,0xeaea,0xfcfc,0x4400],[60,3084,0x4488,0xc4c0,0xf8fc,2798,0x8484,0x88ee,0xee88,0xeec0,0xf3fc,3850,0x5550,0x55aa,0x7700,0xf5f0],[174,0xe0e0,254,2218,3276,3324,4080,0x2aaa,0xbbaa,0x88a8,0xc0f0,0x8aaa,0xc8c8,0xa8a0,0xa8aa,0xaaa8],[0xaacc,0xacac,0xff02,0xff08,0xff80,0xff8a,0xffc8,0xcece,0xeeaa,10,136,2570,0x3300,0xaa22,250,0xf000],[8874,0x8080,0xa0aa,0xaa88,0xaafa,0xaeae,0xecec,0xfefe]]
def a4w1056_palS : List (List Nat) := [[0,1,2,4,3,11,13,14,12,16,9,6,17,18,19,5],[21,8,10,23,20,7,24,25,22,28,29,30,32,33,34,35],[36,37,38,39,26,40,27,41,42,43,44,45,46,15,47,48],[49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64],[65,66,67,68,69,70,71,72,31,73,74,75,76,77,78,79],[80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95],[96,97,98,99,100,101,102,103,104]]
def a4w1056_palH : List (List Nat) := [[2,19,3,0,26,4,9,11,16,83,7,14,13,32,18,22],[5,6,10,12,24,20,71,21,1,35,460,78,357,36,33,42],[688,255,169,8,162,17,45,30,81,186,15,278,86,25,43,62],[311,127,23,125,194,116,167,73,118,40,164,122,173,368,429,172],[464,61,425,28,428,432,427,160,613,180,27,531,281,37,117,466],[596,175,297,458,124,459,60,68,181,143,93,434,303,105,153,38],[165,250,252,190,192,96,79,80,199,200,253,193,239,56,201,39],[131,90,74,161,163,128,132,189,110,29,133,184,439,447,350,617],[44,140,233,653,663,656,265,720,52,581,397,210,76,424,208,612],[270,430,537,615,34,31,652,705,654,727,47,41,46,412,82,510],[251,686,103,87,599,601,598,54,597,692,309,55,662,687,63,477],[176,592,144,371,145,549,66,461,70,218,72,330,699,474,451,177],[315,158,518,571,67,120,529,535,178,305,332,107,701,496,112,396],[298,497,274,111,224,170,294,142,49,237,279,101,138,398,399,115],[185,65,256,137,95,389,388,390,92,352,58,449,448,450,197,97],[69,257,53,243,91,272,293,331,191,273,431,393,337,157,374,299],[166,84,85,360,346,345,347,420,479,119,375]]
def a4w1056_d2_0 : List (List Nat) := readStates a4w1056_dict 281479271743489 25 [] (decHints a4w1056_palS 111 [0xb0046d5d0014d9b0,0x9d21018d1017d4,0x14c1013cab00522c,0x386c005c205b210,0x62101cb101bb6b0,0xb7b0038bd0012ad0,0x2cd0062101cb101b,0xdb101ed101dd4001,0x9fd107c6106])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_l2_0 : LevelN true a4w1056_T 2 a4w1056_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w1056_palH 0 []) a4w1056_cfg (LevelN_nil true a4w1056_T 1) rfl rfl (by decide +kernel)
def a4w1056_d2 : List (List Nat) := a4w1056_d2_0
theorem a4w1056_l2 : LevelN true a4w1056_T 2 a4w1056_d2 := a4w1056_l2_0
def a4w1056_x2 : FindBank := .leaf a4w1056_d2
theorem a4w1056_n2 : 25 = a4w1056_d2.length := by decide +kernel
def a4w1056_d3_0 : List (List Nat) := readStates a4w1056_dict 281479271743489 92 [] (decHints a4w1056_palS 436 [0x9c0017410318c9b0,0xc0b4b003521024ac,0x313c102400f1018,0xf101210f1012bc1,0x17a101230f10122,0x1cb201bb41012cc1,0x314c1012eb106220,0x35b2040f40dc1210,0x450f001b52035c20,0x34ec10126b0b0012,0xdb201fc410127b10,0xb001242c003fb201,0x120c1012a1024eca,0x12eb1014060f2410,0xc0012470f0051210,0x6b0031280f003146,0xdc1210127103190f,0x7c1101b402b40340,0x24b0f00324a0f003,0x74d0f00312c0f001,0x1fc4a00912012201,0x1e0f103fb200d120,0x1f7b00312f0f003,0x2b40312101271032,0x1211f003fb201b40,0x31d2103221f8003,0x22d0031231f00352,0x352035b203400d1,0x31251f0031241f0,0x103271f101261f40,0xc4091f4081f40312,0xb1f408b40a1f401,0x108b5b209620c1f4,0xb1091e1f101c1d1f,0x1b402b1d])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_l3_0 : LevelN true a4w1056_T 3 a4w1056_d3_0 :=
  levelStep_fast (nl := 25) (nx := a4w1056_x2) (next := a4w1056_x2) (decHints a4w1056_palH 58 [0xb0b29d51408d8d33,0xbcdbdad3b12b43f1,0x77b66b8c15b7cdd4,0xb73f63fed8b9d53f,0xf00ffdbb83f9cab9,0xcc3fb3f8a3f10f93,0xfababcce3fd3fbca,0xcb04ff3]) a4w1056_cfg a4w1056_l2 a4w1056_n2 rfl (by decide +kernel)
def a4w1056_d3 : List (List Nat) := a4w1056_d3_0
theorem a4w1056_l3 : LevelN true a4w1056_T 3 a4w1056_d3 := a4w1056_l3_0
def a4w1056_x3 : FindBank := .leaf a4w1056_d3
theorem a4w1056_n3 : 92 = a4w1056_d3.length := by decide +kernel
def a4w1056_d4_0 : List (List Nat) := readStates a4w1056_dict 281479271743489 60 [] (decHints a4w1056_palS 330 [0x31249b003124f1f0,0x1249c00312402f00,0x212f101240b4b003,0x124bc10124ac1031,0x120c10312a101220,0x2b30312201274103,0x2f0b003512101b30,0x32f101240c101242,0x3031220317410312,0x4ab00313b2036409,0x442f0033014013b2,0x2f21031246b00312,0x312462f003120315,0x3128a00312472f00,0x313b208b30312410,0x1031247b0033d120,0x248003124cc00312,0x82f0035210354031,0x121031242d003124,0x312492f0034033d,0x312a2f10312eb40,0x20311d210312b2f1,0x35120313b2031c2f,0x408b401c403d2f40,2347])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_l4_0 : LevelN true a4w1056_T 4 a4w1056_d4_0 :=
  levelStep_fast (nl := 92) (nx := a4w1056_x3) (next := a4w1056_x3) (decHints a4w1056_palH 234 [0xb20f3dc34f24f14f,0xb0ec2944f40f30fd,0xf50f3bac54f5fc8e,0xf84f674f50ffb064,0xb18b0da4fec20f94,0xacb6b0c77bab60ff,0xf5b1ba0ca70ddb7c,0xfb4bc4f20b8c4bb4,0x15f05f4f4fe4fd4f,0xf1c35f80f25f70f,0xf45f0c90fb0fa0f9,0x55fd0f10f30f1cc0,0xd0fa0fe0f0c1dc0f,0xf0f2d85f75f65f1d,0x3c2ca5f95f11f01f,0xf3c1c31f21f11f2b,0xf5fe5fd5fbcc5fb5,0x6f9b4c3dbc41f06f,0x46f36f51f26f41f1,0x1f61f76f66f56fbb,0xf5c96f86f71f5c95,0x6fc6f91f81fb6fa6,0xd5c07ff6fa1fe6fd,0x37f4b1f27f4d17f4,0xf8b5c67f57f1c47f,0x7fe1f87fd1f77fc1,0x7f02ff1fb7f2a7f9,0x7f22f5d12fcd61fc,0x22f08f12ff7fe7fd,0x958f48f38f28f18f,0x8f6d32feb870f68f,0xbb6ca8f98f88f7d7,0x1f6d6cccb8f6cd1f,0x42fc8f6d5dc1feb0,0xf19f09ff8fe8fd8f,0xfd39fa1f71f81f29,0x969f52f59f49f]) a4w1056_cfg a4w1056_l3 a4w1056_n3 rfl (by decide +kernel)
def a4w1056_d4 : List (List Nat) := a4w1056_d4_0
theorem a4w1056_l4 : LevelN true a4w1056_T 4 a4w1056_d4 := a4w1056_l4_0
def a4w1056_x4 : FindBank := .leaf a4w1056_d4
theorem a4w1056_n4 : 60 = a4w1056_d4.length := by decide +kernel
def a4w1056_d5_0 : List (List Nat) := readStates a4w1056_dict 281479271743489 6 [] (decHints a4w1056_palS 40 [0x31240b0031244b0,0x40031248003124a0,0x35120313b2])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_l5_0 : LevelN true a4w1056_T 5 a4w1056_d5_0 :=
  levelStep_fast (nl := 60) (nx := a4w1056_x4) (next := a4w1056_x4) (decHints a4w1056_palH 171 [0xf299fdb89f079f7b,0xbfcec6b9f1bfb3a9,0xb0b578cb0fa1b7b5,0x3be0fe9fd9fc9f06,0x7c4b00f0af1f9f0d,0xb3af2af1afb1f31f,0xfe1f5ac5af7d4afc,0xf91f8af7af8cb16a,0x9af2b92f82f72f62,0xcafbafaaf4ddd40f,0xf0bf0fafeafebdaf,0x82f62fa2f2c2bf1b,0xf5bf21f64bf3bf3c,0x7bf2bc2fb2f6bff1,0xfabfe2fd2f9bf8bf,0xd9c4cdbf3ccbf2bb,0x32ffbfebfd2fb2f3,0xff2fa2f2c5d0cfbb,0xf1cf913f03f92f03,0xcf3cf2cff2f72f02,0xcf23fbd52f5cf7d4,0xfacf9cf8cf7cf1d6,0xc13fccf2d49badbc,0xfe2f33fdc3d9c4c6,0xdffcfecffcdcf33,0xc2fb01df60f23fc6,0x51df780df761dfdc,0xd21dff0f821dfc]) a4w1056_cfg a4w1056_l4 a4w1056_n4 rfl (by decide +kernel)
def a4w1056_d5 : List (List Nat) := a4w1056_d5_0
theorem a4w1056_l5 : LevelN true a4w1056_T 5 a4w1056_d5 := a4w1056_l5_0
def a4w1056_x5 : FindBank := .leaf a4w1056_d5
theorem a4w1056_n5 : 6 = a4w1056_d5.length := by decide +kernel
def a4w1056_d6_0 : List (List Nat) := readStates a4w1056_dict 281479271743489 1 [] (decHints a4w1056_palS 6 [0x31240])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_l6_0 : LevelN true a4w1056_T 6 a4w1056_d6_0 :=
  levelStep_fast (nl := 6) (nx := a4w1056_x5) (next := a4w1056_x5) (decHints a4w1056_palH 24 [0x380f41a5b23b9b50,0xf2ddb762c6b80b4c,0xcc8bed42]) a4w1056_cfg a4w1056_l5 a4w1056_n5 rfl (by decide +kernel)
def a4w1056_d6 : List (List Nat) := a4w1056_d6_0
theorem a4w1056_l6 : LevelN true a4w1056_T 6 a4w1056_d6 := a4w1056_l6_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w1056_L : LowN true a4w1056_R a4w1056_T 7 := lowSearch a4w1056_B a4w1056_l6 (by decide +kernel)

def a4w3188_T : Nat := 0xc740c740c740c74
def a4w3188_R : List Nat := [0,1,2,3]
def a4w3188_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem a4w3188_B : baseOK a4w3188_T a4w3188_R a4w3188_E = true := by decide +kernel
def a4w3188_Z : List SliceD := []
theorem a4w3188_Z_ok : ∀ s ∈ a4w3188_Z, SliceProp true a4w3188_R a4w3188_T s := fun _ h => by cases h
def a4w3188_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w3188_t : Tabs := (a4w3188_C.map (mkCut true a4w3188_Z),[],[[]],[2,4,5,6,10,11],[0,1,3,7,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w3188_tp : TabsP true a4w3188_R a4w3188_T a4w3188_t := mkTabsP (cutsGood a4w3188_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w3188_PM : List Nat := [4,16,32,64,1024,2048]
def a4w3188_QM : List Nat := [1,2,8,128,256,512,4096,8192,0x4000,0x8000]
def a4w3188_C16 := toC16 a4w3188_t.cuts
def a4w3188_K16 := toC16 (a4w3188_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w3188_cfg : DagCfg true a4w3188_R a4w3188_T a4w3188_E a4w3188_t 0 0 1023 6 10 1024 0x4010040100401 0xfffffffffffffff a4w3188_PM a4w3188_QM a4w3188_C16 a4w3188_K16 := mkDagCfg a4w3188_B a4w3188_tp (by decide +kernel)
def a4w3188_dict : List (List Nat) := [[0xf0f0,0xcccc,0xff00,0xaaaa,170,0x8888,0xffaa,0x4444,240,0xf000,3084,0xfcfc,68,136,250,252],[2730,3276,8874,0x5454,0x5544,0x88aa,0x8a8a,0x8c8c,0xa0aa,0xa8a8,0xaa88,0xc0f0,0xf030,0xfa00,0xfc00,0xf0fc],[0xf3f0,0xdcdc,0xfccc,0xafaa,0xbaba,0xbbaa,0xcc44,0xcc88,0xeeaa,0xfaaa,0xff44,0xff88,204,2570,3840,8738],[0x3030,0x3300,0x5050,0x5500,0xa0a0,0xaa00,0xc0c0,0xcc00,0xeeee,0xfafa,0xffcc,0xfff0]]
def a4w3188_palS : List (List Nat) := [[0,1,3,2,4,7,6,5,9,10,11,8,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60]]
def a4w3188_palH : List (List Nat) := [[5,12,1,0,3,2,9,16,13,17,4,41,25,21,19,18],[24,20,11,8,10,26,6,22,14,27,7,23,15,35,28,32],[33,34,29,39,30,40,37,38,31,36]]
def a4w3188_d3_0 : List (List Nat) := readStates a4w3188_dict 281479271743489 42 [] (decHints a4w3188_palS 223 [0x7002133b002132b0,0x520213019310138,0xb001345b001344b0,0x147b00216a002136,0x2160b002138b002,0x3ab002139b002131,0x21b11021360021,0xdb00213cb00213bb,0x13fb00213eb00214,0x231c4002130c002,0x304c203c13022c31,0x10217c1026c3025c,0x3ac002139c0028c1,0x213cc00213bc0021,0x1021ec300213dc00,0x5201d200d2302fc1,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3188_l3_0 : LevelN true a4w3188_T 3 a4w3188_d3_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w3188_palH 0 []) a4w3188_cfg (LevelN_nil true a4w3188_T 2) rfl rfl (by decide +kernel)
def a4w3188_d3 : List (List Nat) := a4w3188_d3_0
theorem a4w3188_l3 : LevelN true a4w3188_T 3 a4w3188_d3 := a4w3188_l3_0
def a4w3188_x3 : FindBank := .leaf a4w3188_d3
theorem a4w3188_n3 : 42 = a4w3188_d3.length := by decide +kernel
def a4w3188_d4_0 : List (List Nat) := readStates a4w3188_dict 281479271743489 28 [] (decHints a4w3188_palS 169 [0x42d0021310213470,0x343d002134800213,0x1344d002134a0021,0x1346d0021345d002,0x1340b0021347d002,0x21348d00213102,0x310213460021349d,0x34bd002134ad0021,0x13dd10213cd40021,0x1302193021ed3102,0xf40522021b202fd,0x52130010f400])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3188_l4_0 : LevelN true a4w3188_T 4 a4w3188_d4_0 :=
  levelStep_fast (nl := 42) (nx := a4w3188_x3) (next := a4w3188_x3) (decHints a4w3188_palH 60 [0x51b3c32540b02c20,0x7c4b6c3b5c72b4c6,0x110b6b9c38c7115b,0x8bcc87bbca692ac8,0xebdbcb9bbab9bdc4,0xa3ec1c0c0fb]) a4w3188_cfg a4w3188_l3 a4w3188_n3 rfl (by decide +kernel)
def a4w3188_d4 : List (List Nat) := a4w3188_d4_0
theorem a4w3188_l4 : LevelN true a4w3188_T 4 a4w3188_d4 := a4w3188_l4_0
def a4w3188_x4 : FindBank := .leaf a4w3188_d4
theorem a4w3188_n4 : 28 = a4w3188_d4.length := by decide +kernel
def a4w3188_d5_0 : List (List Nat) := readStates a4w3188_dict 281479271743489 1 [] (decHints a4w3188_palS 6 [0x21340])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3188_l5_0 : LevelN true a4w3188_T 5 a4w3188_d5_0 :=
  levelStep_fast (nl := 28) (nx := a4w3188_x4) (next := a4w3188_x4) (decHints a4w3188_palH 28 [0xacb77b9bfb6b1cdb,0x8b00c4b823eb5b91,0xbb4ab2b651b3b]) a4w3188_cfg a4w3188_l4 a4w3188_n4 rfl (by decide +kernel)
def a4w3188_d5 : List (List Nat) := a4w3188_d5_0
theorem a4w3188_l5 : LevelN true a4w3188_T 5 a4w3188_d5 := a4w3188_l5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3188_L : LowN true a4w3188_R a4w3188_T 6 := lowSearch a4w3188_B a4w3188_l5 (by decide +kernel)

def a4w224_T : Nat := 0xe000e000e000e0
def a4w224_R : List Nat := [0,1,2,3]
def a4w224_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13)]
theorem a4w224_B : baseOK a4w224_T a4w224_R a4w224_E = true := by decide +kernel
def a4w224_Z : List SliceD := []
theorem a4w224_Z_ok : ∀ s ∈ a4w224_Z, SliceProp true a4w224_R a4w224_T s := fun _ h => by cases h
def a4w224_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w224_t : Tabs := (a4w224_C.map (mkCut true a4w224_Z),[],[[]],[5,6,7],[0,1,2,3,4,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w224_tp : TabsP true a4w224_R a4w224_T a4w224_t := mkTabsP (cutsGood a4w224_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w224_PM : List Nat := [32,64,128]
def a4w224_QM : List Nat := [1,2,4,8,16,256,512,1024,2048,4096,8192,0x4000,0x8000]
def a4w224_C16 := toC16 a4w224_t.cuts
def a4w224_K16 := toC16 (a4w224_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w224_cfg : DagCfg true a4w224_R a4w224_T a4w224_E a4w224_t 0 0 8191 3 13 8192 0x4002001 0x7fffffffff a4w224_PM a4w224_QM a4w224_C16 a4w224_K16 := mkDagCfg a4w224_B a4w224_tp (by decide +kernel)
def a4w224_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00]]
def a4w224_palS : List (List Nat) := [[0,1,2,3,4]]
def a4w224_palH : List (List Nat) := []
def a4w224_d2_0 : List (List Nat) := readStates a4w224_dict 281479271743489 1 [] (decHints a4w224_palS 6 [0x43210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w224_l2_0 : LevelN true a4w224_T 2 a4w224_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w224_palH 0 []) a4w224_cfg (LevelN_nil true a4w224_T 1) rfl rfl (by decide +kernel)
def a4w224_d2 : List (List Nat) := a4w224_d2_0
theorem a4w224_l2 : LevelN true a4w224_T 2 a4w224_d2 := a4w224_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w224_L : LowN true a4w224_R a4w224_T 3 := lowSearch a4w224_B a4w224_l2 (by decide +kernel)

def a4w3396_T : Nat := 0xd440d440d440d44
def a4w3396_R : List Nat := [0,1,2,3]
def a4w3396_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
theorem a4w3396_B : baseOK a4w3396_T a4w3396_R a4w3396_E = true := by decide +kernel
def a4w3396_Z : List SliceD := []
theorem a4w3396_Z_ok : ∀ s ∈ a4w3396_Z, SliceProp true a4w3396_R a4w3396_T s := fun _ h => by cases h
def a4w3396_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w3396_t : Tabs := (a4w3396_C.map (mkCut true a4w3396_Z),[],[[]],[2,6,8,10,11],[0,1,3,4,5,7,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w3396_tp : TabsP true a4w3396_R a4w3396_T a4w3396_t := mkTabsP (cutsGood a4w3396_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w3396_PM : List Nat := [4,64,256,1024,2048]
def a4w3396_QM : List Nat := [1,2,8,16,32,128,512,4096,8192,0x4000,0x8000]
def a4w3396_C16 := toC16 a4w3396_t.cuts
def a4w3396_K16 := toC16 (a4w3396_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w3396_cfg : DagCfg true a4w3396_R a4w3396_T a4w3396_E a4w3396_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff a4w3396_PM a4w3396_QM a4w3396_C16 a4w3396_K16 := mkDagCfg a4w3396_B a4w3396_tp (by decide +kernel)
def a4w3396_dict : List (List Nat) := [[0xaaaa,0xff00,0xcccc,0xf0f0,3840,0xf000,3276,0xfaaa,0x4444,0x88cc,0xeeaa,0xdd00,0xf2f2,204,2730,0x5500],[0xcc00,0xffaa,8738,0xfccc,3850,3852,8874,0x4c4c,0x5544,0x5f00,0x8a8a,0xaa88,0xcc44,0xcf00,0xd0d0,0xf030],[0xf050,0xf0a0,0xf0c0,0xff22,0xff30,0xffa0,0xf0fa,0xf0fc,0xccee,0xddcc,0xecec,0xbaba,170,240,2570,3084],[0x3030,0x3300,0x5050,0x8888,0xa0a0,0xaa00,0xc0c0,0xeeee,0xfafa,0xfcfc,0xffcc,0xfff0]]
def a4w3396_palS : List (List Nat) := [[0,2,4,1,3,6,5,8,9,7,10,11,12,13,14,16],[17,18,19,20,15,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60]]
def a4w3396_palH : List (List Nat) := [[0,4,6,5,7,1,2,3,24,9,12,8,20,25,22,23],[18,21,17,14,16,13,10,19,15,11,35,32,26,33,34,29],[40,30,36,37,31,41,43,39,42,38,27,28]]
def a4w3396_d2_0 : List (List Nat) := readStates a4w3396_dict 281479271743489 7 [] (decHints a4w3396_palS 30 [0x4303a60017303690,0x12b3021b8007100b,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3396_l2_0 : LevelN true a4w3396_T 2 a4w3396_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w3396_palH 0 []) a4w3396_cfg (LevelN_nil true a4w3396_T 1) rfl rfl (by decide +kernel)
def a4w3396_d2 : List (List Nat) := a4w3396_d2_0
theorem a4w3396_l2 : LevelN true a4w3396_T 2 a4w3396_d2 := a4w3396_l2_0
def a4w3396_x2 : FindBank := .leaf a4w3396_d2
theorem a4w3396_n2 : 7 = a4w3396_d2.length := by decide +kernel
def a4w3396_d3_0 : List (List Nat) := readStates a4w3396_dict 281479271743489 44 [] (decHints a4w3396_palS 215 [0x2101549b004363b0,0x4b60012101539001,0x140541045b33043,0x43bb00143ab006b4,0x124cb001287b001,0xb00124eb00123db0,0x240c00123a00243f,0x122c3001241c001,0x21b1014c1023c43,0xc1016c1015c10151,0xac409c21018c1017,0x101dc101cc10bc40,0x12fc3012ec3012b,0x8b23018b530120d3,0x120b4001241d001,0x172301753])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3396_l3_0 : LevelN true a4w3396_T 3 a4w3396_d3_0 :=
  levelStep_fast (nl := 7) (nx := a4w3396_x2) (next := a4w3396_x2) (decHints a4w3396_palH 16 [0x1157236320176005]) a4w3396_cfg a4w3396_l2 a4w3396_n2 rfl (by decide +kernel)
def a4w3396_d3 : List (List Nat) := a4w3396_d3_0
theorem a4w3396_l3 : LevelN true a4w3396_T 3 a4w3396_d3 := a4w3396_l3_0
def a4w3396_x3 : FindBank := .leaf a4w3396_d3
theorem a4w3396_n3 : 44 = a4w3396_d3.length := by decide +kernel
def a4w3396_d4_0 : List (List Nat) := readStates a4w3396_dict 281479271743489 26 [] (decHints a4w3396_palS 154 [0x12433b0012432d0,0x12434d0012433d0,0x40124360012435d0,0x2436d0012437b001,0x124380012437d001,0x12434b0012438d00,0x1243ad0012439d00,0x124cd3001243bd00,0x1012dd4301245b30,0xfd401ed210140125,0x10f2000f206b1401,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3396_l4_0 : LevelN true a4w3396_T 4 a4w3396_d4_0 :=
  levelStep_fast (nl := 44) (nx := a4w3396_x3) (next := a4w3396_x3) (decHints a4w3396_palH 54 [0x44802b2c1c0c1bfb,0x5ca4b4c3b3c02398,0x8b8c37b7ca6b6c5b,0x41cc6bc2abac9b9c,0xcbbbfc90b47ec5dc,0xbeb0ddb]) a4w3396_cfg a4w3396_l3 a4w3396_n3 rfl (by decide +kernel)
def a4w3396_d4 : List (List Nat) := a4w3396_d4_0
theorem a4w3396_l4 : LevelN true a4w3396_T 4 a4w3396_d4 := a4w3396_l4_0
def a4w3396_x4 : FindBank := .leaf a4w3396_d4
theorem a4w3396_n4 : 26 = a4w3396_d4.length := by decide +kernel
def a4w3396_d5_0 : List (List Nat) := readStates a4w3396_dict 281479271743489 1 [] (decHints a4w3396_palS 6 [0x12430])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3396_l5_0 : LevelN true a4w3396_T 5 a4w3396_d5_0 :=
  levelStep_fast (nl := 26) (nx := a4w3396_x4) (next := a4w3396_x4) (decHints a4w3396_palH 26 [0xdbeb76b8bbb45bab,0x9587b0b13b9ba04b,0x2362b1bcb]) a4w3396_cfg a4w3396_l4 a4w3396_n4 rfl (by decide +kernel)
def a4w3396_d5 : List (List Nat) := a4w3396_d5_0
theorem a4w3396_l5 : LevelN true a4w3396_T 5 a4w3396_d5 := a4w3396_l5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w3396_L : LowN true a4w3396_R a4w3396_T 6 := lowSearch a4w3396_B a4w3396_l5 (by decide +kernel)

def a4w53312_T : Nat := 0xd040d040d040d040
def a4w53312_R : List Nat := [0,1,2,3]
def a4w53312_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12)]
theorem a4w53312_B : baseOK a4w53312_T a4w53312_R a4w53312_E = true := by decide +kernel
def a4w53312_Z : List SliceD := []
theorem a4w53312_Z_ok : ∀ s ∈ a4w53312_Z, SliceProp true a4w53312_R a4w53312_T s := fun _ h => by cases h
def a4w53312_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w53312_t : Tabs := (a4w53312_C.map (mkCut true a4w53312_Z),[],[[]],[6,12,14,15],[0,1,2,3,4,5,7,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem a4w53312_tp : TabsP true a4w53312_R a4w53312_T a4w53312_t := mkTabsP (cutsGood a4w53312_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w53312_PM : List Nat := [64,4096,0x4000,0x8000]
def a4w53312_QM : List Nat := [1,2,4,8,16,32,128,256,512,1024,2048,8192]
def a4w53312_C16 := toC16 a4w53312_t.cuts
def a4w53312_K16 := toC16 (a4w53312_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w53312_cfg : DagCfg true a4w53312_R a4w53312_T a4w53312_E a4w53312_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff a4w53312_PM a4w53312_QM a4w53312_C16 a4w53312_K16 := mkDagCfg a4w53312_B a4w53312_tp (by decide +kernel)
def a4w53312_dict : List (List Nat) := [[0xf0f0,0xff00,0xcccc,0xaaaa,0x5050,0xc0c0,0xf000,240,0x3030,0xa0a0]]
def a4w53312_palS : List (List Nat) := [[0,1,2,3,4,6,7,5,8,9,10]]
def a4w53312_palH : List (List Nat) := [[0,1,2,3,4,5]]
def a4w53312_d2_0 : List (List Nat) := readStates a4w53312_dict 281479271743489 3 [] (decHints a4w53312_palS 14 [0x6540063102570])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w53312_l2_0 : LevelN true a4w53312_T 2 a4w53312_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w53312_palH 0 []) a4w53312_cfg (LevelN_nil true a4w53312_T 1) rfl rfl (by decide +kernel)
def a4w53312_d2 : List (List Nat) := a4w53312_d2_0
theorem a4w53312_l2 : LevelN true a4w53312_T 2 a4w53312_d2 := a4w53312_l2_0
def a4w53312_x2 : FindBank := .leaf a4w53312_d2
theorem a4w53312_n2 : 3 = a4w53312_d2.length := by decide +kernel
def a4w53312_d3_0 : List (List Nat) := readStates a4w53312_dict 281479271743489 6 [] (decHints a4w53312_palS 35 [0x1370021490013480,0x310215400213a002,22])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w53312_l3_0 : LevelN true a4w53312_T 3 a4w53312_d3_0 :=
  levelStep_fast (nl := 3) (nx := a4w53312_x2) (next := a4w53312_x2) (decHints a4w53312_palH 6 [0x212010]) a4w53312_cfg a4w53312_l2 a4w53312_n2 rfl (by decide +kernel)
def a4w53312_d3 : List (List Nat) := a4w53312_d3_0
theorem a4w53312_l3 : LevelN true a4w53312_T 3 a4w53312_d3 := a4w53312_l3_0
def a4w53312_x3 : FindBank := .leaf a4w53312_d3
theorem a4w53312_n3 : 6 = a4w53312_d3.length := by decide +kernel
def a4w53312_d4_0 : List (List Nat) := readStates a4w53312_dict 281479271743489 1 [] (decHints a4w53312_palS 6 [0x21340])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w53312_l4_0 : LevelN true a4w53312_T 4 a4w53312_d4_0 :=
  levelStep_fast (nl := 6) (nx := a4w53312_x3) (next := a4w53312_x3) (decHints a4w53312_palH 6 [0x51423]) a4w53312_cfg a4w53312_l3 a4w53312_n3 rfl (by decide +kernel)
def a4w53312_d4 : List (List Nat) := a4w53312_d4_0
theorem a4w53312_l4 : LevelN true a4w53312_T 4 a4w53312_d4 := a4w53312_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w53312_L : LowN true a4w53312_R a4w53312_T 5 := lowSearch a4w53312_B a4w53312_l4 (by decide +kernel)

def a4w78_T : Nat := 0x4e004e004e004e
def a4w78_R : List Nat := [0,1,2,3]
def a4w78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem a4w78_B : baseOK a4w78_T a4w78_R a4w78_E = true := by decide +kernel
def a4w78_Z : List SliceD := []
theorem a4w78_Z_ok : ∀ s ∈ a4w78_Z, SliceProp true a4w78_R a4w78_T s := fun _ h => by cases h
def a4w78_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w78_t : Tabs := (a4w78_C.map (mkCut true a4w78_Z),[],[[]],[1,2,3,6],[0,4,5,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w78_tp : TabsP true a4w78_R a4w78_T a4w78_t := mkTabsP (cutsGood a4w78_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w78_PM : List Nat := [2,4,8,64]
def a4w78_QM : List Nat := [1,16,32,128,256,512,1024,2048,4096,8192,0x4000,0x8000]
def a4w78_C16 := toC16 a4w78_t.cuts
def a4w78_K16 := toC16 (a4w78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w78_cfg : DagCfg true a4w78_R a4w78_T a4w78_E a4w78_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff a4w78_PM a4w78_QM a4w78_C16 a4w78_K16 := mkDagCfg a4w78_B a4w78_tp (by decide +kernel)
def a4w78_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00]]
def a4w78_palS : List (List Nat) := [[0,1,2,3,4]]
def a4w78_palH : List (List Nat) := []
def a4w78_d3_0 : List (List Nat) := readStates a4w78_dict 281479271743489 1 [] (decHints a4w78_palS 6 [0x43210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w78_l3_0 : LevelN true a4w78_T 3 a4w78_d3_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w78_palH 0 []) a4w78_cfg (LevelN_nil true a4w78_T 2) rfl rfl (by decide +kernel)
def a4w78_d3 : List (List Nat) := a4w78_d3_0
theorem a4w78_l3 : LevelN true a4w78_T 3 a4w78_d3 := a4w78_l3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w78_L : LowN true a4w78_R a4w78_T 4 := lowSearch a4w78_B a4w78_l3 (by decide +kernel)

def a4w20032_T : Nat := 0x4e404e404e404e40
def a4w20032_R : List Nat := [0,1,2,3]
def a4w20032_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
theorem a4w20032_B : baseOK a4w20032_T a4w20032_R a4w20032_E = true := by decide +kernel
def a4w20032_Z : List SliceD := []
theorem a4w20032_Z_ok : ∀ s ∈ a4w20032_Z, SliceProp true a4w20032_R a4w20032_T s := fun _ h => by cases h
def a4w20032_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w20032_t : Tabs := (a4w20032_C.map (mkCut true a4w20032_Z),[],[[]],[6,9,10,11,14],[0,1,2,3,4,5,7,8,12,13,15])
set_option maxHeartbeats 0 in
theorem a4w20032_tp : TabsP true a4w20032_R a4w20032_T a4w20032_t := mkTabsP (cutsGood a4w20032_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w20032_PM : List Nat := [64,512,1024,2048,0x4000]
def a4w20032_QM : List Nat := [1,2,4,8,16,32,128,256,4096,8192,0x8000]
def a4w20032_C16 := toC16 a4w20032_t.cuts
def a4w20032_K16 := toC16 (a4w20032_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w20032_cfg : DagCfg true a4w20032_R a4w20032_T a4w20032_E a4w20032_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff a4w20032_PM a4w20032_QM a4w20032_C16 a4w20032_K16 := mkDagCfg a4w20032_B a4w20032_tp (by decide +kernel)
def a4w20032_dict : List (List Nat) := [[0xaaaa,0xf0f0,0xcccc,0xff00,3840,0x4444,0xfff0,0xeeee]]
def a4w20032_palS : List (List Nat) := [[0,1,2,3,4,5,6,7,8]]
def a4w20032_palH : List (List Nat) := [[3,1,2,0]]
def a4w20032_d3_0 : List (List Nat) := readStates a4w20032_dict 281479271743489 4 [] (decHints a4w20032_palS 23 [0x2310042160023150,0x428107])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w20032_l3_0 : LevelN true a4w20032_T 3 a4w20032_d3_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w20032_palH 0 []) a4w20032_cfg (LevelN_nil true a4w20032_T 2) rfl rfl (by decide +kernel)
def a4w20032_d3 : List (List Nat) := a4w20032_d3_0
theorem a4w20032_l3 : LevelN true a4w20032_T 3 a4w20032_d3 := a4w20032_l3_0
def a4w20032_x3 : FindBank := .leaf a4w20032_d3
theorem a4w20032_n3 : 4 = a4w20032_d3.length := by decide +kernel
def a4w20032_d4_0 : List (List Nat) := readStates a4w20032_dict 281479271743489 1 [] (decHints a4w20032_palS 6 [0x42310])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w20032_l4_0 : LevelN true a4w20032_T 4 a4w20032_d4_0 :=
  levelStep_fast (nl := 4) (nx := a4w20032_x3) (next := a4w20032_x3) (decHints a4w20032_palH 4 [0x3210]) a4w20032_cfg a4w20032_l3 a4w20032_n3 rfl (by decide +kernel)
def a4w20032_d4 : List (List Nat) := a4w20032_d4_0
theorem a4w20032_l4 : LevelN true a4w20032_T 4 a4w20032_d4 := a4w20032_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w20032_L : LowN true a4w20032_R a4w20032_T 5 := lowSearch a4w20032_B a4w20032_l4 (by decide +kernel)

def a4w208_T : Nat := 0xd000d000d000d0
def a4w208_R : List Nat := [0,1,2,3]
def a4w208_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,4,12)]
theorem a4w208_B : baseOK a4w208_T a4w208_R a4w208_E = true := by decide +kernel
def a4w208_Z : List SliceD := []
theorem a4w208_Z_ok : ∀ s ∈ a4w208_Z, SliceProp true a4w208_R a4w208_T s := fun _ h => by cases h
def a4w208_C : List (Nat × List (Nat × Nat × Nat)) := []
def a4w208_t : Tabs := (a4w208_C.map (mkCut true a4w208_Z),[],[[]],[4,6,7],[0,1,2,3,5,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem a4w208_tp : TabsP true a4w208_R a4w208_T a4w208_t := mkTabsP (cutsGood a4w208_Z_ok (by decide +kernel)) (by decide +kernel)
def a4w208_PM : List Nat := [16,64,128]
def a4w208_QM : List Nat := [1,2,4,8,32,256,512,1024,2048,4096,8192,0x4000,0x8000]
def a4w208_C16 := toC16 a4w208_t.cuts
def a4w208_K16 := toC16 (a4w208_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a4w208_cfg : DagCfg true a4w208_R a4w208_T a4w208_E a4w208_t 0 0 8191 3 13 8192 0x4002001 0x7fffffffff a4w208_PM a4w208_QM a4w208_C16 a4w208_K16 := mkDagCfg a4w208_B a4w208_tp (by decide +kernel)
def a4w208_dict : List (List Nat) := [[0xaaaa,0xcccc,0xf0f0,0xff00]]
def a4w208_palS : List (List Nat) := [[0,1,2,3,4]]
def a4w208_palH : List (List Nat) := []
def a4w208_d2_0 : List (List Nat) := readStates a4w208_dict 281479271743489 1 [] (decHints a4w208_palS 6 [0x43210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w208_l2_0 : LevelN true a4w208_T 2 a4w208_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a4w208_palH 0 []) a4w208_cfg (LevelN_nil true a4w208_T 1) rfl rfl (by decide +kernel)
def a4w208_d2 : List (List Nat) := a4w208_d2_0
theorem a4w208_l2 : LevelN true a4w208_T 2 a4w208_d2 := a4w208_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4w208_L : LowN true a4w208_R a4w208_T 3 := lowSearch a4w208_B a4w208_l2 (by decide +kernel)

def a3w46_T : Nat := 0x2e2e2e2e2e2e2e2e
def a3w46_R : List Nat := [0,1,2]
def a3w46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem a3w46_B : baseOK a3w46_T a3w46_R a3w46_E = true := by decide +kernel
def a3w46_Z : List SliceD := []
theorem a3w46_Z_ok : ∀ s ∈ a3w46_Z, SliceProp true a3w46_R a3w46_T s := fun _ h => by cases h
def a3w46_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w46_t : Tabs := (a3w46_C.map (mkCut true a3w46_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem a3w46_tp : TabsP true a3w46_R a3w46_T a3w46_t := mkTabsP (cutsGood a3w46_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w46_PM : List Nat := [2,4,8,32]
def a3w46_QM : List Nat := [1,16,64,128]
def a3w46_C16 := toC16 a3w46_t.cuts
def a3w46_K16 := toC16 (a3w46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w46_cfg : DagCfg true a3w46_R a3w46_T a3w46_E a3w46_t 0 0 15 4 4 16 4369 0xffff a3w46_PM a3w46_QM a3w46_C16 a3w46_K16 := mkDagCfg a3w46_B a3w46_tp (by decide +kernel)
def a3w46_dict : List (List Nat) := [[170,204,240]]
def a3w46_palS : List (List Nat) := [[0,1,2,3]]
def a3w46_palH : List (List Nat) := []
def a3w46_d2_0 : List (List Nat) := readStates a3w46_dict 72340172838076673 1 [] (decHints a3w46_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w46_l2_0 : LevelN true a3w46_T 2 a3w46_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w46_palH 0 []) a3w46_cfg (LevelN_nil true a3w46_T 1) rfl rfl (by decide +kernel)
def a3w46_d2 : List (List Nat) := a3w46_d2_0
theorem a3w46_l2 : LevelN true a3w46_T 2 a3w46_d2 := a3w46_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w46_L : LowN true a3w46_R a3w46_T 3 := lowSearch a3w46_B a3w46_l2 (by decide +kernel)

def a3w36_T : Nat := 0x2424242424242424
def a3w36_R : List Nat := [0,1,2]
def a3w36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
theorem a3w36_B : baseOK a3w36_T a3w36_R a3w36_E = true := by decide +kernel
def a3w36_Z : List SliceD := []
theorem a3w36_Z_ok : ∀ s ∈ a3w36_Z, SliceProp true a3w36_R a3w36_T s := fun _ h => by cases h
def a3w36_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w36_t : Tabs := (a3w36_C.map (mkCut true a3w36_Z),[],[[]],[2,5],[0,1,3,4,6,7])
set_option maxHeartbeats 0 in
theorem a3w36_tp : TabsP true a3w36_R a3w36_T a3w36_t := mkTabsP (cutsGood a3w36_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w36_PM : List Nat := [4,32]
def a3w36_QM : List Nat := [1,2,8,16,64,128]
def a3w36_C16 := toC16 a3w36_t.cuts
def a3w36_K16 := toC16 (a3w36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w36_cfg : DagCfg true a3w36_R a3w36_T a3w36_E a3w36_t 0 0 63 2 6 64 65 4095 a3w36_PM a3w36_QM a3w36_C16 a3w36_K16 := mkDagCfg a3w36_B a3w36_tp (by decide +kernel)
def a3w36_dict : List (List Nat) := [[170,204,240,12,48,34,68,160,250,14,42,84,112,140,168,196],[224,248,206,220,234,10,80,136,192,238,252]]
def a3w36_palS : List (List Nat) := [[0,3,2,1,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23,24,25,26,27]]
def a3w36_palH : List (List Nat) := [[0,2,7,9,6,11,5,3,10,1,8,4,12,13,14]]
def a3w36_d2_0 : List (List Nat) := readStates a3w36_dict 72340172838076673 15 [] (decHints a3w36_palS 70 [0x1760023a003540,0x232b00121b00120b,0x24b0092800133b00,0x7b206b23015b3001,0x1ab20019b3018b30,0])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w36_l2_0 : LevelN true a3w36_T 2 a3w36_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w36_palH 0 []) a3w36_cfg (LevelN_nil true a3w36_T 1) rfl rfl (by decide +kernel)
def a3w36_d2 : List (List Nat) := a3w36_d2_0
theorem a3w36_l2 : LevelN true a3w36_T 2 a3w36_d2 := a3w36_l2_0
def a3w36_x2 : FindBank := .leaf a3w36_d2
theorem a3w36_n2 : 15 = a3w36_d2.length := by decide +kernel
def a3w36_d3_0 : List (List Nat) := readStates a3w36_dict 72340172838076673 12 [] (decHints a3w36_palS 66 [0x3600123400123bb0,0x12370012350012,0x3800123db00123cb,0x1fb23012eb30012,0xc10912])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w36_l3_0 : LevelN true a3w36_T 3 a3w36_d3_0 :=
  levelStep_fast (nl := 15) (nx := a3w36_x2) (next := a3w36_x2) (decHints a3w36_palH 18 [0x73b26542b101031b,0xba298]) a3w36_cfg a3w36_l2 a3w36_n2 rfl (by decide +kernel)
def a3w36_d3 : List (List Nat) := a3w36_d3_0
theorem a3w36_l3 : LevelN true a3w36_T 3 a3w36_d3 := a3w36_l3_0
def a3w36_x3 : FindBank := .leaf a3w36_d3
theorem a3w36_n3 : 12 = a3w36_d3.length := by decide +kernel
def a3w36_d4_0 : List (List Nat) := readStates a3w36_dict 72340172838076673 1 [] (decHints a3w36_palS 5 [4656])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w36_l4_0 : LevelN true a3w36_T 4 a3w36_d4_0 :=
  levelStep_fast (nl := 12) (nx := a3w36_x3) (next := a3w36_x3) (decHints a3w36_palH 12 [0x795a60820b134]) a3w36_cfg a3w36_l3 a3w36_n3 rfl (by decide +kernel)
def a3w36_d4 : List (List Nat) := a3w36_d4_0
theorem a3w36_l4 : LevelN true a3w36_T 4 a3w36_d4 := a3w36_l4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w36_L : LowN true a3w36_R a3w36_T 5 := lowSearch a3w36_B a3w36_l4 (by decide +kernel)

def a3w58_T : Nat := 0x3a3a3a3a3a3a3a3a
def a3w58_R : List Nat := [0,1,2]
def a3w58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem a3w58_B : baseOK a3w58_T a3w58_R a3w58_E = true := by decide +kernel
def a3w58_Z : List SliceD := []
theorem a3w58_Z_ok : ∀ s ∈ a3w58_Z, SliceProp true a3w58_R a3w58_T s := fun _ h => by cases h
def a3w58_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w58_t : Tabs := (a3w58_C.map (mkCut true a3w58_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem a3w58_tp : TabsP true a3w58_R a3w58_T a3w58_t := mkTabsP (cutsGood a3w58_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w58_PM : List Nat := [2,8,16,32]
def a3w58_QM : List Nat := [1,4,64,128]
def a3w58_C16 := toC16 a3w58_t.cuts
def a3w58_K16 := toC16 (a3w58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w58_cfg : DagCfg true a3w58_R a3w58_T a3w58_E a3w58_t 0 0 15 4 4 16 4369 0xffff a3w58_PM a3w58_QM a3w58_C16 a3w58_K16 := mkDagCfg a3w58_B a3w58_tp (by decide +kernel)
def a3w58_dict : List (List Nat) := [[170,204,240]]
def a3w58_palS : List (List Nat) := [[0,1,2,3]]
def a3w58_palH : List (List Nat) := []
def a3w58_d2_0 : List (List Nat) := readStates a3w58_dict 72340172838076673 1 [] (decHints a3w58_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w58_l2_0 : LevelN true a3w58_T 2 a3w58_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w58_palH 0 []) a3w58_cfg (LevelN_nil true a3w58_T 1) rfl rfl (by decide +kernel)
def a3w58_d2 : List (List Nat) := a3w58_d2_0
theorem a3w58_l2 : LevelN true a3w58_T 2 a3w58_d2 := a3w58_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w58_L : LowN true a3w58_R a3w58_T 3 := lowSearch a3w58_B a3w58_l2 (by decide +kernel)

def a3w202_T : Nat := 0xcacacacacacacaca
def a3w202_R : List Nat := [0,1,2]
def a3w202_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
theorem a3w202_B : baseOK a3w202_T a3w202_R a3w202_E = true := by decide +kernel
def a3w202_Z : List SliceD := []
theorem a3w202_Z_ok : ∀ s ∈ a3w202_Z, SliceProp true a3w202_R a3w202_T s := fun _ h => by cases h
def a3w202_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w202_t : Tabs := (a3w202_C.map (mkCut true a3w202_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem a3w202_tp : TabsP true a3w202_R a3w202_T a3w202_t := mkTabsP (cutsGood a3w202_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w202_PM : List Nat := [2,8,64,128]
def a3w202_QM : List Nat := [1,4,16,32]
def a3w202_C16 := toC16 a3w202_t.cuts
def a3w202_K16 := toC16 (a3w202_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w202_cfg : DagCfg true a3w202_R a3w202_T a3w202_E a3w202_t 0 0 15 4 4 16 4369 0xffff a3w202_PM a3w202_QM a3w202_C16 a3w202_K16 := mkDagCfg a3w202_B a3w202_tp (by decide +kernel)
def a3w202_dict : List (List Nat) := [[170,204,240]]
def a3w202_palS : List (List Nat) := [[0,1,2,3]]
def a3w202_palH : List (List Nat) := []
def a3w202_d2_0 : List (List Nat) := readStates a3w202_dict 72340172838076673 1 [] (decHints a3w202_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w202_l2_0 : LevelN true a3w202_T 2 a3w202_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w202_palH 0 []) a3w202_cfg (LevelN_nil true a3w202_T 1) rfl rfl (by decide +kernel)
def a3w202_d2 : List (List Nat) := a3w202_d2_0
theorem a3w202_l2 : LevelN true a3w202_T 2 a3w202_d2 := a3w202_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w202_L : LowN true a3w202_R a3w202_T 3 := lowSearch a3w202_B a3w202_l2 (by decide +kernel)

def a3w116_T : Nat := 0x7474747474747474
def a3w116_R : List Nat := [0,1,2]
def a3w116_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
theorem a3w116_B : baseOK a3w116_T a3w116_R a3w116_E = true := by decide +kernel
def a3w116_Z : List SliceD := []
theorem a3w116_Z_ok : ∀ s ∈ a3w116_Z, SliceProp true a3w116_R a3w116_T s := fun _ h => by cases h
def a3w116_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w116_t : Tabs := (a3w116_C.map (mkCut true a3w116_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem a3w116_tp : TabsP true a3w116_R a3w116_T a3w116_t := mkTabsP (cutsGood a3w116_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w116_PM : List Nat := [4,16,32,64]
def a3w116_QM : List Nat := [1,2,8,128]
def a3w116_C16 := toC16 a3w116_t.cuts
def a3w116_K16 := toC16 (a3w116_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w116_cfg : DagCfg true a3w116_R a3w116_T a3w116_E a3w116_t 0 0 15 4 4 16 4369 0xffff a3w116_PM a3w116_QM a3w116_C16 a3w116_K16 := mkDagCfg a3w116_B a3w116_tp (by decide +kernel)
def a3w116_dict : List (List Nat) := [[170,204,240]]
def a3w116_palS : List (List Nat) := [[0,1,2,3]]
def a3w116_palH : List (List Nat) := []
def a3w116_d2_0 : List (List Nat) := readStates a3w116_dict 72340172838076673 1 [] (decHints a3w116_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w116_l2_0 : LevelN true a3w116_T 2 a3w116_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w116_palH 0 []) a3w116_cfg (LevelN_nil true a3w116_T 1) rfl rfl (by decide +kernel)
def a3w116_d2 : List (List Nat) := a3w116_d2_0
theorem a3w116_l2 : LevelN true a3w116_T 2 a3w116_d2 := a3w116_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w116_L : LowN true a3w116_R a3w116_T 3 := lowSearch a3w116_B a3w116_l2 (by decide +kernel)

def a3w212_T : Nat := 0xd4d4d4d4d4d4d4d4
def a3w212_R : List Nat := [0,1,2]
def a3w212_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
theorem a3w212_B : baseOK a3w212_T a3w212_R a3w212_E = true := by decide +kernel
def a3w212_Z : List SliceD := []
theorem a3w212_Z_ok : ∀ s ∈ a3w212_Z, SliceProp true a3w212_R a3w212_T s := fun _ h => by cases h
def a3w212_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w212_t : Tabs := (a3w212_C.map (mkCut true a3w212_Z),[],[[]],[2,4,6,7],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem a3w212_tp : TabsP true a3w212_R a3w212_T a3w212_t := mkTabsP (cutsGood a3w212_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w212_PM : List Nat := [4,16,64,128]
def a3w212_QM : List Nat := [1,2,8,32]
def a3w212_C16 := toC16 a3w212_t.cuts
def a3w212_K16 := toC16 (a3w212_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w212_cfg : DagCfg true a3w212_R a3w212_T a3w212_E a3w212_t 0 0 15 4 4 16 4369 0xffff a3w212_PM a3w212_QM a3w212_C16 a3w212_K16 := mkDagCfg a3w212_B a3w212_tp (by decide +kernel)
def a3w212_dict : List (List Nat) := [[170,204,240]]
def a3w212_palS : List (List Nat) := [[0,1,2,3]]
def a3w212_palH : List (List Nat) := []
def a3w212_d3_0 : List (List Nat) := readStates a3w212_dict 72340172838076673 1 [] (decHints a3w212_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w212_l3_0 : LevelN true a3w212_T 3 a3w212_d3_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w212_palH 0 []) a3w212_cfg (LevelN_nil true a3w212_T 2) rfl rfl (by decide +kernel)
def a3w212_d3 : List (List Nat) := a3w212_d3_0
theorem a3w212_l3 : LevelN true a3w212_T 3 a3w212_d3 := a3w212_l3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w212_L : LowN true a3w212_R a3w212_T 4 := lowSearch a3w212_B a3w212_l3 (by decide +kernel)

def a3w78_T : Nat := 0x4e4e4e4e4e4e4e4e
def a3w78_R : List Nat := [0,1,2]
def a3w78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem a3w78_B : baseOK a3w78_T a3w78_R a3w78_E = true := by decide +kernel
def a3w78_Z : List SliceD := []
theorem a3w78_Z_ok : ∀ s ∈ a3w78_Z, SliceProp true a3w78_R a3w78_T s := fun _ h => by cases h
def a3w78_C : List (Nat × List (Nat × Nat × Nat)) := []
def a3w78_t : Tabs := (a3w78_C.map (mkCut true a3w78_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem a3w78_tp : TabsP true a3w78_R a3w78_T a3w78_t := mkTabsP (cutsGood a3w78_Z_ok (by decide +kernel)) (by decide +kernel)
def a3w78_PM : List Nat := [2,4,8,64]
def a3w78_QM : List Nat := [1,16,32,128]
def a3w78_C16 := toC16 a3w78_t.cuts
def a3w78_K16 := toC16 (a3w78_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem a3w78_cfg : DagCfg true a3w78_R a3w78_T a3w78_E a3w78_t 0 0 15 4 4 16 4369 0xffff a3w78_PM a3w78_QM a3w78_C16 a3w78_K16 := mkDagCfg a3w78_B a3w78_tp (by decide +kernel)
def a3w78_dict : List (List Nat) := [[170,204,240]]
def a3w78_palS : List (List Nat) := [[0,1,2,3]]
def a3w78_palH : List (List Nat) := []
def a3w78_d2_0 : List (List Nat) := readStates a3w78_dict 72340172838076673 1 [] (decHints a3w78_palS 5 [0x3210])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w78_l2_0 : LevelN true a3w78_T 2 a3w78_d2_0 :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) (decHints a3w78_palH 0 []) a3w78_cfg (LevelN_nil true a3w78_T 1) rfl rfl (by decide +kernel)
def a3w78_d2 : List (List Nat) := a3w78_d2_0
theorem a3w78_l2 : LevelN true a3w78_T 2 a3w78_d2 := a3w78_l2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3w78_L : LowN true a3w78_R a3w78_T 3 := lowSearch a3w78_B a3w78_l2 (by decide +kernel)

def corec_T : Nat := 0xd04e4000d04e40
def corec_R : List Nat := [0,1,2,3,4]
def corec_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,4,20)]
theorem corec_B : baseOK corec_T corec_R corec_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem corec_slice0 : SliceProp true corec_R corec_T (0x5555555555555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) corec_B a4w3240_B a4w3240_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice1 : SliceProp true corec_R corec_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) corec_B a4w2096_B a4w2096_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice2 : SliceProp true corec_R corec_T (0x3333333333333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) corec_B a4w1056_B a4w1056_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice3 : SliceProp true corec_R corec_T (0xcccccccccccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) corec_B a4w3188_B a4w3188_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice4 : SliceProp true corec_R corec_T (0xf0f0f0f0f0f0f0f,3,[0,1,3,4],false) :=
  mkSlice (w := 0) corec_B a4w224_B a4w224_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice5 : SliceProp true corec_R corec_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) corec_B a4w3396_B a4w3396_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice6 : SliceProp true corec_R corec_T (0xff00ff00ff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) corec_B a4w53312_B a4w53312_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice7 : SliceProp true corec_R corec_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) corec_B a4w78_B a4w78_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice8 : SliceProp true corec_R corec_T (0xffff0000ffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) corec_B a4w20032_B a4w20032_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice9 : SliceProp true corec_R corec_T (0xffff0000ffff0000,3,[0,1,2,3],false) :=
  mkSlice (w := 16) corec_B a4w208_B a4w208_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice10 : SliceProp true corec_R corec_T (0x4444444444444444,3,[2,3,4],false) :=
  mkSlice (w := 2) corec_B a3w46_B a3w46_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice11 : SliceProp true corec_R corec_T (0x8888888888888888,5,[2,3,4],false) :=
  mkSlice (w := 3) corec_B a3w36_B a3w36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice12 : SliceProp true corec_R corec_T (0x5050505050505050,3,[1,3,4],false) :=
  mkSlice (w := 4) corec_B a3w58_B a3w58_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice13 : SliceProp true corec_R corec_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],true) :=
  mkSlice (w := 6) corec_B a3w202_B a3w202_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice14 : SliceProp true corec_R corec_T (0xcccc0000cccc,3,[0,2,3],false) :=
  mkSlice (w := 2) corec_B a3w116_B a3w116_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice15 : SliceProp true corec_R corec_T (0xf000f000f000f0,4,[0,1,4],false) :=
  mkSlice (w := 4) corec_B a3w212_B a3w212_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem corec_slice16 : SliceProp true corec_R corec_T (0xff000000ff00,3,[0,1,2],false) :=
  mkSlice (w := 8) corec_B a3w78_B a3w78_L (by decide +kernel)
def corec_Z : List SliceD := [(0x5555555555555555,5,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x3333333333333333,7,[0,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xffff0000ffff,5,[0,1,2,3],false),(0xffff0000ffff0000,3,[0,1,2,3],false),(0x4444444444444444,3,[2,3,4],false),(0x8888888888888888,5,[2,3,4],false),(0x5050505050505050,3,[1,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],true),(0xcccc0000cccc,3,[0,2,3],false),(0xf000f000f000f0,4,[0,1,4],false),(0xff000000ff00,3,[0,1,2],false)]
theorem corec_Z_ok : ∀ s ∈ corec_Z, SliceProp true corec_R corec_T s := by
  intro s h
  simp only [corec_Z, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact corec_slice0
  · exact corec_slice1
  · exact corec_slice2
  · exact corec_slice3
  · exact corec_slice4
  · exact corec_slice5
  · exact corec_slice6
  · exact corec_slice7
  · exact corec_slice8
  · exact corec_slice9
  · exact corec_slice10
  · exact corec_slice11
  · exact corec_slice12
  · exact corec_slice13
  · exact corec_slice14
  · exact corec_slice15
  · exact corec_slice16
def corec_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(2,0,3)]),(2,[(0,0,1),(2,0,1)]),(5,[(3,0,1)]),(0,[(2,1,2)]),(2,[(0,0,1),(1,2,4)]),(2,[(0,0,1)]),(2,[(0,0,1),(2,2,4)]),(2,[(0,0,1),(1,3,4)]),(11,[(1,0,2)]),(1,[(0,0,3),(1,1,3)]),(1,[(1,1,3)]),(1,[(0,1,3)]),(2,[(0,0,1),(2,3,4)]),(2,[(0,0,1),(2,0,3)]),(2,[(2,0,3),(0,1,3),(0,0,1)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(2,[(0,0,1),(1,1,2)]),(2,[(0,0,1),(2,1,2)]),(3,[(0,0,1),(2,1,2)]),(2,[(0,0,1),(0,1,3)]),(2,[(2,0,3)]),(2,[(0,0,3),(2,0,3)]),(11,[(0,0,2)]),(2,[(2,0,2),(2,0,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(3,[(2,0,3),(2,2,3)]),(1,[(0,1,2)]),(1,[(2,1,3)]),(3,[(2,1,3)]),(1,[(1,1,2)]),(3,[(0,1,2)]),(1,[(2,2,3)]),(3,[(2,2,3)]),(3,[(1,2,3)]),(8,[(3,2,3)]),(1,[(1,2,3)]),(3,[(2,1,2)]),(2,[(2,0,3),(0,1,3)]),(2,[(2,0,3),(2,1,3)]),(2,[(2,0,3),(1,2,3)]),(1,[(3,2,3)]),(2,[(2,0,3),(3,2,3)]),(1,[(0,0,1),(0,1,2)]),(2,[(2,1,2),(3,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3),(2,0,4)]),(1,[(0,0,1),(2,1,3)]),(1,[(3,1,3)]),(2,[(3,1,3)]),(1,[(0,2,3)]),(2,[(0,2,3)]),(2,[(2,2,3),(3,2,3)]),(2,[(3,2,3)]),(2,[(3,0,1),(2,0,3)]),(2,[(2,0,3),(2,1,3),(3,0,1)]),(2,[(3,0,1)]),(11,[(2,0,1)]),(11,[(0,0,1)]),(2,[(3,0,1),(0,1,2)]),(11,[(3,0,1)]),(2,[(3,0,1),(3,1,2)]),(2,[(3,0,1),(2,1,3)]),(2,[(3,0,1),(1,1,3)]),(11,[(2,0,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(3,1,2)]),(1,[(2,0,2),(1,2,3)]),(1,[(2,0,2),(2,2,3)]),(2,[(1,0,3)]),(11,[(0,1,2)]),(2,[(1,0,3),(2,2,3)]),(11,[(2,1,2)]),(11,[(1,1,2)]),(1,[(0,0,3),(2,2,3)]),(11,[(1,0,1)]),(5,[(3,2,3)]),(11,[(3,1,2)]),(5,[(1,0,3)]),(5,[(1,0,3),(3,2,3)]),(1,[(0,1,3),(1,1,3)]),(1,[(2,0,2),(1,1,2)]),(5,[(2,1,3)]),(11,[(3,0,2)]),(11,[(2,0,1),(3,0,1)]),(1,[(2,0,2),(3,1,2)]),(1,[(2,1,2),(3,1,2)]),(2,[(0,0,1),(1,0,3)]),(5,[(3,0,3)]),(2,[(0,0,1),(3,0,2)]),(5,[(3,0,3),(3,2,3)]),(2,[(0,0,1),(0,0,2)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(2,1,2)]),(2,[(1,2,3),(3,2,3)]),(1,[(2,2,3),(3,2,3)]),(2,[(0,0,2),(2,0,2)]),(2,[(0,0,2)]),(2,[(0,1,3),(2,1,3)]),(2,[(2,1,3),(1,2,4)]),(2,[(0,0,2),(3,2,3)]),(8,[(3,0,1)]),(2,[(1,0,2),(1,2,3)]),(2,[(2,0,2)]),(2,[(2,0,2),(1,1,4)]),(2,[(2,0,2),(2,1,4)]),(2,[(2,0,2),(1,3,4)]),(2,[(2,0,2),(2,3,4)]),(2,[(2,0,2),(0,1,2)]),(2,[(2,0,2),(3,2,3)]),(2,[(3,0,2)]),(2,[(3,0,2),(1,2,3)]),(2,[(0,0,3)]),(2,[(0,0,3),(1,1,4)]),(2,[(0,0,3),(2,1,4)]),(2,[(0,0,3),(1,2,4)]),(2,[(0,0,3),(2,2,4)]),(2,[(0,0,3),(2,1,3)]),(2,[(0,0,3),(1,2,3)]),(2,[(0,1,3),(1,1,3)]),(2,[(1,0,3),(1,1,3)]),(2,[(1,0,3),(3,1,3)]),(2,[(1,0,3),(0,2,3)]),(1,[(0,0,3),(0,2,3)]),(11,[(2,1,2),(3,1,2)]),(5,[(0,1,3)]),(2,[(2,0,3),(3,0,3)]),(2,[(0,1,2),(1,0,4)]),(2,[(0,1,2),(2,0,4)]),(2,[(0,1,2),(2,1,2)]),(2,[(0,1,2),(1,1,2)]),(2,[(0,1,2),(1,2,3)]),(2,[(0,1,2),(2,2,3)]),(2,[(1,1,2),(2,1,3)]),(2,[(1,1,2),(0,2,3)]),(2,[(1,1,2),(3,2,3)]),(2,[(2,1,2),(1,1,3)]),(2,[(2,1,2),(2,1,3)]),(2,[(2,1,3),(2,2,3),(2,1,2)]),(2,[(2,1,2),(1,2,3)]),(2,[(2,1,2),(2,2,3)]),(2,[(3,1,2),(0,2,3)]),(2,[(3,1,2),(3,2,3)]),(2,[(0,1,3),(2,2,3)]),(2,[(2,1,3),(1,0,4)]),(2,[(2,1,3),(2,2,4)]),(2,[(2,1,3),(0,2,3)]),(2,[(2,1,3),(2,2,3)]),(2,[(0,2,3),(1,2,3)]),(2,[(1,2,3),(0,0,4)]),(2,[(1,2,3),(3,0,4)]),(2,[(1,2,3),(2,2,3)]),(2,[(3,0,3)]),(2,[(3,0,3),(2,2,3)]),(2,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(2,3,4)]),(2,[(3,0,3),(1,1,3)]),(2,[(1,1,3),(1,2,3)]),(2,[(1,1,2),(2,1,2)]),(5,[(2,1,3),(3,2,3)]),(2,[(1,1,3),(2,1,3)]),(5,[(0,1,3),(3,2,3)]),(2,[(2,1,3),(3,1,3)]),(2,[(3,1,3),(1,2,3)]),(2,[(0,1,2),(0,1,3)]),(2,[(0,1,2),(3,1,3)]),(2,[(1,1,3),(1,2,3),(2,1,2)]),(2,[(0,1,3),(0,2,3)]),(2,[(1,1,3),(3,2,3)]),(2,[(0,2,3),(1,0,4)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(1,1,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(0,2,3),(2,2,3)]),(2,[(0,2,3),(3,2,3)]),(2,[(1,2,3),(0,1,4)]),(2,[(1,2,3),(3,1,4)])]
def corec_t : Tabs := (corec_C.map (mkCut true corec_Z),[],[[]],[6,9,10,11,14,20,22,23],[0,1,2,3,4,5,7,8,12,13,15,16,17,18,19,21,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem corec_tp : TabsP true corec_R corec_T corec_t := mkTabsP (cutsGood corec_Z_ok (by decide +kernel)) (by decide +kernel)
def corec_PM : List Nat := [64,512,1024,2048,0x4000,0x100000,0x400000,0x800000]
def corec_QM : List Nat := [1,2,4,8,16,32,128,256,4096,8192,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def corec_C16 := toC16 corec_t.cuts
def corec_K16 := toC16 (corec_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem corec_cfg : DagCfg true corec_R corec_T corec_E corec_t 202 202 0xffffff 8 24 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 := mkDagCfg corec_B corec_tp (by decide +kernel)
def corec_dict : List (List Nat) := [[0xcccccccc,0xffff0000,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xff00fff0,0xff000f00,0xf0f0,0xffffff00,0xaaaa,0xf000f0,0xa0a0a0a0,0xeeeeeeee,0xf0f0f0,0xfff0,0xff0000],[0xf000f000,0xff00,0xffffa0a0,0xffffaaaa,0xfff0fff0,0xcccc,0xff000000,0x22222222,0xf0f0f000,0xfffff000,0x44444444,0xcccceeee,0xcccc4444,0xf0f00000,0xc0c0c0c0,0xffffcccc],[0xaaaa0a0a,0xf0f05050,0xf000f00,0x50505050,0xa0a0,0x88888888,0xaaaafafa,0xcc00cc,0xf0f0a0a0,0xf000f0f0,0xcccc0000,0xaaaaaa,0xfff00000,0xcccc0c0c,0xeeee,0xff0fff00],[0xfff0f00,0xfffff0f0,0xfff0f0f0,0xaa00aa,0xffff0f00,0xffaaffaa,240,0xf000ff00,0x55550000,0x5050,0xaaaaaa00,0xf0a0f0,0xd0d0d0d0,0xcccc4c4c,0xaaa0aaa0,0xffa0ffa0],[0xffccffcc,0xffff00aa,0x30303030,0xf0f0c0c0,0xeeeeaeae,0xfff0ff00,0x5f5f0000,0xffff00,0xc0c0,0xaaaa0000,0xf000,0xddddcccc,0xffff2222,0xe0e0e0e0,0xf050f050,0xff005500],[0xcccccc,0x55555500,0xff00ffaa,0xaaaababa,0xffaaff00,0xccccecec,0xfff0000,0xffff3030,0x5050f0f0,0xcccccc00,0xaaa0aaa,0xff00ffa0,0x2222a2a2,0x33330000,0xaa00aaaa,0xccccfcfc],[0x5f005f00,0xf0f0000,0xf0ff0f0,0xff550000,0xf0f0fafa,0xff00f000,0xaaaa8a8a,0xa0aaaaa,0xffffaa00,0xf0fff0,0xffaaaaaa,0x3030,0xcc00cc00,0xa0a0aaaa,0x5555aaaa,0xffff5050],[0xff005f50,0xf0a0f0a0,0xf00000,0xeeeeaaaa,0xf0f000f0,0xa0a0f0f0,0x2222aaaa,0x5f5f5f00,0x8888cccc,0xf0f0f00,0xee00ee,0xffcc,0xff00aa,0xff005f00,0xa0f0a0a0,0xffcccccc],[0xf0f0f050,0x4c4c4c4c,0xffaa,0xaa00aaa0,0xfff0f5f0,0xff330000,0xff55ff00,0xf0c0f0c0,0x55005550,0xf00ff00,0xaa00aa00,0xff00ff50,0xffff4444,0xff00afa0,0xa0aaa0aa,0x33003330],[0xff00cc,0xff22ff22,0xaaffaaaa,0x55005500,0x2222f2f2,0xcc00cccc,0xcc00ccc0,0xaaaaa0a0,0xeecceecc,0xffa0,0xeeee0000,0xffff00cc,0xcc44cc44,0xffff0a0a,0xffff00f0,0xeecceeec],[0xeecceeee,0x44cc444c,0xaaa0aa,0xcfcf0000,0xffcc0000,0xfaaafaaa,0xffff5500,0xa0f0a0f0,0xeeee0e0e,170,0xff00f0,0x5550,0xff003f30,0xff00cfc0,0xff33ff00,0xff50ff50],[0xf000faaa,0x2222eeee,0xeee0eee0,0xccc0,0xffffa0aa,0xc0ccccc,0xff00ff0,0x50f05050,0x3030f0f0,0xffa0a0a0,0xffaaafaa,0xffcccfcc,0xaaf0fa,0xe0e0,0xffaa0000,0xf000f0a0],[0x33333300,0xeeee4e4e,0xdddddd00,0xfff0aaa,0x505050,0xeeeeee00,0xffffc0c0,0xff00ffc0,0xff00f0f0,0x4444,0xa0f0,0xdddd0000,0xf0a0f000,0xccc0ccc,0xd0d0,0xf050],[0xccffcccc,0xcccc8888,0xffff8888,0xfafaaaaa,0xc0c0f0f0,0xddd0ddd0,0xcccc444c,0xffccff00,0xff00aaaa,0xa0a0a0,0xccc0cc,0xff30ff30,0xff00a0a0,0xeee0eee,0xf0f0f0c0,0xccc0ccc0],[0xff5fff00,0xaaaa5a5a,0xfff00f00,0xff00a0,0xff00ff30,0xf0a0,0x4444cccc,0xfafafafa,0xa0ffa0a0,0xff222222,0x3330,0xaaa0,0xffaaaa,0xf000f050,0xeeeeee,0xffff5f00],[0xf222f222,0xff00ffcc,0xceceeeee,0xffffa000,0xfaaaf000,0xf0f03030,0x55445544,0x55554444,0xaaeeaaee,0xcc88cc88,0xf0faf0fa,0xa0f0f0,0xcc444444,0xffffffa0,0x55ff0000,0xaa22aaa2],[0xcccceeec,0xff0ffff0,0xcc000c,0xffccfffc,0x44cc4444,0x4e4e4e4e,0xffc0ffc0,0x8080cccc,0x5f505f50,0xfff05f50,0xc0f0c0c0,0xfffff500,0xa0a0a0f0,0xfff05550,0xff00ffe0,0xcccccc0c],[0xaaaaaa0a,0xf0f0a000,0xc0c0c0,0xf0c0,0x444444,0xffff0aaa,0xffffffaa,0x44cc44cc,0xa000a0,0x5500ff00,0x33003300,0xc0c0c0c,0xdddd4444,0xf0a0a0,0xff0f0f00,0xff50],[0xf000a0,0x22ff2222,0x2a2a2a2a,0xaa22aa22,0xe0eee0ee,0x55555544,0x55505550,0xf030f030,0xf000fa00,204,0xf020f020,0xffaa0f0a,0xf0f0ff00,0xffcc0f0c,0xfffff0a0,0x50f050f0],[0xfafa,0xaaaaaafa,0x888888,0xaa000a,0xf00050,0xa0a0aaa,0xaaa0a0a,0xfcfccccc,0xaaaa00aa,0xa0a0a0a,0xff20fff0,0xff00aa00,0xf05050,0x66666666,0xafafaf00,0xb0b0b0b0],[0xaaaaaa88,0xccccccee,0x55aa55aa,0xc4c44444,0xff001f00,0x50f0,0x30f030f0,0xcfcfcf00,0xff00ffd0,0xafaf0000,0xfff0ccc,0xffa0fff0,0xffaafffa,0xfff0ffa0,0xa000a0a0,0xf5f0f5f0],[0xfcccfccc,0xffffffcc,0xfafaf0f0,0x5500f5f0,0xffffcc00,0xaaaaa000,0xf500f500,0xffffaaa0,0xf0505050,0xccc0eee0,0xd0d05050,0xeee0,0xf000a000,0xd0d0d0,0xf0c0c0,0xccc0c0c],[0xcccccc44,0x33223332,0xfaaafafa,0x55550500,0xcccc0c00,0xfff0ccc0,0xeeee4444,0xff000ff0,0x5f00,0xf0f05000,0xf5f05500,0xc0f0,0xff30,0x2020f0f0,0xf000f030,0xaaaaeeee],[0xcceeeeee,0xe0eeeee,0xeeeceeec,0xee00eeee,0x5f5f0a0a,0xa0a0a000,0xf5f5f500,0x40404040,0x55444444,0x70707070,0x8c8c8c8c,0xcc888888,0xeaeaeaea,0x505050f0,0xaaaaaaa0,0x5555f0f0],[0xf0fff0f0,0xaa00faf0,0xaaaaf0f0,0xf0005000,0xff00a000,0xff0f0000,0xffff3300,0xaa0000,0xfffffff0,0xa0a00000,0xf05f50,0xafaa,0xeeec,0x77774444,0x8888ccc8,0xdd00ddd0],[0xff00aaa0,0xeeeeaaae,0x500050,0x88cccc,0xcc0000,0xeeaaee,0xeee0ee,0xfa00fa,0xffa0aa,0xbaaababa,0x4ccc4c4c,0xcccc4c44,0x55554544,0xcc88ccc8,0xff003030,0xff003f00],[0xaaeeaaae,0xc0c00000,0xff555500,238,2730,0x55555000,0x33333000,0x4c4c,0xaaaa0aaa,0x8888,0xa0aa,0xa0f00000,0xeeeee0e0,0xf010f010,0xf050f000,0xf0aaf0aa],[0xf555f000,0xc0cc,0x33330300,0xaaaa2222,0xcccc8080,0xccccc000,0xffff00a0,0xf030f000,0xf333f000,0xff002f00,0xc0f0c0f0,0xeeee00ee,0xffff00ee,0xfaf0aa00,0xf0fa,0xfaaa],[0xf2f22222,0xcccc000c,0xbbbbaaaa,0x30f0f0,0x50f0f0,0xff55aa00,0xa000f0,0x5f000f00,0xc000cc,0x444c444c,0xf005f00,0xa0a0ffa0,0xa0a0a0aa,0xf000fa,0xf0aafa,0xf0f000],[0x80808080,0x8a8a8a8a,0xaa888888,0xaa88aa88,0xaaaa8888,0xbabababa,0x50005050,0xaff0a0a,0xc0c0ccc,0xccc00cc,0x30003030,0x3300f3f0,0x3333f000,0x3333f0f0,0xfafafaaa,0x5050f050],[0xaaaaf000,0xccccccc0,0xf0f0f0fa,0x55555550,0xffa00000,0xaaa0aa00,0xeeecaaa0,0xaaaa0a00,0xffffafaa,0xc000c0c0,0xfcccfcfc,0xfcfcfccc,0xf050f0f0,0xffa0ff00,0xffffcfcc,0xf0f0aaaa],[0xccccccfc,0xffffff30,0xf000f0aa,0xffff0c0c,0xfa00fafa,0xffaaff0a,0xffaa5500,0xfcfc,0xaa00,0xa000a000,0xaa0aaa0a,0xff0aff0a,0x33303330,0x55ff5500,0xaaffaa00,0xf0fff000],[0xcececece,0xf0000000,0xf0ff0000,0xfcfcfcfc,0xff33a0a0,0xeecc,0xf0f0a0a,0xf000f0c0,0xf0f0b0b0,0xff003330,0xff005550,0xff00ccc0,0xcc00ee,0x5f005f50,0x55555f00,0xdfcc5f00],[0xf050f0,0xcc4c4c4c,0xaa2a2a2a,0xffff4040,0xffa0a0,0xa0aa0a0,0xe0e0eee,0xf0f5050,0xf0fa0a0,0xcc444c44,0x22227272,0xf2f2f2f2,0x2222a2aa,0x3333cccc,0xaa222a22,0xcececeee],[0xc4c4c444,0x8aaa8a8a,0xa0a00a0a,0xa0a0fafa,0xa0e0a0e0,0xa222a2a2,0xaaaa8a88,0xffffc0cc,0xd0d0c0c0,0xf0f0e0e0,0xffff2020,0xfff0cfc0,0xccccecee,0xecccecec,0xeecc0000,0xcccc0ccc],[0xaeeeaeae,0xe0e0eaea,0xf0a0faaa,0xeeeeaeaa,160,3276,4112,8224,8738,0x4040,0x8080,0x5050a0a0,0x88884444,0x5f550f00,0xa0a05050,0xffaaf0a0],[0xff003300,0x2f222f22,0x3f330f00,0xddddd0d0,0xffccf0c0,0xcfcc,0xddd0,0xf5f0000,0xff22,0xf0000f00,0xff00af00,0xfff0aaa0,0xfccc,0xf0f02020,0xccccfffc,0xccccc],[0x22aaaa,0x303030,0xff50fff0,0x555500,0xaa00fa,0xaaaa00,0x4c4c4444,0xececeeee,0xe0e0eeee,0xcc00fc,0xcccc00,0xe0e0e0,0xf0ffa0aa,0xffffe0e0,0xffffaf00,0xff0022],[0xff0030,0x50505000,0x30303000,0xfff0faa,0xff00ffee,0xf000ff0,0xf00afaa,0x303030f0,0xf0f0ff0,0xff00f00,0xffff0ccc,0x10101010,0x20202020,0x2020aaaa,0x22220202,0x22223232],[0x3000f0f0,0x33223322,0x33332222,0x44440404,0xfcccffcc,0xffcfffcc,0x44445454,0x4444c4c4,0x5000f0f0,0xcc0ccc0c,0x5050fafa,0x55505500,0x555555aa,0x5555ff00,0x555f5500,0x5f5f5500],[0x8880cccc,0x88880808,0xfffccccc,0x8888a8a8,0x8888aaaa,0x8888c8c8,0xa000aaaa,0xa000f000,0xa000f0f0,0xa0ecaaee,0xa0aaa0a0,0xa0ff0000,0xaa0aaaaa,0xaaffaaa0,0xcc80cc80,0xaaaa2a2a],[0xfffffaaa,0xf0f0f0a0,0xaaaaeaea,0xaaaaff00,0xaeaeaeae,0xc0c0c000,0xc0c0c0f0,0xc0c0cccc,0xccc0cc00,0xccc44444,0xcccc8c8c,0xfffffccc,0xccccdcdc,0xcceeccee,0xdcdcdcdc,0xecececec],[0xee00eee0,0xeeeecccc,0xeeeecece,0xeeeefefe,0xffafff00,0xffcfff00,0xffddff00,0xffeeff00,0xf0a00000,0xf5550000,0xfa00f000,0xfaaa0000,0xfccc0000,0xff222f22,0xff330f00,0xff550f00],[0xffaa0f00,0xffcc0f00,0xffffeeee,0xafaa0f00,0xc0c04040,0xf5a0f5a0,0xff55f050,250,252,0xff00fffa,0x5000f0,0xc000f0,0xd000d0,0xe000e0,0xf000c0,0xfc00fc],[0x50ff5050,0xaf00af00,0xcf00cf00,0xee00ee00,0xff000a,0xff0050,0x5000f000,0xffa0ffaa,0xdd00dd00,0xfa00fa00,0xfafafa00,0xfc00fc00,0xfcfcfc00,0xff00cc00,0xffffff0a,0xffffff22],[0xcfcfcccc,0xafafaaaa,0x22eeee,0xcceeec,0xcceeee,0x2020eeee,0x2e2eeeee,0x3030b0b0,0xa000fff0,0xff0f5f50,0xffcc1110,0xddd05d50,0xe0e0aeae,0xf000fff0,0xee22eeee,0xffff4c4c],[0xaeae,0xeeea,0xf000ff50,0xffc0,0xff3330,0xff5550,0xffaaa0,0xffccc0,0xffcccc,0x2222eee2,0x8888bbb8,0xff00cccc,0xf0f0f5f0,0xcc444c,0xcc4c4c,0xf05ff0],[0xcc00ee00,0x3f3f3f00,0xff3f3f00,0xff5f5f00,0xffafaf00,0x5ff05f50,0xeec0eee0,0xff5f00,0xff5fa0,0xffe0ee,0x888cccc,0xd0d0c0c,0xf0fc0c0,0x2a2aa2a2,0xc4c44c4c,0xeaeaaeae],[0xf5ff0a0,0xff00fa0,0xff05fa0,0xff05ff0,0x45554544,0x4ccc4c44,0x8aaa8a88,0xa222a2aa,0xecccecee,0xaeeeaeaa,0xfff0f30,0xfff0fa0,0x2220eee0,0x22226e6e,0xf2f2fafa,0x2222b2b2],[0x222a222a,0x33331110,0x33333ccc,0x3333c3cc,0x33cc333c,0x3c3c3ccc,0x3ccc3c3c,0x44c44444,0x4ccc4444,0x50d050d0,0x50d0d0d0,0x50f0a0f0,0x55555aaa,0x5555a5aa,0x88cc44cc,0x8c8c4c4c],[0xc8c8c4c4,0xfaf0f5f0,0x55aa050a,0x55aa555a,0xf0f0a050,0x55aaf5fa,0x5a5a5aaa,0x5aaa5a5a,0x5f0f0000,0x5fa00ff0,0x8c8ccccc,0xaaaaaa8a,0xb0f0b0b0,0xbb88bbb8,0xc0d0c0d0,0xc0d0d0d0],[0xcccc4440,0xcccccc4c,0xdf00dfd0,0xe0f0e0e0,0xf000f0ee,0xf0d0d0d0,0xf0d0f0d0,0xf0f04040,0xf0f07070,0xf0f0d0d0,0xffff0022,0xffff0044,0xffff2022,0xffff4044,0xff000f30,0xff000f50],[0xff000fa0,0xff000fc0,0xff001110,0xff001f10,0xff002f20,0xff003f20,0xff004f40,0xff005f40,0xff007f70,0xff008f80,0xff00bfa0,0xff00bfb0,0xff00dfc0,0xff00dfd0,0xff00eee0,0xff00efe0],[0xffff1010,0xffff1110,0xffff8080,0xffffb0b0,0xff202f20,0xffd0dfd0,0xccccccec,0xee22eee2,0xeeceeeee,0xffcceeec,0xaaaaaaba,0xeaeaaaaa,0xefefaaaa,0xfeeeaaaa,0xffeeaaaa,48],[80,192,3822,3840,4044,0x4440,0x444c,0x4ccc,0x4e4e,0x55aa,0x7770,0x50a0f0,0xe0e04040,0xf0a05000,0xbbb0,0xe0ee],[0xf010,0xf020,0xf0aa,0xf0cc,0xff0000f0,0xff005050,0xffaaf0f0,0xfff0afa0,0xf222,0xf5a0,0xffd0,0x22223332,0x2222aaa2,0x44445554,0x4444ccc4,0xaaaabbba],[0xaaaaeeea,0xcccc888c,0x44444,0x220022,0x222022,0xff30fff0,0x333300,0x404040,0x440044,0x444044,0x707070,0x808080,0x880088,0x8844cc,0x888088,0xffaa0faa],[0xaafafa,0xc0404040,0xc0e0e0e0,0xc0eaeaea,0xaaf0aa,0xb0b0b0,0xffcc0fcc,0xcc4444,0xcc4ccc,0xcca0ec,0xccf0cc,0xee0eee,0xeef0fe,0xaa8a8a8a,0xaabababa,0xaaeaeaea],[0xcc8c8c8c,0x5fff5f00,0xafffaf00,0xff0aaa,0xff0f00,0xff5500,0xffaa00,0xffc0cc,0xfff000,0x222aaaa,0x3330300,0x5050a0a,0x5055050,0x5550500,0x5ff0500,0xa0a0afa],[0xa2aaaaa,0xaaa0a00,0xaaafafa,0xaceaaee,0xaff0a00,0xc0cc0c0,0xc8ccccc,0xccc0c00,0xccc4ccc,0xeee0e0e,0xf0f0c0c,0xf0f0fcc,0xafaffafa,0xc0c00c0c,0xf550f00,0xf5f0f00],[0xa000a0aa,0xafffafaa,0xc000c0cc,0xcfffcfcc,0xfff0fcc,0x101010f0,0x1010f010,0x103050f0,0x105030f0,0x11001110,0x202020f0,0x2020f020,0xdf000f00,0x22002220,0x222222f2,0x2222f222],[0x22aa222a,0x22aa22aa,0x3010f050,0x3030f000,0x30f01050,0x30f03030,0x330033f0,0x33222322,0x333333f0,0x33ff0000,0x33ff20a0,0x3f003f00,0x3f003f30,0x3f3f0000,0x44004440,0x44440000],[0x5010f030,0x50500000,0x5050f000,0x54445544,0x550055f0,0x5500aa00,0x55444544,0x55445554,0x55455544,0x55544444,0x55555050,0xaa005500,0xf5f5fafa,0x5555f000,0x5555f500,0xffff55aa],[0x8080c4c4,0x77007770,0x77770000,0x88008880,0x88aa888a,0x88aa88aa,0x88cc888c,0x88cc88cc,0xa0a0eeee,0xfffff5a0,0xcc80cc88,0xa0a0f000,0xcc80ccc0,0xaa00aaf0,0xaa888a88,0xaa88aaa8],[0xaaa0eeec,0xcccc8880,0xdddfcccc,0xaaaa0afa,0xaaaaaaf0,0xaaaafa0a,0xaaaafaaa,0xaaeaaaee,0xaaee0ace,0xaaeea0ec,0xaaeeeaee,0xaafaaaaa,0xaeeeaaee,0xaf00afa0,0xbb00bbb0,0xbbaabbaa],[0xbbaabbba,0xc000c000,0xc080cccc,0xc0c0c040,0xc0c0f000,0xc444cc44,0xc888cc88,0xc8c8c8c8,0xcc00cc80,0xcc00ccf0,0xcc00eca0,0xcc0ccccc,0xcc44ccc4,0xcc4ccc44,0xcc888c88,0xcc8ccc88],[0xccc88888,0xcccc0cfc,0xcccc8000,0xccccc0c0,0xccccc444,0xccccf000,0xccccfc0c,0xccccfccc,0xcceeccce,0xcceeecee,0xccfccccc,0xce0aeeaa,0xceee0aaa,0xcf00cfc0,0xd000d0d0,0xd0d0d000],[0xddccddcc,0xddccdddc,0xddd0dd00,0xdddd0d00,0xddddd000,0xdf5fcc00,0xdfdd0f00,0xe000e0e0,0xe0e0e000,0xeca0cc00,0xeccca000,0xeceea0aa,0xeeaace0a,0xeeaaeeaa,0xeeaaeeea,0xeeceaa0a],[0xeee0ee00,0xeeee0e00,0xeeee0eee,0xeeeee000,0xeeeeee0e,0xefee0f00,0xf0005050,0xf000a0a0,0xf000aaaa,0xf000c0c0,0xf000f0d0,0xf000f0e0,0xf0305010,0xf030f0f0,0xf0a0f0f0,0xf0aaf000],[0xf0c0f0f0,0xf0d0f000,0xf0e0f000,0xfcfcfc0c,0xf0f0f010,0xf0f0f020,0xf0f0f0aa,0xf0fff0a0,0xf222f2f2,0xf2f2f222,0xf300f300,0xf300f3a2,0xf3330000,0xf3a2f300,0xfa0afaaa,0xfaaafa0a],[0xfafa0aaa,0xfdccf500,0xfdddf000,0xfeeef000,0xff00afaa,0xff00cfcc,0xff444f44,0xff44ff44,0xff888f88,0xff88ff88,0xffccff0c,0xffeeefee,0xffeeffee,0xff00f030,0xff00f050,0xff00f0a0],[0xff11f010,0xff220f02,0xff22f020,0xff22f222,0xff300f00,0xff330a02,0xff33a020,0xff33f000,0xff500f00,0xff55f000,0xff5d0c0c,0xff5ff000,0xffa00f00,0xffaaf000,0xffaff000,0xffccf000],[0xffcff000,0xfff44444,0xfff88888,0xffff0ace,0xffff0cae,0xffff0eee,0xffff0faa,0xffff0fcc,0xffff2f22,0xffffa0ec,0xffffeca0,0xfffff010,0xfffff020,0xfffff0aa,0xfffff222,0xffff3330],[0xffff5550,0xffffccc0,0xccccceee,0xccceeeee,0xddd0ccc0,3598,3850,3852,0x44cc,0xc4c4,0xcc44,0xcf00,0xdd00,0xee00,0xff00cf00,0xaaaa000a],[0xaaaafffa,0xaaaaa,0x5f0000,0xa000aa,0xa0aaaa,0xaaffaa,0xf0fef0fe,0xf0fff0fa,0xf0fff0fc,0xaaa0000,0xaaa00aa,0xaaaaaaa,0xf000f0a,0xf020f02,0xf030f00,0xf050f00],[0xf0a0f00,0xf0affaa,0xf0cffcc,0xf0f0f0c,0xf0faaaa,0xfaa0faa,0xfaf00aa,0x1010f0f0,0x2222ff22,0x2f2f2222,0x3030ff30,0x30ff3030,0x33303300,0x33333330,0x4040c0c0,0x5050ff50],[0x50f0f0f0,0x5550fff0,0x555f0000,0xdfdfcccc,0x5fff0000,0xaaa0fff0,0xc000f000,0xc040c040,0xcc00cc88,0xcc88cc00,0xccc0fff0,0xcccc0808,0xcccc8800,0xccffcc00,0xd000d000,0xd0d00000],[0xe000e000,0xe0e00000,0xf000c000,0xfaaaffaa,0xf0500000,0xf0a0ffaa,0xf0c00000,0xf0c0ffcc,0xf0f00030,0xf0f00050,0xf0f000a0,0xf0f01010,0xf0f03000,0xf0fa00aa,0xf0ffc0cc,0xf3f03300],[0xfc00fcfc,0xff005000,0xff00fffc,0xff0affaa,0xff303030,0xff505050,0xffaa00aa,0xffaaffa0,0xffc0fff0,0xffd0ffd0,0xffe0ffe0,0xfffaaaaa,0xfff0ff50,0xfff0ffc0,0xfff5ff00,0xfffaff00],[0xfffcff00,0xfffff0fa,0xfffff2f2,0xffffaa0a,0xffffcf00,0xffffd0d0,0xffffdd00,0xffffee00,0xfffff050,0xfffff0c0,0xfffffa00,0xfffffc00,0xffffff50,0xffafffaa,0xaaaaffaa,0xccccffcc],[0x300030,0xaa000000,0xaa00ff00,0xaaff0000,0xcc00ff00,0xccff0000,0xf5f50000,0xfafa0000,0xfcfc0000]]
def corec_palS_len : List Nat := [0,1,3,2,1,1,1,10,16,27,45,86,131,334,632]
def corec_palS_syms : List (List Nat) := [[0,2,4,5,1,3,6,7,9,12,13,17,19,20,21,23],[25,26,32,11,14,24,27,28,29,30,31,33,34,45,48,50],[51,53,54,8,15,16,18,35,36,38,39,41,42,43,46,56],[61,64,65,66,70,77,79,80,83,85,88,92,100,101,10,22],[44,49,52,57,59,60,62,63,67,68,69,71,72,74,76,78],[82,84,87,89,90,94,95,96,97,98,102,105,107,109,112,113],[114,117,126,128,129,133,134,135,140,141,146,37,40,47,75,81],[86,91,93,99,103,104,106,110,111,115,116,118,120,121,122,123],[124,125,127,130,132,136,139,142,143,144,147,148,149,150,151,152],[153,156,158,159,160,161,164,165,166,167,168,169,173,174,175,176],[177,179,181,186,187,188,191,193,194,195,198,199,200,201,204,209],[211,212,214,216,217,220,225,227,229,232,234,240,241,242,244,253],[254,55,58,73,108,119,131,137,138,145,154,155,157,163,171,178],[182,183,184,189,192,196,197,205,206,210,213,215,218,219,221,222],[223,224,226,231,233,237,238,239,243,245,251,252,255,256,257,258],[260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275],[278,279,281,282,283,285,287,288,290,291,292,293,294,295,297,299],[300,301,302,303,304,305,306,311,312,313,314,315,316,319,320,321],[322,323,324,325,328,329,330,332,333,334,335,336,337,338,339,341],[343,344,345,346,347,353,355,356,358,363,367,369,371,372,380,385],[388,390,391,393,162,170,172,180,185,190,202,203,207,208,228,230],[235,236,246,247,248,249,250,259,276,280,284,286,289,296,298,308],[309,310,317,318,326,327,331,340,342,348,349,350,351,352,354,357],[359,360,361,362,364,365,366,368,370,373,374,375,376,377,378,379],[381,382,383,384,386,387,389,392,394,396,397,398,399,400,401,402],[403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418],[419,420,421,422,423,424,425,427,428,429,430,431,432,433,434,435],[436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451],[452,453,454,455,456,457,458,459,460,461,462,463,465,466,467,468],[469,470,471,472,473,474,475,476,478,479,480,481,482,483,484,485],[486,487,488,489,490,491,492,493,494,495,496,497,498,500,501,502],[503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,519],[520,521,522,523,524,526,527,528,529,530,531,532,533,534,535,536],[537,538,540,541,543,544,545,546,547,548,550,551,552,553,555,556],[557,558,560,561,562,563,564,565,566,567,572,573,574,575,576,577],[578,579,580,581,582,584,585,586,587,588,589,590,591,592,593,594],[595,597,599,600,601,602,603,605,606,607,608,609,610,611,612,613],[615,616,619,622,625,629,630,633,634,635,636,638,643,647,648,649],[650,651,652,653,654,655,657,658,660,661,662,663,665,667,668,677],[678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693],[694,695,698,700,704,705,706,707,708,712,713,714,716,718,719,720],[721,722,277,307,395,426,464,477,499,518,525,539,542,549,554,559],[568,569,570,571,583,596,598,604,614,617,618,620,621,623,624,626],[627,628,631,632,637,639,640,641,642,644,645,646,656,659,664,666],[669,670,671,672,673,674,675,676,696,697,699,701,702,703,709,710],[711,715,717,723,724,725,726,727,728,729,730,731,732,733,734,735],[736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751],[752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767],[768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783],[784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,799],[800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815],[816,817,818,819,820,821,822,823,824,825,826,827,828,829,830,831],[832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847],[848,849,850,851,852,853,854,855,856,857,858,859,860,861,862,863],[864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879],[880,881,882,883,884,885,886,887,888,889,890,891,892,893,894,895],[896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,911],[912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927],[928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943],[944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959],[960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975],[976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991],[992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007],[1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023],[1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039],[1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055],[1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,1071],[1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087],[1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103],[1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119],[1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135],[1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151],[1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167],[1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183],[1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199],[1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215],[1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231],[1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247],[1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,1260,1261,1262,1263],[1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279],[1280,1281,1282,1283,1284,1285,1286,1287,1288,1289]]
def corec_palH_len : List Nat := [0,0,1,6,6,2,0,6,9,23,18,79,643,1113,1203,430]
set_option maxRecDepth 16384 in
def corec_palH_syms : List (List Nat) := [[0,1,5,6,7,8,15,2,3,11,12,14,16,10,13,20],[51,52,59,100,102,32,42,47,48,53,55,58,60,65,19,22],[25,27,28,33,38,44,49,54,56,57,61,69,74,75,77,88],[97,103,106,112,124,17,40,43,45,46,72,81,82,94,96,99],[101,126,128,170,184,255,789,73,76,80,84,89,93,104,120,122],[137,156,177,202,204,206,209,211,212,216,217,219,220,222,223,224],[225,226,230,231,234,238,239,271,299,307,320,346,349,358,367,375],[377,388,389,398,401,417,428,435,455,456,487,489,490,572,583,748],[775,807,808,815,819,826,836,843,846,910,911,915,918,925,928,945],[953,1032,1044,1710,2350,2989,26,30,34,35,36,63,64,68,107,110],[114,117,119,123,135,150,155,157,158,160,162,163,164,166,167,171],[172,173,203,205,207,208,210,213,214,215,218,221,227,228,229,232],[233,235,236,237,240,241,242,243,244,246,247,249,250,251,252,253],[254,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270],[272,273,274,275,276,277,278,279,280,282,284,285,286,287,288,289],[290,291,292,293,294,295,297,298,300,301,302,304,305,306,308,309],[310,311,312,313,315,316,317,318,319,323,324,325,326,328,330,331],[332,333,334,335,336,337,338,339,340,341,342,343,344,345,347,348],[350,351,352,353,354,355,356,357,359,360,361,362,363,364,365,366],[368,370,371,372,373,374,376,378,379,380,381,382,383,384,385,386],[387,390,391,392,393,394,395,396,397,399,400,402,403,404,405,406],[407,409,410,411,412,413,414,415,416,418,419,420,421,422,423,424],[425,426,427,429,430,431,432,433,434,436,437,438,439,440,441,442],[443,444,446,447,448,449,450,451,452,453,454,457,458,459,460,461],[462,463,464,465,466,467,468,469,471,472,473,474,475,476,477,478],[479,480,481,482,483,484,485,486,488,491,492,493,495,496,497,498],[499,500,502,503,504,505,506,507,508,510,511,512,513,514,515,516],[517,518,519,520,521,522,523,524,527,528,529,533,536,537,538,540],[541,542,543,544,546,554,556,557,560,563,564,567,568,570,571,576],[578,580,581,585,588,589,590,591,592,593,594,595,596,597,605,606],[607,609,610,611,617,618,619,620,621,622,623,624,625,628,629,630],[632,633,634,635,637,639,642,644,645,646,647,648,650,652,657,660],[661,662,663,664,665,666,667,669,670,671,673,674,682,683,685,686],[689,690,692,693,715,716,717,721,722,723,726,729,732,733,734,735],[736,737,738,740,741,742,743,747,751,752,754,755,756,761,762,763],[764,765,766,772,773,774,778,780,781,784,786,793,794,796,797,798],[802,803,805,806,809,810,813,814,816,817,820,825,828,830,833,834],[837,838,839,840,841,842,844,848,849,853,859,861,862,863,868,870],[874,875,877,878,882,884,886,887,891,892,898,900,901,902,904,905],[906,907,908,909,912,919,920,923,924,929,930,931,932,933,934,936],[937,938,940,941,942,943,944,947,950,951,952,954,955,957,961,962],[963,966,967,968,969,970,971,973,974,975,976,977,979,980,981,982],[984,985,986,990,991,993,994,995,996,997,1004,1005,1006,1007,1008,1009],[1010,1011,1012,1014,1018,1019,1020,1021,1024,1027,1028,1035,1036,1038,1039,1046],[1048,1049,1050,1051,1052,1053,1056,1059,1062,1069,1116,1120,1215,1231,1259,1260],[1287,1311,1312,1319,1331,1344,1356,1365,1368,1379,1423,1424,1465,1504,1571,1590],[1609,1655,1661,1749,1854,1877,1942,1958,1984,1985,2134,2135,2193,2224,2229,2243],[2247,2268,2272,2325,2346,2371,2372,2419,2425,2437,2440,2460,2468,2483,2497,2503],[2508,2521,2529,2532,2536,2537,2542,2548,2551,2577,2609,2741,2967,2968,2979,3007],[3034,3056,3146,3209,3213,3329,3332,3361,3365,21,39,41,50,67,70,71],[83,86,91,92,95,98,108,116,144,154,159,161,165,168,169,176],[179,182,186,187,189,195,196,197,245,248,281,283,296,303,314,321],[322,327,329,369,408,445,470,494,501,509,525,526,530,531,532,534],[535,539,545,547,548,549,550,551,552,553,555,558,559,561,562,565],[566,569,573,574,575,577,579,582,584,586,587,598,599,600,601,602],[603,604,608,612,613,614,615,616,626,627,631,636,638,640,641,643],[649,651,653,654,655,656,658,659,668,672,675,676,677,678,679,680],[681,684,687,688,691,694,695,696,697,698,699,700,701,703,704,705],[706,707,708,709,710,711,712,713,714,718,719,720,724,725,727,728],[730,731,739,744,745,746,749,750,753,757,759,760,767,768,769,770],[771,776,777,779,782,783,785,787,788,790,791,792,795,799,800,801],[804,811,812,818,821,822,823,824,827,829,831,832,835,845,847,850],[851,852,854,855,856,857,858,864,865,866,867,869,871,872,873,876],[879,880,881,883,885,888,889,890,893,894,895,896,897,899,903,913],[914,916,917,921,922,926,927,935,939,946,948,949,956,958,959,960],[964,965,972,978,983,987,988,989,992,998,999,1000,1001,1002,1003,1013],[1015,1016,1017,1022,1023,1025,1026,1029,1030,1031,1033,1034,1037,1040,1041,1042],[1043,1045,1047,1054,1055,1057,1058,1060,1061,1063,1064,1065,1066,1067,1068,1070],[1072,1073,1074,1076,1077,1078,1080,1083,1084,1085,1086,1087,1088,1089,1090,1092],[1093,1094,1099,1101,1102,1103,1104,1106,1108,1109,1110,1111,1114,1115,1117,1121],[1122,1123,1124,1125,1126,1127,1130,1137,1138,1170,1172,1174,1175,1176,1177,1178],[1180,1181,1182,1184,1189,1191,1193,1194,1197,1199,1201,1202,1203,1204,1205,1206],[1207,1208,1209,1210,1211,1213,1214,1216,1217,1218,1219,1220,1221,1222,1223,1224],[1226,1227,1228,1229,1233,1235,1236,1237,1238,1239,1243,1247,1248,1251,1252,1254],[1256,1257,1258,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273],[1274,1277,1278,1279,1280,1281,1282,1284,1285,1286,1289,1291,1292,1293,1294,1295],[1296,1304,1307,1313,1314,1316,1318,1320,1322,1323,1324,1325,1326,1327,1328,1329],[1333,1335,1336,1337,1339,1340,1341,1342,1343,1345,1348,1349,1350,1353,1357,1358],[1360,1363,1366,1367,1369,1370,1371,1372,1373,1375,1382,1383,1384,1386,1387,1397],[1398,1403,1405,1406,1407,1408,1411,1412,1414,1416,1418,1419,1420,1421,1425,1426],[1427,1428,1429,1430,1431,1432,1433,1434,1436,1438,1439,1440,1444,1445,1446,1447],[1448,1450,1451,1452,1453,1454,1455,1458,1459,1460,1461,1463,1464,1466,1467,1468],[1469,1470,1471,1472,1473,1474,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486],[1487,1488,1489,1490,1491,1494,1496,1498,1499,1500,1501,1502,1503,1505,1507,1508],[1509,1510,1511,1513,1515,1516,1517,1518,1519,1520,1524,1525,1526,1527,1530,1531],[1532,1533,1534,1535,1538,1539,1541,1543,1544,1545,1546,1547,1548,1553,1554,1555],[1556,1557,1558,1559,1562,1563,1564,1566,1567,1568,1569,1570,1572,1573,1578,1580],[1588,1589,1591,1592,1593,1599,1600,1601,1607,1608,1610,1611,1612,1613,1614,1619],[1620,1621,1622,1623,1630,1631,1642,1643,1644,1645,1646,1647,1648,1649,1651,1653],[1654,1656,1657,1658,1659,1660,1662,1663,1664,1666,1669,1670,1671,1672,1673,1676],[1677,1678,1679,1680,1682,1683,1684,1685,1687,1688,1690,1691,1692,1693,1694,1695],[1696,1699,1701,1702,1705,1708,1711,1712,1713,1714,1715,1717,1718,1719,1720,1721],[1723,1724,1727,1728,1729,1730,1731,1733,1734,1735,1736,1737,1739,1748,1750,1751],[1754,1758,1759,1760,1763,1764,1766,1770,1772,1773,1774,1775,1776,1778,1783,1784],[1785,1790,1791,1792,1793,1796,1797,1798,1800,1801,1802,1803,1805,1807,1808,1809],[1813,1814,1818,1845,1846,1847,1848,1849,1850,1851,1855,1856,1861,1862,1863,1864],[1865,1868,1869,1870,1874,1876,1878,1881,1882,1883,1884,1885,1886,1887,1888,1889],[1890,1891,1892,1894,1895,1896,1898,1899,1900,1901,1902,1903,1906,1910,1912,1914],[1915,1917,1918,1919,1924,1925,1933,1936,1937,1938,1939,1940,1947,1948,1953,1954],[1955,1960,1961,1962,1963,1965,1966,1967,1968,1969,1970,1971,1973,1974,1975,1976],[1977,1978,1979,1980,1981,1983,1987,1988,1989,1992,1993,1994,1997,1999,2000,2006],[2026,2036,2042,2043,2053,2054,2055,2060,2064,2073,2075,2077,2080,2106,2107,2108],[2109,2110,2113,2114,2115,2116,2117,2121,2126,2127,2128,2129,2130,2133,2136,2141],[2142,2143,2144,2145,2146,2149,2150,2151,2158,2159,2160,2165,2166,2173,2174,2175],[2178,2179,2182,2183,2184,2185,2186,2187,2188,2190,2191,2198,2200,2201,2202,2203],[2204,2205,2206,2207,2208,2209,2210,2211,2213,2214,2215,2216,2220,2221,2222,2223],[2225,2226,2227,2228,2231,2232,2233,2235,2237,2239,2241,2242,2246,2248,2249,2256],[2258,2259,2266,2271,2273,2274,2280,2284,2285,2291,2292,2293,2294,2295,2299,2300],[2301,2303,2305,2310,2311,2315,2316,2320,2332,2333,2334,2335,2338,2339,2342,2343],[2345,2348,2349,2352,2353,2359,2360,2362,2366,2369,2370,2373,2379,2387,2402,2403],[2404,2405,2409,2410,2414,2416,2418,2421,2422,2423,2424,2426,2428,2429,2430,2431],[2432,2433,2434,2435,2436,2438,2441,2442,2443,2444,2445,2446,2447,2448,2449,2450],[2451,2452,2454,2455,2456,2457,2458,2459,2461,2466,2467,2469,2470,2471,2472,2473],[2474,2476,2481,2482,2488,2489,2490,2491,2493,2498,2499,2522,2526,2528,2530,2534],[2535,2543,2544,2545,2546,2549,2550,2558,2559,2560,2561,2562,2563,2564,2565,2567],[2568,2569,2571,2572,2573,2574,2575,2578,2579,2580,2581,2582,2584,2587,2588,2593],[2595,2597,2598,2599,2601,2602,2603,2604,2606,2607,2610,2611,2612,2627,2631,2643],[2662,2754,2762,2779,2860,2861,2966,2969,2982,2996,2997,2998,3019,3041,3109,3110],[3119,3163,3164,3189,3192,3194,3197,3210,3214,3276,3277,3284,3285,3367,3377,3378],[3399,3489,18,23,24,29,37,62,66,78,90,105,109,111,115,118],[145,151,152,153,174,175,178,180,185,188,192,194,198,199,200,702],[758,860,1071,1075,1079,1081,1082,1091,1095,1096,1097,1098,1100,1105,1107,1112],[1113,1118,1119,1128,1129,1131,1132,1133,1134,1135,1136,1139,1140,1141,1142,1143],[1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159],[1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1171,1173,1179,1183,1185,1186],[1187,1188,1190,1192,1195,1196,1198,1200,1212,1225,1230,1232,1234,1240,1241,1242],[1244,1245,1246,1249,1250,1253,1255,1275,1276,1283,1288,1290,1297,1298,1299,1300],[1301,1302,1303,1305,1306,1308,1309,1310,1315,1317,1321,1330,1332,1334,1338,1346],[1347,1351,1352,1354,1355,1359,1361,1362,1364,1374,1376,1377,1378,1380,1381,1385],[1388,1389,1390,1391,1392,1393,1394,1395,1396,1399,1400,1401,1402,1404,1409,1410],[1413,1415,1417,1422,1435,1437,1441,1442,1443,1449,1456,1457,1462,1475,1476,1492],[1493,1495,1497,1506,1512,1514,1521,1522,1523,1528,1529,1536,1537,1540,1542,1549],[1550,1551,1552,1560,1561,1565,1574,1575,1576,1577,1579,1581,1582,1583,1584,1585],[1586,1587,1594,1595,1596,1597,1598,1602,1603,1604,1605,1606,1615,1616,1617,1618],[1624,1625,1626,1627,1628,1629,1632,1633,1634,1635,1636,1637,1638,1639,1640,1641],[1650,1652,1665,1667,1668,1674,1675,1681,1686,1689,1697,1698,1700,1703,1704,1706],[1707,1709,1716,1722,1725,1726,1732,1738,1740,1741,1742,1743,1744,1745,1746,1747],[1752,1753,1755,1756,1757,1761,1762,1765,1767,1768,1769,1771,1777,1779,1780,1781],[1782,1786,1787,1788,1789,1794,1795,1799,1804,1806,1810,1811,1812,1815,1816,1817],[1819,1820,1821,1822,1823,1824,1825,1826,1827,1828,1829,1830,1831,1832,1833,1834],[1835,1836,1837,1838,1839,1840,1841,1842,1843,1844,1852,1853,1857,1858,1859,1860],[1866,1867,1871,1872,1873,1875,1879,1880,1893,1897,1904,1905,1907,1908,1909,1911],[1913,1916,1920,1921,1922,1923,1926,1927,1928,1929,1930,1931,1932,1934,1935,1941],[1943,1944,1945,1946,1949,1950,1951,1952,1956,1957,1959,1964,1972,1982,1986,1990],[1991,1995,1996,1998,2001,2002,2003,2004,2005,2007,2008,2009,2010,2011,2012,2013],[2014,2015,2016,2017,2018,2019,2020,2021,2022,2023,2024,2025,2027,2028,2029,2030],[2031,2032,2033,2034,2035,2037,2038,2039,2040,2041,2044,2045,2046,2047,2048,2049],[2050,2051,2052,2056,2057,2058,2059,2061,2062,2063,2065,2066,2067,2068,2069,2070],[2071,2072,2074,2076,2078,2079,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090],[2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2111],[2112,2118,2119,2120,2122,2123,2124,2125,2131,2132,2137,2138,2139,2140,2147,2148],[2152,2153,2154,2155,2156,2157,2161,2162,2163,2164,2167,2168,2169,2170,2171,2172],[2176,2177,2180,2181,2189,2192,2194,2195,2196,2197,2199,2212,2217,2218,2219,2230],[2234,2236,2238,2240,2244,2245,2250,2251,2252,2253,2254,2255,2257,2260,2261,2262],[2263,2264,2265,2267,2269,2270,2275,2276,2277,2278,2279,2281,2282,2283,2286,2287],[2288,2289,2290,2296,2297,2298,2302,2304,2306,2307,2308,2309,2312,2313,2314,2317],[2318,2319,2321,2322,2323,2324,2326,2327,2328,2329,2330,2331,2336,2337,2340,2341],[2344,2347,2351,2354,2355,2356,2357,2358,2361,2363,2364,2365,2367,2368,2374,2375],[2376,2377,2378,2380,2381,2382,2383,2384,2385,2386,2388,2389,2390,2391,2392,2393],[2394,2395,2396,2397,2398,2399,2400,2401,2406,2407,2408,2411,2412,2413,2415,2417],[2420,2427,2439,2453,2462,2463,2464,2465,2475,2477,2478,2479,2480,2484,2485,2486],[2487,2492,2494,2495,2496,2500,2501,2502,2504,2505,2506,2507,2509,2510,2511,2512],[2513,2514,2515,2516,2517,2518,2519,2520,2523,2524,2525,2527,2531,2533,2538,2539],[2540,2541,2547,2552,2553,2554,2555,2556,2557,2566,2570,2576,2583,2585,2586,2589],[2590,2591,2592,2594,2596,2600,2605,2608,2613,2614,2615,2616,2617,2618,2619,2620],[2621,2622,2623,2624,2625,2626,2628,2629,2630,2632,2633,2634,2635,2642,2644,2646],[2647,2648,2650,2651,2657,2658,2659,2660,2661,2663,2664,2668,2669,2670,2671,2672],[2673,2674,2675,2678,2679,2680,2687,2688,2689,2692,2694,2695,2699,2726,2736,2737],[2738,2739,2740,2742,2743,2744,2746,2747,2748,2749,2750,2751,2752,2753,2755,2759],[2760,2761,2763,2765,2766,2767,2768,2769,2771,2778,2780,2781,2782,2784,2785,2789],[2793,2794,2803,2806,2808,2827,2831,2835,2837,2838,2839,2843,2845,2850,2857,2858],[2868,2872,2873,2874,2875,2876,2877,2878,2879,2880,2881,2882,2885,2886,2887,2888],[2889,2890,2898,2899,2900,2905,2909,2910,2911,2912,2913,2916,2917,2918,2919,2920],[2921,2922,2940,2943,2944,2945,2946,2947,2948,2950,2951,2952,2964,2970,2971,2973],[2974,2975,2976,2978,2980,2981,2983,2984,2985,2986,2987,2988,2990,2991,2992,2993],[2994,2995,2999,3000,3001,3002,3003,3004,3005,3006,3008,3009,3010,3011,3016,3017],[3018,3020,3021,3023,3024,3029,3030,3031,3033,3035,3036,3037,3040,3042,3050,3051],[3052,3053,3055,3057,3060,3063,3064,3065,3066,3067,3071,3072,3073,3074,3078,3079],[3080,3083,3084,3085,3086,3087,3088,3089,3092,3094,3095,3096,3097,3098,3100,3101],[3102,3103,3104,3106,3107,3108,3112,3113,3114,3115,3116,3117,3118,3122,3124,3128],[3130,3131,3133,3141,3142,3143,3145,3150,3155,3157,3165,3172,3173,3174,3175,3179],[3181,3185,3190,3191,3198,3199,3200,3202,3203,3205,3207,3211,3215,3216,3217,3219],[3222,3224,3227,3229,3230,3231,3232,3236,3237,3239,3241,3243,3244,3245,3246,3247],[3252,3254,3255,3268,3270,3273,3275,3280,3282,3283,3287,3288,3289,3290,3297,3298],[3302,3304,3309,3310,3312,3314,3319,3321,3322,3323,3324,3325,3328,3330,3334,3335],[3339,3340,3341,3342,3344,3345,3346,3348,3349,3350,3351,3354,3355,3358,3359,3362],[3366,3368,3369,3370,3374,3375,3376,3379,3380,3381,3384,3385,3386,3387,3388,3389],[3390,3391,3392,3394,3395,3396,3397,3400,3401,3402,3403,3404,3405,3406,3407,3408],[3409,3410,3411,3412,3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424],[3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,3435,3438,3440,3441,3442,3443],[3444,3445,3446,3447,3449,3452,3453,3454,3455,3456,3457,3458,3459,3461,3462,3463],[3464,3466,3467,3468,3472,3474,3475,3476,3479,3480,3481,3484,3485,3486,3487,3488],[3490,3491,3492,3494,3495,3496,3497,3511,3512,3513,3514,3515,3516,3517,3518,3519],[3520,3521,3522,3523,3524,3525,3526,3527,3528,3529,3530,3531,3532,3533,3534,3535],[3536,3537,3538,3539,3540,31,79,85,87,113,121,125,127,129,130,131],[132,133,134,136,138,139,140,141,142,143,146,147,148,149,181,183],[190,191,193,201,2636,2637,2638,2639,2640,2641,2645,2649,2652,2653,2654,2655],[2656,2665,2666,2667,2676,2677,2681,2682,2683,2684,2685,2686,2690,2691,2693,2696],[2697,2698,2700,2701,2702,2703,2704,2705,2706,2707,2708,2709,2710,2711,2712,2713],[2714,2715,2716,2717,2718,2719,2720,2721,2722,2723,2724,2725,2727,2728,2729,2730],[2731,2732,2733,2734,2735,2745,2756,2757,2758,2764,2770,2772,2773,2774,2775,2776],[2777,2783,2786,2787,2788,2790,2791,2792,2795,2796,2797,2798,2799,2800,2801,2802],[2804,2805,2807,2809,2810,2811,2812,2813,2814,2815,2816,2817,2818,2819,2820,2821],[2822,2823,2824,2825,2826,2828,2829,2830,2832,2833,2834,2836,2840,2841,2842,2844],[2846,2847,2848,2849,2851,2852,2853,2854,2855,2856,2859,2862,2863,2864,2865,2866],[2867,2869,2870,2871,2883,2884,2891,2892,2893,2894,2895,2896,2897,2901,2902,2903],[2904,2906,2907,2908,2914,2915,2923,2924,2925,2926,2927,2928,2929,2930,2931,2932],[2933,2934,2935,2936,2937,2938,2939,2941,2942,2949,2953,2954,2955,2956,2957,2958],[2959,2960,2961,2962,2963,2965,2972,2977,3012,3013,3014,3015,3022,3025,3026,3027],[3028,3032,3038,3039,3043,3044,3045,3046,3047,3048,3049,3054,3058,3059,3061,3062],[3068,3069,3070,3075,3076,3077,3081,3082,3090,3091,3093,3099,3105,3111,3120,3121],[3123,3125,3126,3127,3129,3132,3134,3135,3136,3137,3138,3139,3140,3144,3147,3148],[3149,3151,3152,3153,3154,3156,3158,3159,3160,3161,3162,3166,3167,3168,3169,3170],[3171,3176,3177,3178,3180,3182,3183,3184,3186,3187,3188,3193,3195,3196,3201,3204],[3206,3208,3212,3218,3220,3221,3223,3225,3226,3228,3233,3234,3235,3238,3240,3242],[3248,3249,3250,3251,3253,3256,3257,3258,3259,3260,3261,3262,3263,3264,3265,3266],[3267,3269,3271,3272,3274,3278,3279,3281,3286,3291,3292,3293,3294,3295,3296,3299],[3300,3301,3303,3305,3306,3307,3308,3311,3313,3315,3316,3317,3318,3320,3326,3327],[3331,3333,3336,3337,3338,3343,3347,3352,3353,3356,3357,3360,3363,3364,3371,3372],[3373,3382,3383,3393,3398,3436,3437,3439,3448,3450,3451,3460,3465,3469,3470,3471],[3473,3477,3478,3482,3483,3493,3498,3499,3500,3501,3502,3503,3504,3505,3506,3507],[3508,3509,3510]]
def c_states (k : Nat) (packets : List (Nat × Nat)) : List (List Nat) :=
  readStates corec_dict 4294967297 k [] (huffFrames corec_palS_len corec_palS_syms packets)
def c_hints := huffFrames corec_palH_len corec_palH_syms
def c_fragments (p : List (Nat × List (Nat × Nat))) := p.map (fun x => c_states x.1 x.2)
theorem c_step3 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 2 202 202 0 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms (.leaf []) xs hs = true) : LevelN true corec_T 3 xs :=
  levelStep_fast (nl := 0) (nx := (.leaf [])) (next := (.leaf [])) hs corec_cfg (LevelN_nil true corec_T 2) rfl rfl h
def c_d3_0 : List (List Nat) := c_states 43 [(192,0x57cf45ec685da68c577d0ba83d977d449a5df508bbe3ca20bbe85df575d05dbb7f3be089fbb9df08b3acef845e5962780f699df045b424eae716e0955fb1b08bd12ea8ba83a8df08b70ff3522cb13c3603dba77c07b54ef80f6c9df02de94cfd129fa56f636a2ed8df03814f8f9f83824bf6a83c4cf5078f1ea0f59b89b8459b0fece0c5ef3e0ed9c),(35,0x35dfa8f38031f3bcc1eb9d81e116755df0575c9f3c127e7aaf)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l3_0 : LevelN true corec_T 3 c_d3_0 :=
  c_step3 (c_hints []) (by decide +kernel)
def c_d3 : List (List Nat) := c_d3_0
theorem c_l3 : LevelN true corec_T 3 c_d3 := c_l3_0
def c_x3 : FindBank := (.leaf c_d3_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq3 : c_x3.entries = c_d3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n3 : 43 = c_d3.length := by decide +kernel
theorem c_step4 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 3 202 202 43 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x3 xs hs = true) : LevelN true corec_T 4 xs :=
  levelStep_fast (nl := 43) (nx := c_x3) (next := c_x3) hs corec_cfg (c_eq3.symm ▸ c_l3) (c_eq3.symm ▸ c_n3) rfl h
def c_d4_0 : List (List Nat) := c_states 128 [(192,0x15f3f45da6bab8f04f2f0fbb780f2175ebbe0aeb962ea1571e40f55ba12763aa83da36ea25738b751162e85f5d6f3a897adc36a25bceb6ea0f6a9ba8bb1b81d429f6982d8ba0e3e7a1773de7c1d43883d0773ba07937d9db382ec6e07c1bc1eb9de6a2667e8bb1aea89762dd45d2b781d8dc17637038f5e0af9fa2ed35d9c782ec6e0741bc),(192,0x3541e573507b587507b4356b43a83db65d41ed02ea0f6a6d4cbb39d4cb57341d466ae61b507b78dd41ed91bc4dc07bddd03cba7b780f2e8ddf01e5d532ea0fb3780f6bba07977c6f86d71e4359d12763ea88d87b9a9167313d46b38f1ea21e893d66ea45e594da9165361b5079473a8bb1b81fb382ec6e079ebc),(192,0x6db8691d756ef845e0475d425ab986e09e1a475d7e780f217550e7cfc3a8768f25d411e475d50a7d5bdcea4375d8da88b7a2adede75116f449d5cc378382dde8bb285d54bd837d34ddf542dde8bb2f9f545bbd17656cdd4eb5d8b75164be85bc69bee8be6e1bc1c070e67e3c71e40f79740f16d03ca81ed1d03ca3a07b4357db),(134,0x65d327a9977eefa9975eefa9974e9ea65dbbbea65d3bbea65ddbbea08eba85d8c7cedd4c1efa62de9a99fa08eba64a7e9ab7a85dbb746d167a0ea75e12f1e6ba85d61d0bb9b42ea6e36a08ebae37a8ba3b2b781c32ece7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_0 : LevelN true corec_T 4 c_d4_0 :=
  c_step4 (c_hints [(44,0x1da7da7da771d82c0cff4d8cd617d0bad3d05ae9b69ae9a82d416867ba670b0332d35d3705f82cb4ec1760b2d31d39d3f85bc2ee3233b8f0cef4fb4ee3ed3e233c33)]) (by decide +kernel)
def c_d4_1 : List (List Nat) := c_states 128 [(192,0x40f0578b681e0af533d03da6e806f8f7f4a8fc0fbe11efe1b1fc23be3c3f0077e3abe2b1fc77be0b1fda1cc7f41e01be325f82b11f4c98fe9ae9fa08e737e9bf6f540f3e740f057929e81e0af56f541e5f3750782bb76ea60bd1b75305ebedea1db0f7d43b6f6f507b5baf532eff3d43b589ea1da0f7d41e5b375088ea9b81c),(192,0x1477825dbceb6e0935d512e90f7378437bd94758f6a90dcec6d4dc12790b953c22ceda7be087b49ef822de8976f384df047607a89c7d2cf5179e3b86f8dc22cef323bc12c795486e729b8e7049e2d913c112dc6f29e0d676e1de0896e3764f044b779d0ef0223f9a078390ba305c1de8c1756eaa1de694f50ef3ada83cb25d41ef77),(192,0x7575db1bc22d2eb3df06716bab8f8459d126baa25d21ca6f06717e6849a1742381eaa459f351d4677efa338bd22da3f48b89f48b70fd22c7a2eafa29c7d7546716a79d4668b68541eae6a25a5425deb7516eb3c2ba897471f519c5a8975138eb2cf519c5aa6c361163d17575d512ef63e56e0959f903cbaf4f04bb1b63bc11d5b),(101,0x156f4878d824d7544ba43bcde0bf64b6a2356eaa23e75b51162e8668b684e1fa2fafa29f7543355b422df3dfd511d1b75115cb75112dd0f79c165e887a2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_1 : LevelN true corec_T 4 c_d4_1 :=
  c_step4 (c_hints [(24,0x3b4fb4d217ba690bb8ee3b8de163e1770bad7c173a7da7da7da7718e9b82eb5)]) (by decide +kernel)
def c_d4_2 : List (List Nat) := c_states 128 [(192,0x508e89342eaa24d64ba8959fe68597a24cb6849e9ba16bdfd12bdfd14bdfd2f1f3a21f7d123be8babe8bbdf447efa2417aa11d126f9d0b2f449d6d094a5faa24d7cdd444b6e6a23b537a8977add444b743a8959fa208fd42278fa11817e6d44ba2f7d4473602f511d126b66ea23b8fa117b74da88b7a43c6c),(192,0x23ef81c1ee838b683ab7aa1da2cf22e0b2e87df0596ae674f0596ba27782cb5d7c7c165df7be117975def845e5f9aa8b5bdf42b67e99754f542caafd516587ba16596dcd44ba6f7d45dc2e6cf522f2d53683825deb7e3bc162da22d690df093ed108fa2e2ea85ab684b52fd512e8ed44b5a2f3573512b9a6e2dc21b957),(192,0x167ce70390baa970423aeafdf059767ef8225b4235bd12782cba3f7c0e5defbe08a17422df7d5406f9508be74235f7f54454befa88ad9bb9b824d773ef821aea13e0935d827c1263fa2ba7aecdb824f41e42eaa2eaebb15c119daa88eadb53c115a1c09f049b17d4fbe08e93bfe6f08b3937c4f04ccf5dfc7c1aced),(141,0x49e7b74d823b701f82cba80fc165d807e0b2803f5160f742dff7d0b16d0b74bd013ed1753f4475f4505f453bd158ea858d5e85ab684aecfd5165697a8b2bfdf5165bfbea2cb82f512ec93d45b4fefa8b2efdf516d)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_2 : LevelN true corec_T 4 c_d4_2 :=
  c_step4 (c_hints [(15,0x8cd8ce61746646650bb8cf4c0cff4ff4fbc16fa6e0b)]) (by decide +kernel)
def c_d4_3 : List (List Nat) := c_states 128 [(192,0xde6a24e81fa127aaf5510f449eada887a24f66cf1e093cb44f875a1a3ad279443d127bcd45969a12644fa10f449e832bc849eabd5443d1279f3a887a5dd443c4ef66e087a24f2c4df08b47103f08b1e891df45d5f210c47424e76aa21e893cf9d449ec27d48b385dd4435bb7510f3dba6c),(192,0x10f449e817a893cc4fe6c11db60fc11da60fc165dd07e03c2797526f823b541f823b641f821ed107e093da0b78459c84677e6a227efabd7821e893c85c0b821e893d9b017822238d3f81f8459caa239f3a88e7b7e7708bd22d1ca23a76a459ca3a887a359d127b589e08ed1d81f821e893),(192,0x87e087bddd446af89f510f449e423565b5127e7dba1c0e51f0bcb3c11b57e510f6a9de08e7bef07e0aa3ca11e8fca23883dedc10f79a887a23b87510f449e832bdaa21e1da887899edd7821e893da2cf043dae0fc124bf44f7c3d71e42dde8bb20ee849d8e81e8f7d51eb9c79d47ae70ed443c4cf5),(169,0x8e5787e08e5b87e0b2e9c3f04761fa8cbc165d587e0b2ecc3f0575ca11187eaa23ba1fa83c27975447343f511d50ff2dc11ca50fc11cb90fc1279705e08e127c4b824f2a88e85bccef04769deeaf0575cd6f73822bd6e42f04572dd21f824d7649e0935d887e0935d)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_3 : LevelN true corec_T 4 c_d4_3 :=
  c_step4 (c_hints [(14,0x70b008b785ee9a19e82f8cf8ceb4f8cc617c6770b)]) (by decide +kernel)
def c_d4_4 : List (List Nat) := c_states 128 [(192,0x21a8eeedc16ef45d95dc9be08eade93e08acf5b6b705bbd17657439e087bddd459656843d127908cd72da8b2ea3d0b2fc3d093e595ab982667aea93e0d676c23f043cb24f81ec7a7b3f0d6720f66af46dc1aced50bdce73d67821e893db7b7821e893caa21e893db53782cba08fc11dd679b3c06bb76ff0fc),(192,0x26bc3e824f2a23f049e569782cb4d1d3e10f443efa2ef7d127a0caf210f449c175f37049e5b27c10f4433e896be893caa239f3cd3c22c7a2477d1757c84311d0939daa887a24f3e7510f449eada8999fa2ec6ba3b043de6a24f2933c10f2993e0a23d76bdc10fcd548bc21e832b5d5),(192,0x9e357a8b2d3445e10f448efa2eafa45e127a0caf21273b7cea24f69dea21e4a7a8b2d3424d67421e893d065790939dd6d443dc8fd4e9c7a21f7d177be85cefd1c9fc307a7909382e857cfd1769ae8ea0f16d475115e557a893d677a887a24f4cbd449abb3d449ab23f5126b48fd443c48fd4435c47ea2be7e8bb),(94,0x19588e849fa3f4458f45d5f48bc24e76849ba3f4458f45d5db6849da3f424cd1fa16d47e843547e85a51fa12761e849d8e849f93e849eabd5449e147ea2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_4 : LevelN true corec_T 4 c_d4_4 :=
  c_step4 (c_hints [(10,0x2e3e33633585be9b69dc6067fa6d0b)]) (by decide +kernel)
def c_d4_5 : List (List Nat) := c_states 128 [(192,0x389f8f48be0fd031f3a2627fa2a27fa2227fa2c27fa21f7d1213fd1413fd22f091df41d53f4404ff45f8ff45d5f44f8ff4578ff4e9f0bbdf4478ff41b9dfa2dc7fa25c7fa0e71fe8871fe8bb1fe89b1fe8ab1fe858ff178fe331fe029fc263fc463f4f2127d4f424ceba10f44994df424c31fa3a71e887df4e9f09382e843cc7d117843d175711d74),(192,0x3c849c17f2ea2cb4d09359d087a24e7e8965fa24f4195e424e765b510f533d449e4a7d45969a22f087a24e7e8b83f448efa2eafa2f3bf44b2fd127a0caf21273bd375127ba5ea24f593f513fbafba15b3c688bcb18f445e165d53d0b2faba1453fa2f57e8ad9fa28e7e88c9fa6856cf2b42d27fa293fc493fc053f8127f8),(191,0x93de5d45969a3a7c21e887df45defa74f849e832bc849c175511d9cf511c54fa887a24f4257b4792e093cb14fc1053f1e5124bf44f7c3d71ef3511f1bcfdd443de4fd443d12783dd443d127a0caf7bba83deee81ed77a9bea21e727ea21eca7d4eb49a127e763a89362fe4fa83de71eea21e893df4f53a7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_5 : LevelN true corec_T 4 c_d4_5 :=
  c_step4 (c_hints [(11,0x60b085ae9c42e0cd74f2177a78677a7f0b)]) (by decide +kernel)
def c_d4_6 : List (List Nat) := c_states 98 [(192,0x24f79a88ea0f511cdeea238fdd447353f5b08b3bcd447607e8e11796517ee779a88ec0f51c22cb6fcd443d12790ba88ec0fed8459de7177821e593bc10f2d53e093ca1778458f48b19f448efa1aa7e8babe8d5d3c84b5f449ced5443d10cfa459d12d7d127a12bcf9d443d127ab7c3821ef2f25c),(192,0x4b5f449e832bc846ad0936da175127869f50f63d3d9f86bc4c79d12d7c83d9abab751659421e893d81ea2bae516f5119db7ba83c85d09ea359c94fd451cf3c5d48b3883d48b46c3d46b4b284b49d8ea116779997043d127bcd44737bbe70575ff6544977942fae53e511dd4fa88ace35d45fbd42f515d72843d),(142,0x8b70f3947ae74ed44677e37f98200f4f21706b4b398b82253a1159f1f3c13fb942ff74f16c21bdecab951aea9fe893bfb943592a7f946b3b29fa8ad9e51163d123be8babe42188e849cefcd4491e50b2d341ef087a219f46b3a110fd)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l4_6 : LevelN true corec_T 4 c_d4_6 :=
  c_step4 (c_hints [(11,0x121760b385ac2f616a0ba85a19a1342650b)]) (by decide +kernel)
def c_d4 : List (List Nat) := (c_d4_0 ++ (c_d4_1 ++ (c_d4_2 ++ (c_d4_3 ++ (c_d4_4 ++ (c_d4_5 ++ c_d4_6))))))
theorem c_l4 : LevelN true corec_T 4 c_d4 := (LevelN_append c_l4_0 (LevelN_append c_l4_1 (LevelN_append c_l4_2 (LevelN_append c_l4_3 (LevelN_append c_l4_4 (LevelN_append c_l4_5 c_l4_6))))))
def c_x4 : FindBank := (.branch 384 (.branch 128 (.leaf c_d4_0) (.branch 128 (.leaf c_d4_1) (.leaf c_d4_2))) (.branch 256 (.branch 128 (.leaf c_d4_3) (.leaf c_d4_4)) (.branch 128 (.leaf c_d4_5) (.leaf c_d4_6))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq4 : c_x4.entries = c_d4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n4 : 866 = c_d4.length := by decide +kernel
theorem c_step5 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 4 202 202 866 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x4 xs hs = true) : LevelN true corec_T 5 xs :=
  levelStep_fast (nl := 866) (nx := c_x4) (next := c_x4) hs corec_cfg (c_eq4.symm ▸ c_l4) (c_eq4.symm ▸ c_n4) rfl h
def c_d5_0 : List (List (List Nat)) := c_fragments [(32,[(192,0xbb34fc11dad77ad3e08e5abbcaef0472175511cb25d44716d08ed3744593a73858b7ed12757a2223aa11cf9d08eadea88e5f37511cb66ea2cbb39d48b2ba1b50e5d1371c782c16bb9778459c24f2ea8b2ece709bc12797469f824f2ea8b2ece7eebc12797669f049e5dea7e093cbad4fc),(28,0x49e5dda7c11cbbb4fc165d3b75a7e08e)]),(32,[(192,0x18c75d50e5d52ea22bb1b50e5d81cfaf03976073a7e087849e5d19be0879754190af2ea0ed61d19750781d06f043c24f2c97510f093de5d0b2d3d3a71e3a74f032bda21e12705d75443c24f2f9ba8935d8da83cbb03a8ba1bc1c07dc7821e127977a6f821e127975a6f821e5dda7c),(2,0x2)]),(32,[(192,0xabd10f09311f449b6d754472973d44728ddea21e1279476a21e1279536a1cbaa5d44575cdd449aec57511c24d7636a24d7436a0f2ec0ea0f2ee0ea2dde1765750ba1bc1c079c782395cfe9f84c79cbaf4fc22ce51f548b4726faef0472fe7ba7e0af6745bbc21e1ac8bb3849e5d3ebc),(3,0x11)]),(32,[(167,0x165d01bd48bcba83a916974364b78239465e0cfc10f2ea8779aa06406e4c9790af6088eba8395368cba83c0e3d7821ed11ae7aeb4de087849ef35510f093cbc3a8923ce8b2d3d1ab910f0867c359c110fc2477c2eaf84b5f0d5c893c0caf2ece3c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_0 : LevelN true corec_T 5 c_d5_0.flatten :=
  c_step5 (c_hints [(192,0x466eb274cd964e5d5ad368dac6cabaeb6d5910aef9755a79eaa82f3d5af66a84c2130ef336b36cb3f1753f2f3a9f979bb3b2ce9bb6d9e8565a7fcbb65c32d5f6b73dbedc762fb9b9c6e737dc3995ec29d5bec13cbd91bef0f7e3bd7dd06ecaf6633abecab67e59c5f6dbbb1db3ec377ebba31df2ce597bd1d8dce633e8ce63b97da8cfa3be7dabad1d79eb5b3e15a72c2ce299e2ff175eeafb98acfcee607bbdddb9b8edd67cd9c567d73873fd9df76ab3cbed367959f9f63cb78d3e79d7cf2fbeb9e3ee76e62e38c53221734a731b1e3984b8ec7379c5dab1334a5d80d9e377cf33a9ef936693f526dd27addc6efe6793d96ef377ab3d8cf8fb),(82,0x61bb8f436babc35db4fc2e7d92baa0aef97dc7cb115d6f2fb41602b5e5f6f2cf9795665bd2f91968360f307cf3583b41c7f74dfbefd966aa0b23dd6eec5cf77743a87f656bbefd90eec9bf63bbb8cd7742ad764cbbe73a211db0ec467e1dd0cf99b)]) (by decide +kernel)
def c_d5_1 : List (List (List Nat)) := c_fragments [(32,[(192,0x1aa239669ea21e1279476a22bbd37a88e5e77510f093ca9b5115d737510d762ba8b2d7507511c24d7636a23e6a866b086ba1b510d74add4476a9ba88ef3e375079760750e5e1d09743783a8b7785d95d42e86f0701d8dc10f093cbaa22bb1bd1be087849e5d99be072ec0f0cfc),(9,0x43c24f3e7)]),(32,[(155,0x4737baa88ef3d1d44779a8ea23bcfb6a21e10cf88b384b5f093c12bda233b54239f3f0ea21e127b4dd0b2c7a2cb4f459657a45910f0b83f06ee47ae7091df0babe179df88b224f032bda21e1273bd119afa21b6d758dc)]),(32,[(192,0x2b79d0ef50ef3540c85797519750781d4398ba0e56b741cb96e829f6305ae8756f73a12ede7425730de0ea2363aa174378380ea0f2ef676ce08797543bcd503215e5d465d41e07c1bc110d7e887b44696fd116daea886bb5eea22bab77df5e093cbaa2395d5f37782cb3a21e127bcd58dc),(2,0x2)]),(32,[(192,0x139d4457449ea2398b90ea2395a9ea1cba45d4596ae683a8b2ec5ba8896f459784b3849ae88d6f508ab9a115a1d0974878da8bf67447cd50cd2ea115dce845687bcea23c5d50cd2b986d4472d1dea229f68b05aadba88e5527a893ca44f51279573a88ac6f29ea239519fa88ac6ec9ed9c),(12,0x93ca9b5165d)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_1 : LevelN true corec_T 5 c_d5_1.flatten :=
  c_step5 (c_hints [(192,0x11fbcfda8eecf7273d399b9e9ec9cec1771f1ec8f687bb99dcf660bc39e8f74abb45dd9ee477718eee9cedcdf67ed9e82a738682e0bfddd067672399cdcc47752bb85dc9cfc3b25d9c227394ece2bb05deeef9cc9cf5cd777f3b57355dcaee85764f3bd3dd0ec93976cbb17345dc2eedcc86705d9ccef3bd73c19d867e19d477b1c8ef876433d08ee87783391064b625b4966d337e9b1cde66c336e9becdf69def55e272f69dc6d1bd8ddc621bb0d9579d65375b3acecc6cef565d6659ed5b6af9b4f556aaba35954257059cadb4e056dcb309ee3725982c8bb4ef7aa84b2d82ef7aa41397380bbc5d7bab8e7abbe47372707b9ddd398ecfabb273ea),(192,0x375ecf952714de24ef1bdda8d946d2823711b20df86eb067c60b5f5806dc99e9d3ae3d644ebbb31b3e2d61d6d5fb5e5acad606be4b5e42c2d6a6b735c42ff4c0cc4d79e35be9e6ad995790b1bbc32b2dd26af4adab52bc94adc5602ba2e598ae8f4f0579cbd159d2c1964cbaee9d69c766ad0af485d574e9c744ad38f54885a42cc97ba6ba664b885c92d49706624bca7f2858c05be2eb3a6266b33d9cf16602b3335158e9a0aeb9722bba5fd2f196802712739f6cce673bd4e4d3dc1d20e707583c41e5e7d838c1fde7d03841d05e7c79d1e74a13779ffecc33fd857f7dfb3b9c4679fde7ef8679fdba9a7eebf71fb619c7f65fb0fdd0cf773fbedd4ebf69fb),(3,0x374a1619b)]) (by decide +kernel)
def c_d5_2 : List (List (List Nat)) := c_fragments [(32,[(185,0x43c2591278195ed1273b5421e127ab681e551f5443c24f28ed4472e93ea22b3e88ced508eadb5ba8b2caf443c24f688cd7573511cbf4fa88e5eb7511caf4fa88eba7f2dd4575caa0644f2eee75115ede97511ca74fa887849ed11ab5a1d4472f3ba8879536d9c)]),(32,[(181,0x17d7c4ce705a15d73a21e127bcd08ea0f423b6ef4239bdd08e3f7423905e847353e8596744567d119df17423b19fa11c41e8382e43d0885d8eaa2fae7211c35eb6a269f09c7c4ce72d5752673b447275eda887849e5e1d443c24f16d0b2d3d126b3e8963cbad9c)]),(32,[(185,0x2ecae80eb8f0397607a67e093cbaa2797407ddbc1129f44567c8474ed08e0b62ea238f9ea2baffb2840cfe170bf09fdf092ef3a2fae53e8bf785fee9e88833f447eefd11e8fc8473dde847753e84567d119d8d74239c9e847133f423aeef423985e8471dde85fbd42f4269f09c7c16ad9c)]),(32,[(163,0x165a7a307910f0867c35922c813926738221f843ef84b5f0bbdf0c1e449e0657b446af443c24c86fd126db5421e127b47d50e5dc2ea1cbaa5d44575cdd449aec57511c24d7636a24d7436a239473a83cbb03a83cbb83a8b76ba03ae3c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_2 : LevelN true corec_T 5 c_d5_2.flatten :=
  c_step5 (c_hints [(192,0x1f67155c433b23d9e86672e9d9eee29c68a5cc667ae9d8cecaa5d5a33d89cab6eb22ab99d519dbd5185dbd5eacf39f742f92168c067866087805f09ee9ae9b9334d49a08734d805cd3540ec00b8903fe9881fbe0fc07603e131407779c80f5c038c1d00fcf3841d19e7a79c9e729be07c2784c042c0903881d80fc071b7397eddf78e7e7b8bda39d1cfd73b4bdf399cee2f758e7ee65ce7c8e6ee77a6d0bd9d85ef9677e7bf7359d9ceddcea1653b295f543b419c9fb77dbc277db7edc19d76d7b73dbedd1edf776f09be99a9c33d6dab4e867cd3b34e0dd8d19b7cb53d36fc16274eb5),(6,0x30baedd96cf51)]) (by decide +kernel)
def c_d5_3 : List (List (List Nat)) := c_fragments [(32,[(186,0x9742b86d449ed2a7a8d648b3849ed42da15f8dd447636dcf5199ca84776c73a8320c79219f215e5d41dac3a0ed4da32ea0f03a83d8d23aea32e917c1d43947380fd9c10f2ea8327079219f215e5d41dac3a0ed4da32ea0f03cf5e08797596f049e5d511db0f783de0923caeae3c)]),(32,[(188,0x23b719f51aced6bbd46b3b41913cbb65d443c359c24f6817511da8cfa88ede77522f1168e423a76843c359c24f6a6d4597673a8776f5076b0ea5d4457449ea359da83b54bf93d439748ba8b2ec5ba8b2f0935d11edea11d61d0974878da88aede751ac91657437d9c)]),(32,[(161,0xcaf0445fb444ebe87b357a33225e31d50d6713de88b3b1ef421e127b47435922ce51d08786b245902724ce7093da2357a2393f6f548b3951ef5079768ba8cce54b7515ece8b77843c3591767093da2c63eb0ea1ddbdc2ea23dbdd2fd9c)]),(32,[(147,0x9e5d01d99f06bf1f0a99fc29179d178f8401e9e88f3dfa23d1f908e67bd08e617a11c41e847133e847587a11db2f435922f2f07b89f0cc8977b3a2cb4f4eb221e10cf8f6791ac97ee498f253de70443f096be3ac893cbbd9c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_3 : LevelN true corec_T 5 c_d5_3.flatten :=
  c_step5 (c_hints [(124,0x453e2b4421608b2f19b1ec8b9a8c509800a29a22f61645ca13b85d1c2c9e1684dde75e4276f747284cd66aa76db75ad8b256e2b75f05858cf8cd09a13e2da13f85858b745b9d3829e11645b809f0b756222585d5998cc8909915589bf9755d4b0b615d6b2cba65d4532976166ff2faa61742bad4596a13842b75)]) (by decide +kernel)
def c_d5_4 : List (List (List Nat)) := c_fragments [(32,[(192,0x39e17532f2ea0e573465d21d07519e5d422ae61b50e5d81d4cb381913cba8395cd0574360389b82397f39ede08e5d50e5d81f66f0472eb33f05967443c24e7e12cbf093ca84768faa22ba1bdebc11cbaa1cbb03acdf043c2397e10bdf849e095e5d50e5dc1dfaf049e5d667c),(4,0xe5)]),(32,[(167,0x433e1037c2c8fda2305f44677a2363aa11cf9d08eadea88e5f37511da36ea2394f1ea2396cde4dc1107849cfc3591f6489c83384b2fc24f68755e8748fa33c17a0f79aea88e5577511cbf9d4472e3ba8b2ce8cc916768736d5cc4dc)]),(32,[(183,0x65d3b7475912c9e64f2eb85e1f745d1de8ba9b0de0e0382397559f821e1707e12797546f0472ecb3f043c219f0a2f3849e5d50e5de67e06f043c206f847093da2275d77faf0472e8b3f0472ef33f047217423aadd54472c97511cc5d08e2da11da6e85c1f9764dc)]),(32,[(164,0x8af9b86d43975e9ea15e5d5b7510f096728e75174ade0750644f2eedba83227976f1ea0ce4397609ea03721cbafcf5323c872ef2dea1cba2cfa872c9741cc5f438b7a1da6fa237254e419c80dc991fb060be088f833bc1b1d75072f9ba32e813f0701c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_4 : LevelN true corec_T 5 c_d5_4.flatten :=
  c_step5 (c_hints [(192,0x2b55ccfc5d04f6d6d7c5e6f179ad56ab55aad56b7b5a9e2f35aad540975eaf66bc59bb20902dd900893d6ec8912377440907e7683a79eef3edae78eebb9eb986cf5bb2dde6ee5ce3ce619cc1398d8d1cc261cd3b7bbbbd9bf45b62fdcd29ee2dd1758b8c5e62ed1698b8d9e916d8b1c5f9ce896ca2d717ce73bb9962c31626668bb45d401a8bcaa2d109a53f9ba8b133245ea2cd16a8b545f0e899f5650bd8b9c5f099f662d38122e8522fab240a49b3db9969cf467b7ddeb982aeacd9caaf779aa),(30,0x1e2ca2ab21967dc54b6d3eeeeeaaeaead572b555ac)]) (by decide +kernel)
def c_d5_5 : List (List (List Nat)) := c_fragments [(32,[(184,0x2ecae8ed4435daf7510d76edd44716dcd45bbc2ecaeb0ea0c89e5dc2ea21aee8bd443c22bb24f516ef0bb2bb9b510f682dea459da233b54da8999f843c24f0a59f5d7375115d427d4457609f501be5d8aea25d8b751f6b086bb1b511592e844b7a23a6fa4591ab93a72ba1b01c)]),(32,[(163,0xe57bf41913c84fd11b0fd10f093c12bb1f41913d1eea8433e22ce12d7da233b7ce84567d119dd6d0b7785d95d1d086b2f7a10d5d9e81913cb72f42dde1765787d51659d10f093c12bcbe6ea239669ea459da2223e88ced50b76ba3b01c)]),(32,[(133,0x203c933a781eb3fc0ce406e4c8f2bda2275f443c35911c24eaf443c24f04ae0be88788b3849e09588fa235cfd10f0867c45911c25af849e095cef44696fd1ac91646ae70959fc25aedb5d01c)]),(32,[(116,0x221afd1ac91646ae4e9c813913dc901e499c7849cfc2397e22c8867c1ec1be145e4d7bc813929ef25b3f3848ef8354fc2eaf88b5af826cff05cefc2c5bf17ee48b2357274e409c89ee9e5d01c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_5 : LevelN true corec_T 5 c_d5_5.flatten :=
  c_step5 (c_hints [(192,0x32ef877dfb171e636efa672aeb8cae326fd9453eaaaaeacd112eada8dd8a052e744d3bcbddb4c3b75d8b995e9aec739d739815daaec3a9f398e7302bf6543b2fde472ed056b0b3e59cebbb9a939d398cfd805da2ed3f64e74e623f6f3b00e7616760412d89753bc09e89753397653e1f9c4edc672f8ee1cdc779b1dd0ce233c8ed87743b21de0ef9fa7e1edcf6ea5d2dbe96d872d966e4b619beeaf56bd5ad76379558de612fe27a812fbbbbbbba7d660be3deeeeee2fc595f165bc597bb579e),(38,0x955cbb91dafeeaa67657ba2a2a17189fd9520ae0a145423b1fde2eeeee72a)]) (by decide +kernel)
def c_d5_6 : List (List (List Nat)) := c_fragments [(32,[(147,0x10f6bba10f093cc5d0b2ce88acfa21e1278257b446765b42cb3a21e10cf88b384b5f093c12bda233bd3742667e8af9fa248fc2ec7a28a7f0bd5f84ecff0b59fc2b67e1473ce8a27c248fc2ed3d3af2caf444def5d01c)]),(32,[(192,0x2ea12f2b9a0ea25d61d0977371b5162de916b093ec211f0b8baea12e8ed096b0bcd5cd095cd361bc1c1ace5d367c11ab5d3178359cbaa1cbaa5ddef0472b9873f0472efb3f009c9339cbb6f7822ae3c88b3b44677e6aa459da233b5e1d45967443c24f04af2c97516d71e421ef77d01c),(3,0x1847)]),(32,[(178,0x4b1e0fbdf85d1fb43ad9fd16617e8b6fbe897a47d16d27e8b5d3f45a35fa24fb0a0be14ec2f42dbe2fa1c41fa60b90fd105d8ea8553e114fab681e5d1d03cbc3ea88e2da127395cd43977f9ea1cbbceea1cba2b7a8b2e8cdea2cba64f512f2e91750e0f7d0e2de91797507c1c)]),(32,[(175,0xe5d8e7e03c3591f67093da1d57a1d23e8cf05aea99748741f6dc1ac8fb3849ed0eabd0e91f46782d76f1e1d644b2459da1c23e8b05aea89672b9a8975cc3704f0582d754cba83bf3c160b5de5bc160b62e839b7f4f42a9f0cce114fb439b7a2c165bdc1c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_6 : LevelN true corec_T 5 c_d5_6.flatten :=
  c_step5 (c_hints [(192,0x155405652f2962a3a82129603a9c52f214b0a5a52cbab5ac99d556ddd360a4b19acd92ee3ce6b5b7396925992c792c497ddbcf12eb9aa46e23771d92ee3ab692df1624b00d9759ffaf8977eb23f5efafa7d63ebeef5f12dbd6020ae2383e3ce307083afecbf65d7df3ee9f76fb97dd5ce6fbb59f64fb27bd96ed4a97b8bdbb9fb9e73e617bf3d82b9ef5cf5cedcc59ef5cedcedcf2ae7a7b1dddc43bed3eeead4ee8ceb4e2775eeeeec1dd82f30f78c73e6621ef8f79cca39f3c5c55eeead4ce30b505b8ce04b),(3,0x2b35)]) (by decide +kernel)
def c_d5_7 : List (List (List Nat)) := c_fragments [(32,[(174,0x72e973f53c73b439d9fd0642bcba1c1f7e8728fb9b50edcdd975079749dd4394f1ea1cb9cfd43b539fa89672a0642bcba9b532e813d44b265d3b753ac897b1bcf1943d74ca2efa65a77d465d72e8cbac3a32ee6d19753683a8b0bb1b50ef3d41db9be3781c)]),(32,[(191,0x1e5d1d077987de83bcd4741ca237a0e5c27a0e517740c872cbba0e58fbd072d3ba0e5e1bd03cbc3a0e595bd072f73f41cadcfd072d8bf541e5d1da83cbbf6ea1da1cba36ea1da1cbafb7a9d67683215e5d61d439744ba872eb0dea1cbb437a8321cbaf8f50e5d5a7a872ed73f81c)]),(32,[(134,0x258f031f8e0fc54f819f00df191f8d0f2437224e709792fc75912caf686af44b222111f4190af79e8741dfa1d56fa0f797541cb9cf41ca65d0728f3f41ca14f4221da1ca94f4221da1cb5bd81c)]),(32,[(192,0x194fb2782bd9572aa2bd95d511572a8457636a2bd9d423b1b537511ca6e39c46f824f2e80bf049e5dfe7e08aec6df9f81cba45ef9f823e7f849e5d4fbc11dcdc6e39f04705a873e093cbbbcfc12797579f82eced61fd9f05d9cbb3cfc12cef341d077a0eab7550e62e84438b68443a99e846f8eb1e5d81c),(18,0x4beeba8455371b5115d)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_7 : LevelN true corec_T 5 c_d5_7.flatten :=
  c_step5 (c_hints [(192,0xaeca570ade5d32d6964cb5e5cd2e427de5bd2d7962e754bb33665e4ad7977cbad22c6975add2eb96b33e7398b3ae5999c59e4e979cbc73ce72e2bce5972dc579e65a4ac5979965e6aa83975ada54bd65d8aebecbad6aecbad4d97d4bb6397d41cbcb65b52f39ce4d979ce739cd6b5ae739ce735ad6b6db6db5ad6accbaf72e94cfbccedaae109e427e1e5d5730af9e9782ba922fb827da5e99d2b2eab0b5a5d6a7a734baf7777711352d4cc697d4beeeeeeeea969d66175d05d474fbbbb39),(112,0x1137fcecd5eb66ab36855b259eed4afddb59d9dd6552bb5eefacf8b3f6e9ace4b3f364aeb5095d6b5f15d6b6db6db5ad6a0cbd15fb9e739ce8acc57f4b915d9cf9ce7322b515d6739ad5b5ae6a8575482bbe5d54f2faaa797d559eaacf550f2faaadeaae)]) (by decide +kernel)
def c_d5_8 : List (List (List Nat)) := c_fragments [(32,[(192,0x3275d5115da1d19e0968e88f9aa19ac271d7508aa6e3794f05975befafbc11867e423b27dc3bc115d8da88ab9c857b3a847636a6ea22b1b42394dc73c8df049e5da17e08bef397390bf049e5dc17e08aec6d05f822bb1b817e08872e917d9be0939fc24f2ee7de09fdcaea8968e88f9aa19a5d8dd93c),(17,0x11867e89e5f849ed11)]),(32,[(192,0x2b0e8457371b511cb477a88e58f423987423b36a6ea23bcd08e4d7a11cb1e84766f8dd4472f0bf1ce08872e91739be09693c849ef35511c24f2f0ea2ff7c21e5d51279476a24f2a6c89e093cbb9cf835a59d12d279544c2ff2ea8b2ece75ce0b85f849e5d5165d7c7c4de08947aea33c),(16,0x11ddbcda88aac7a11)]),(32,[(192,0xcdc6db9e0b77bcf545bbdb9befbc115d8d98bf04b472a8be5f85fbc21e11c24f2ea8b2eb3ba93c17ef2ee8bf043d19a5e183d6125de7211d05d08e11d08ee2eaa2394cba88e5d1d457b2ab1ea239545fa88e5917ea75a3908ef3423935e8472c7f6d447288bf510f2ea8af6573639c),(10,0x2567aea11d)]),(32,[(192,0xd0aef6ea2392dcb9f511df9c7ef515ece8b77843c2ece127b458c7d4238f3a11c3b423bf3a11c96f9b5165d9cea23b556f511d9b337511de616ea23e7a8477371b512ee3b86d4476bd3f8dc10f79a148bf093cbaa21edcda8b2e93bc8de11672ea8b2e85723bc3ad1d11f3d19a5d8db73c),(9,0x271f6a16)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_8 : LevelN true corec_T 5 c_d5_8.flatten :=
  c_step5 (c_hints [(143,0x192ce46b7a53f67355b2c9394e0e57653800028052db592cafbe694c1f6b7b41d9740cef738d6cca786de56e657fbb02bc9ebef75d49ed676bece4aa45444ed39776c2eb5cb30120659d004c96608992cc000155c63bb2eb4d91726cb8da7202bdb67526b5f5b6caa552c13db57bbb83d75)]) (by decide +kernel)
def c_d5_9 : List (List (List Nat)) := c_fragments [(32,[(192,0x279093de68401f843ca849ed1f5449edcd953c11cba12fc22d1dbe2fc11f0fdae2fc127977b9f08b47211d3bf353ad2790af6745bbc21e1767093da2c63f9a11d41e8471fba11c5af4239b9f42b17f97544779abba88ef3423b35ff9d44779b97511de78eea23bcd08eae7d2df8dc),(11,0xe5d22e3cf875a)]),(32,[(192,0x5423bb7aa2395cde9e08e1279758ef0472ea4bf0495f093da2d23aea8b0b2ec6d6dc11cbaa22bb1bb9be08e5d5115d8ddcde0bc7cbb12fc138fa21e91646ae8e423847423a7684e3e10f2ea88ed3cea23b476a2bd9d61d457b3b9b511d61d08ee6e36a6e0b2e9171e7c),(12,0x8e5dc97e0cce)]),(32,[(192,0x35addbef519a57312ea22ae72cf512e8577b751151de6d48b4550cd2b9a6d44574c9ea2532fa84ba25e6dd4423aecfdea225bd21d44575a9ea25a2a86697508ae6ccdd46697726f522caea0e1b059623aea8b2ecfdea2cba43b8de08e2da11d5bd5115dbce9378459cbaa21ae8ed4435d73522cae86cadc),(26,0x4aa3ea12d6179ab9a12ee170aea25)]),(32,[(174,0x435d1da88aeed3d44b47447cd50cd2ee3ba8cd2e873d4669777ef511d11c5b4334b5a25a71f449d1d19ac271fcd50ce2f1b1e466468f58513e1447e10d750cd29e7425d5fbdcd466974d6f51991611c2cba84bae7d6ea22ae7ab7a8cd75cf0ba9169742b86c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_9 : LevelN true corec_T 5 c_d5_9.flatten :=
  c_step5 (c_hints [(175,0x1922595f7cf756d67c7db6b3dd5892f3569f34f98e8ee7294e635614be25a6ad517fabeb55b59b59f59b59aeae757df36b301de76afbe7c5ab26b3227d38d59176493e7d664bab1def9956af874357ee3f1359baaed563bd883bd7ab355b199aadacc9271d78d9759dc754bef9a7c6ee363a3b9b8ca967baab955839f5c73ab2b09cb9565294a5eeeee22ae2ac8956552ad7bbbbbaf4eb5455a2ae989aacc89a1565c55dbb2b3699c94a7201c9c665740b902f28b07d95ce08ab2b)]) (by decide +kernel)
def c_d5_10 : List (List (List Nat)) := c_fragments [(32,[(158,0x338bc347e19dbbad22d38fa35a5e19c5e0f693e179f25fb922c9dcf47466ad6fd119e7f46717867d3ed19ac205788fa4596de8b507e88eddfa22defa2282fd19ae2fa2db2f5424d7474459551d0935e1f544b47447cd50cd2eabba8968aa19a5d1d86c)]),(32,[(187,0x44a7d11c5b4335a75912c8d5d6154e744677a23e7a225b5423a2253e88ed115ada11551f54457773a88aee6d44576cbde70472ea88aec6ec6f08b457571f0472ea88aec6ca6f04716d08eade9fde1168f9aa87b47466b6888596d0ccf697a338bd363e2d2e86c)]),(32,[(192,0x1b43a88aebdba88ab9542f1ce8cd6165e11c24d7447b7a847587cda88aebadea23b9b02ea22ba02f5165e126ba8455cd08ad0e8477369b53ac896b0bcd75097587425dcda12ea6c878d8335975459748ba8cd2ec6cc6f8239754457636f378238b684756f6fef044b7b79c),(4,0x25f75)]),(32,[(192,0x23849ae8ed44574a5fa88aec03ea2dae74457401f5115d3c7d4457605ea25a3a23e6a866b09c75d735115d8dbd44577fef511572a8eb47447cf466b0b2f08e126bac3a88aebfdea22ba1b7a8cd6115d12ea22bac37a88aed0dea2dae744577d6f512d1d11f354334bb43c6c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_10 : LevelN true corec_T 5 c_d5_10.flatten :=
  c_step5 (c_hints [(192,0x8ed7db6b2af784f52e2b93075f52caa4550cc4d5eeec75d78aad7d5eb26a5bdae6d7c4eeb2a95dae6d7ca664abeab5f03afa6cc5d658abeeee9b30ad9954740e8e8525b9ade56e138ea5ac77252b1d1d4b5e73c6b1d008bb39c814ab2b959492d4d63a16b1dc8ee7202d63a566b1d8b5919ae4d7e6b2d35b1ac31acaa486b035a0d99540fd59eac7735791d6644eab2d59aaff57dc494b222ecf771252c74888b7565d67c5dd6714b2e9d5a6aed7d58eacf563bdeabeb3),(2,0x52)]) (by decide +kernel)
def c_d5_11 : List (List (List Nat)) := c_fragments [(32,[(178,0x114dbf4478be88d8fa24fcbaa19ac22a65d08a853d08e88ed115ada11c24d747422bd2fd08a88de8456b5e845771f422b84f422ab1e8eb47447cf466b0959ebdb422b80fa115a97a115e1bd08ab4bf422b52fd08e126bc3ea8cd6115d3cea22ba80fc6c)]),(32,[(157,0x165aeb8bd070eb225ada2de6baa25d735165d61d4597736a2cba9b8b70455cad6bd44744716d0fb5a75912d65e8959fa271f44befa208fd10f460f2459343c8d5c90dd1d3ac89693d19aabd1182fa2223e88cef4597849f9aec6c)]),(32,[(192,0x1013e5aae859665fa165297ea8b2d7476a2cb5dda7a8cd2ed7ba8b2d76edd44707ba11c5b425acbd165f9aa165ad3ba22f2d750b2d5cbb9a8b2d7615ea2cba32fd45977add4cb5d73c2ea25d73367a91797519770b857522ce542cb5734da8b07be8b16f409f61417c29de158eba25767ea12ec93c8741c),(5,0x165f175)]),(32,[(177,0x3ed61279754597f3813c1f6b093ca85869faa2cbb36e76e116b2f467179754596bae6a2cba15d459748701bc165d21ef9f05974873e7c22cef355165e0f742cbc5b445e22d65e917967466915fa6c7919c5e379f2347ac45b8f8bf72459c1aa7ed16588fa2c7efa2c82f5d41c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_11 : LevelN true corec_T 5 c_d5_11.flatten :=
  c_step5 (c_hints [(192,0xa0ddc781b40ddc681bb8c080d9a6e03729b14df26f52710dbd9b26c93781b84d812ebc7eb1f5f6fafbd70663eb6f5f7acc17febeeeeeeeeeeabfae227e6f5d6fd65294b7671eba95f4acad71ebfb5c3addcd208bbbb969734be635d6b5af73dad3d6455ad6bdc455ad6bdc445294a5ebb5948bbbbbbb888aa552ae92dc9f2d9f71565cc1541579cc0d2fa5d7cab22aa1559cc33393726e4ca4eba75e5ae9d68e6561b597afad6113f135af8abc9eb5b5d788aa856),(54,0xb8863771fd9864ea1b995e99c86e837f7b065b06c837ee771dc771dc771dc701b50df1cfc1bb8ee3a3da041718b8ee3e0dbd2ee3173245dc649c13dc60e741b20dd76f516a1b)]) (by decide +kernel)
def c_d5_12 : List (List (List Nat)) := c_fragments [(32,[(192,0x221cba79d43975cba8b2eb9a88872eb0ea221cba25d45976875110e5dcda872ea07a872ea6c8b8335977e5f824f2ebcbf05979508eadea88e5735165d21ce9e0cd65db97e08e1279744ef0472ebe3e0cd65d397e0cd65dd97e08e5d597e08e2da1111d508eaded13c),(19,0x728bba165eda0e5a77d5)]),(32,[(192,0x65a77510f2ea88e5207dc5e0b2ece7157e08e0775e57e08e1ae8477175511de7db510f06ee7093cba16e08aeb9bfe3e08d5aeb2bf0472897511ab5a1d4472bf3f937833597695f82cbb39c95f822bae6f8afc11cb96e8afc165d9cf0afc11c16a0afc3ac896768b55e8779e87287aa110e532fa45c),(25,0x2cbb39d44b3954ba88ecdf93ccdc11)]),(32,[(192,0x165d9cfe4f043cbaa23b441ff9bc165d9ceeafc1631fcf5458c7dcdf03e08ec9f6d5f821e1ac916409ce1278222fda2393aef13c115d737357e08d5f6f54476ff3ec0f833597681f066b2eeabf0472eaabf0472ecabf04b59650d6967211c23a119d85aa88797545965508e51d08eede6ccdc),(15,0x269f09c7c21e5d5)]),(32,[(192,0x68ee2b823be9e84716d08eada11d32fdfc7823bcd505f043da2356baf37c119df9aa88af16d0aa3f0a05fc2f0fc24e57b445705f44573bd16ba7e88aec75d511cb96ea2cbbfcf5165d017d45974c9e4382cb2a84776f54472b9b53c11cba1afc11ddbd511cae6ab782397409f04708fbeafc),(17,0x935d1d0935e1f54435)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_12 : LevelN true corec_T 5 c_d5_12.flatten :=
  c_step5 (c_hints [(88,0xe8dd4ee27643b0dc1cad6ee78aba5d81ae6ce5cc0d7ce7873a62ad9cd9c7402627103bfb9f23655b949d53792e89fab25380400003a70e4ced7b0f39a4cf57b689f2f7ab71396a1a7e6dfb4fd5169d341aa289d2365cb664cbf0db1ac786eae1b0e1bb0d8)]) (by decide +kernel)
def c_d5_13 : List (List (List Nat)) := c_fragments [(32,[(192,0xd4d893c144fb446475d05be08e5d6d7e0b05aed6bf04ccfd10f449e8a59f5422ba3a1152d7e845735fa115e1f54457476a22baa4fa88aeb0ea22bb9b737047446ad77e6f82397535f8218fda33523aa115ce7a1132fdb422b62fd5115d0e7a88a897a1d4457705f9b70eb49aec6bf04b435d8c7c),(18,0x8aeb0ea22bb9b5115)]),(32,[(192,0x42cb3afd0b28ebf42cb4efaa2cba79d45975cba8b2ef6bf5165d61d459744ba8b2ee6d4597503d459753739c19aca84776f466f05967466b0b2f2ea88e5733278259cf7caa459343c842f93b9e768708ea839429e83974741cbc3ea89672b9a89672d0ea5c3ac8968e88f9ae893c),(5,0x165177)]),(32,[(190,0x43cba46fc124bf68b61bf5d15bc11cba86fc11c16b42f8239760df821e12797516f821e5d037e08e5dfd7e08e5d7d7e08e5dbd7e08e5d3d7e087849e5d85be0cd65ddd7e0cd65d017c095e41e791991ac9d644b585e3e17ef0b15f859efb45aaf45bcf45975fe8b287aa16532fb39c)]),(32,[(180,0x8b39b68467616aa75a1e9d693c843c24f79a165a7a24c89fd10f093c0caf6893b1d5087a5df5443cbf6ea239769ea2cb2bd10f093da2335d5cd443c24f2b0ea21e57c7a887849ed11ab5a1d443c24f2a10f093db9b510f693ba6c10f093cbb8b7c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_13 : LevelN true corec_T 5 c_d5_13.flatten :=
  c_step5 (c_hints [(132,0x744f5dd9bdda2e86f650b3f339b39f70ded6f75416f5976dbb659b4c9fb537d45993f174f9d3a74fe53bb6eabbbc1e752dda0400aa81ec9775baeb3921cece7c073a2cfd5fd9c8b297d693a26f137da93e52cd17bb14cb8936c938a4e49b84d826e536571c26fb927f49d937da1395c6d493d6bd55eee5e9da27eaf7757aa71b849ce27049c876bd3c663787dbc973173)]) (by decide +kernel)
def c_d5_14 : List (List (List Nat)) := c_fragments [(32,[(176,0x8e5d637e087a3591f68e88a57d16114f211d56aa35922ce551d443c24f2e9e3c1f68e5a27c10f4433a2c229e5510f093cba3a887849e5d511cbcef66e087849e5d25be08e5da37e116b2ca12d0f46b4bc338bc27f73a25ac2ff74f2a6c)]),(32,[(192,0x1cbaa6fc11ab5dc17c3ad0f4eb49e421e127bcd087849ef2e8e9c7b41e8f75421e127b47421e977421e126bdbd510f093db9b510f693b8170472ec9bf043cbac2f821e5d107c10f093cba02f05979754472b9ff3c10f2e89bf043cbbc6fc10f093c12bcbaa2395cf9dc),(10,0x457745ebd782)]),(32,[(192,0x3c24f79ea887849edcdd97043c843cba0b7821e12797696f824f2eb9bf043cbb20f821e5db37e087bcba10f093c0caf2a10f68e85965dd087bb7aa21ed61c9dc22d1d134f9754457476a22bba5fa6f043cba66fc11cbba6fc10f0d648b204e7093da2357a233b5d5ebc),(2,0x2)]),(32,[(192,0x23b47423947423bb63b511ca3fe7510f093dac3e6c10f093cbbcb7c1ace5d6b7e087976adf821e127b446ad75d6f0cae72e95bf043cbb96fc154f9752df8239762df8459cba16fc10f093cbaa0f835911ca839547db1be08e5df37e087849e5d40f043c24f2eb2df049e5d87bc),(15,0x5967443c24f2a)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_14 : LevelN true corec_T 5 c_d5_14.flatten :=
  c_step5 (c_hints [(175,0x120f107f79c23ce07fec1fec0a2cf3683a76d3cfc67edd4ddd47d17ee6ee61dbf6dd556b54133f44cfd5dbbca64d93d24ec7453af14e18a700776eba2c2e7ee2bdd15629d14f33b32dd689ab75aee8a79db079c8a7ed2db39f2b2c737dd9bcc96f0a7ad6b5ad6f3705b785eeb6ed77775f37f9b3cd816eacf0b4f3426ef3029e0b78e7f93816c167e4737c9f996d9bb85de4ed93f64f393ee6f2d9b343d6b9cd9c2cf275c9f7271c9d73739b1b5e79b41f7374e6b9b059f89cc4b72fbc5df73ee037c676078cd981cd56e070bc1fb5e7e)]) (by decide +kernel)
def c_d5_15 : List (List (List Nat)) := c_fragments [(32,[(168,0x43c24f2e8adf057b2ae5087849ef35510f093cbc3a8af7e3942117f0bc7dde8b99f85e38f45df8e745e3e1007a790bc7c2e17f18e85969e887849e065795087849ed1d08786b3849e51d087849ed11abedea88e32e84728e84776cf3e6c)]),(32,[(192,0x22bbd6ea2356a25d443caf8fa1c1ace5d1b7e08e5deb7e08797645f043cba40f8271ce5511cb85e59e08e91f54ef043c24f2a22ce51f543947dc2ef6e087908797746f043d10ce421e5d510f6fdbb75e08e91f459e08e51ff38fde087849e54234afedea88f6f74bad3c10f093cbb2b7c),(26,0x49e51da88797edd443c24d75cd4)]),(32,[(192,0x2aa2fa11aafdbdd2e0968e55115ede983e08e5d9b7e08e5cb73a7c12d1caa2356bb9b7825a1e8d6978ee7a3a25a4f212d1d11d07ead195d1ae7a11dbee843c24f688d5f9aa8894fab6a21e1279787513fb9d11b5bf446af446b9fa359c24db7a22e4f5424d7b7aa2356a79d443ca3ba1c),(2,0x2)]),(32,[(192,0x1eb7821ed116daea88aeaddf337823972dcedf821e5ddb7e087bcd5443cbc3a8868afd10f093c0caf2ea8879476a2cbbf6ea21aeddba88795cdf1e0a23f2ea8a23f2b9b3b82c63aeadbf04779aa887b44647d110b5d927823ab7a2f821e0ddce127b446af445c9ea847445469fba5c),(12,0x15ef6b942bd95d)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_15 : LevelN true corec_T 5 c_d5_15.flatten :=
  c_step5 (c_hints [(141,0xb9129a74f54067aa073073e1dd97f6f9fa7aeaf00ec201a6819ae46c792bd23abdd18beee26df062e627ece734dfb2c13d81ce609b6ce636a7a2aaa9e9c1cd2d566ecad26a7353aa70353a64fda9be01de60776b2feb6f5bc6de7eb78dba0f3bad8b260001bfe72a297df3efab7d5b9ada4ee6b6153d39939814f8e7f93a39914fda5be000)]) (by decide +kernel)
def c_d5_16 : List (List (List Nat)) := c_fragments [(32,[(192,0xfb47299de0af6745bbc21e1767093da2c63aeb0de093cbaeaf06b4b395444a7d1159f56d46b398ba3d9e46b3820cfda1ecd5e876fbaa0e5b07f546b3b46df7382ece5d077e08d5aa88d5ae90bc17672e98be0b77977edf821e5d7b7e0af6745bbc21e1767093da2c63aed0de093cbb76fc),(1,0x0)]),(32,[(192,0xd3b42382d544756d4472a3bf511cbf4fa88eba7f2dc11cba38f8239544729e755be08d5aa88d5ae843e08eab433582d5447197c178338b3908e88e3aeaa238d5ea2bd9d11f07f45bbc21e1767093da2275f458c754239c1fd511ca5b7a88e5dfbc4b82356bb0efc1ad2ce5abbc),(9,0x1159f211)]),(32,[(192,0x1e1ac8caf23479da1d57a33c16a8394cba0e5d1f542f739503cbae785c138e5754456bae6a22bb85cd9e087977b1f0511f84f5f0863f2a165177d511dbacf0ae0c1e72ee33c19dfa39465e08e5d511cbf9f56f82c16bb62f8239769df821e127976b6f0472e93bf044a7d11c77f972dc),(14,0x1168e5511ce7ceff56f)]),(32,[(192,0x4f23ad631d087849ef342cb4f443c24f032bca843d2efaa21e1279476c3821e127975d6f823908e5fcf6b7c10f2eabbf08b476eb3c10f093cbaff78359cbb2efc10f2e8bbf043c24f688d5ae86de0968e551659d1128fd11c22bda2c16bbd6e08e54b7511cae66b7c),(3,0x75a)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_16 : LevelN true corec_T 5 c_d5_16.flatten :=
  c_step5 (c_hints [(109,0x1edb72698b4e9ddb74e3b8731cdf66e1b7583da76c46adacd5b6913b59f84ed66619b5af756b5ad74e11f9c76ee3cca06cdb792abb8f81cc07641ab6f98135ab4e8984d269a9ba9e5a7c2694faad13754eabaaaa3ede6f6c1a78fd4ecd56dd6405cc97adb103c81c10efdbbedc02e9db405fba74edb74ed559ce73bdbc)]) (by decide +kernel)
def c_d5_17 : List (List (List Nat)) := c_fragments [(32,[(180,0x10f2ebbbf043cbb6efc10f2e9bbf043cbbaefc10f46bc3591f68e88a57d16114f211d56843c359c24f2ea88efce36e087849e5d8dbe087849e5d0dbe087849e5df5be0af655ca10f093de6aa21e127978753ad5eca3ad6ef4eb43d3ac8e2faeced61c)]),(32,[(192,0xcd7423b7dd0b2caf443c24f688cd7f3423a83d08e6f74238b5e847107a11b0f5510f093cbc3a9163da21b6d75443c24f28ed443cbf6ea2397ddfb9823a0fe535bc10f2ec4be09e5f97425f0473df2f8be08dabf2a88797615e087849ed11ab5d8dbc11d23ac93e087849e5dffbc),(9,0x8f47e425a)]),(32,[(186,0x472d3be4be08786b3849ed11ab5423b3dfeb5b8239753df8334b3954472997511cb1efd4472a4be96e0a273a2356ba1cf04736fe9ea2cb28668e8895e4239b68470596d449d65e8a39e5096b2cad09687a35a5e22cbdf01efd612e21fc2a8f3a23e1fa25a4f449c95e88fbdf95cc)]),(32,[(192,0x2fde10f2eb6de087974bdf82386ba11dc5d544779f6d443c1bb9c24f2eb97043de6aa21e11cbc3a887bddd0be5f843c24f032bcbaa21e51dfdb823a475327c11de6aa2cb3a2397769e11672e94be086bb5ee087a219d116d7e887b446475dbb70472ea4be08ef351f1dc),(9,0x87976a5f0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_17 : LevelN true corec_T 5 c_d5_17.flatten :=
  c_step5 (c_hints [(176,0xdade5cfad386eb7f7b0cb6f8eb6973d71b68db4a9e1b66d3c36c3cf7772db206dbdefeb777b8a9ea077dddd1cbfede64e033c74ffd3872ffb7d718398084c00e2a06f6c67241b5ede47739ce7356bdb875e7de668005c778bb79ce739ce6786c7d7d56edf554f5db35aac5dbc9af072a9fbd798b383a6ad0381f2a7045db9ce6c0f999cafeebcbb17391dd16f4f5af69fab6db6a9c3a71a9fae3ea9e2e7eeecedf7556b51e9d0ceb5aeea76db76b566e9d3b7ee6ee76e7ae65d3e74f593964ee4dc9876dc9b93)]) (by decide +kernel)
def c_d5_18 : List (List (List Nat)) := c_fragments [(32,[(192,0x19669e3b0a87d1caa24f2e943e0d69672a8963c25a79768b823a7dfa88e62ea23b21f5511ca65d44728fbf511de684766bd47511cbd2fa88e5177511cad2fa88e5ef7ff9c1130fca90f821e5d6f7e087849e5d807c127976bdf82bded73a00f821e5510f2e933c10f093cbb02f049e5d627c),(24,0x49e0657b4466be886db5d511)]),(32,[(181,0xd6978197d1d11cf7cab37821e8867458453caa21e127977cdc1f68e5b27c10f093cba80f8239669e087849e5d4dbe087849e5d47bc11cbabefc10f2e8dde096b2ca12d0f44b585fee9e423847551658f45969e8b2caf443c2e0fc1bb91eb9c2f3bf2e8ec)]),(32,[(189,0x936daf0ea21e5bf7ea2394fdfa887849e5edbd46b22396c1f510f0d67093cb2b7a887849e5cdbea21e127964ba887849ed11ab5b17a88e5df7fa08e532e5b7823aad0cd60b5697821e127974b9e0ce2ce423a65f42384742386baa887837723d73849e5d3ce08ef351d5dc)]),(32,[(183,0x93da2335d6a5ea22bca52f510f2907f51631d703fa88d5aecbea21e127969dd4472b4bea21e540fea24f2c07f515ece8b77843c2ece127b458c75e1bd443ca177a88e500fea2397fdfa8b7795fdfa8b05aacbea248f3a2cb4f443c219f0d670443f096be1278195ed11ab5e1f4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_18 : LevelN true corec_T 5 c_d5_18.flatten :=
  c_step5 (c_hints [(82,0x4c75f0398073cbe9f0fa7cbe9dc671f9899d53b7ba31365ab729d09bbcc634e49cbb1de6c768ebf1df8ecb233b0ef0773ebb29c9a7e69d9a734d36a69a6d6a84c213150f3e22aaad6a9eb683b329d0770dbd29faab6753f1294e2dbe2)]) (by decide +kernel)
def c_d5_19 : List (List (List Nat)) := c_fragments [(32,[(186,0x238b5e8433ed113afa2357a235cfd1ac91670936de88cc3ea846accba10f093da3a11867e88e4f84f421e9774269f557eda889d7550fea2230fe397d46b2459cb177a88e1af21fd447a1fc843cad0fa89a7ca21fd443c24f2c7dea21e5e0fea21e560fea21e5a0fea21e1279701f510f2d4bf4)]),(32,[(190,0x273849e517751733f087849e065795087b47977510cf97c3fa8961fc219f6889d75aaea2356ae1fd458c75b0fea23aac49f5144e74cbd458c7530fea21ed1191d5d9ea2356b14f511cba1fd4472742393a96df511ab5b97d4eb43d3ad2791d68e888c3f56843c24f688d5f9a11d41e84737bf6f4)]),(32,[(187,0x11c9d08d5e88e4ea34f517672bcbea2dde568fea21e421e5b3bd457b3a2dde10f0bb3849ed1631d446f512796a3fa8af656b5ea2dde528fea21e5c8fea2bd9d16ef08785d9c24f68b18eb84f51279709f515ecaac7a8879523fa89a7caa2fa88e588fea21e508fea271f08788b3945df4)]),(32,[(154,0x867c35922c813926738221f84b5f093c0caf688d5e8936dae8ea6c3e8e424f2c2dea21e1ace127bcd08e3f7445e59d3ac78f6791ac97ee498f384b5f1d69ed0f66ad547517672f47f51767217672d6df511caaf511ab422238d3f4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_19 : LevelN true corec_T 5 c_d5_19.flatten :=
  c_step5 (c_hints [(122,0x27e71f9f1e70077ce1be7ecdb41f7c76cdd41ebe7283856fea77c9f20ed8b829e0b645bc2d816ecb7193e600f94ade7ce9e6007013e711f3c56c3e767279c94acc1bc9de739cd5296cc9e6b55544569b2200d3795b3dd95764f9c2600cd7b23ab164db2c58b8e1c88c5ff72e62aaaff7d3b2879c0152539bcfbfb055ba86dd60e7)]) (by decide +kernel)
def c_d5_20 : List (List (List Nat)) := c_fragments [(32,[(172,0x19a29f458453c84755a11c70fa11d35d0b08e31d08edf7423a85e84748e847693d08acfa233b0b423bb5e8575f0af6745bbc21e1767093da2c63ad6d44728c7f510f2953ea75a1e9d6b0803d3c843c24f79a12479d165a7a21e5d1f4)]),(32,[(155,0x12797e5f515ece8b77843c3591767093da2c63a853d498f39663fa887a219d16114f211c23a10f093caf9d47da3b4ef515d7d15eca15d7253a16ef443d19aa9f46b23ec8eeeb0a27c2ef0b778433a2295f447c3f56f4)]),(32,[(169,0x11c71fd087849e2da10f093da6e843c24f36df421e127ae1f5511ab42356ae0fa88eab357a887849ed11ab5ce7a88e88eea7a15ece88f83fa2dde10f116409c8bb24ce7093da2275f458c7532ea35a3b63fa88d5aac7f5015f4713dea21e5f97f4)]),(32,[(169,0x7da3a2295f458453d10f08e5f842f7e127b446af44647d19a0bb1d08e64fe847527f42c17b2f40f0d6768755e8cf05c7ba10f127f423b13fa11c89fd087849e50f421e84fe849e04fe843c24f76df421ef8fe85969e832bde5d0879e3fa11d71fd74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_20 : LevelN true corec_T 5 c_d5_20.flatten :=
  c_step5 (c_hints [(183,0xce7925591cf013cdeca17af3f94e37ba80c9baeead6b5ad5ab61739fcfbe3c53e41d94c4cca7754af38f2de79b41d9aa9e6dbac13e76e5fcee727979f3f3b675dcce393e81ee67e758f4dcbce39b74de81fb37b33bd4e339ce75b79ce739ca81f2407ce739c94772a077279c94b97b3bbcde01c047348ca4393ce4b9d9de424314a9ac13aee7679b403dcedc98ce739c9534074e39848091d000e84e480f92b15b00f52b201f74ad793b4ecf27c05fb17b9b5cdefcf533ce6fa0e39bcf3)]) (by decide +kernel)
def c_d5_21 : List (List (List Nat)) := c_fragments [(32,[(169,0x5bbd144f85de16ece8b2caf443c24e7e12cbf093da2357a2335f8ba11de9fd08e74fe8475a7f423a71f4238d3fa095e20f423b53fa10f093cc5d08e54fe86b38295f487a110bb0f423a53fa10f0a7f421ee4fe843c23bf6f421e127876fa1ad1b1d74)]),(32,[(175,0x11d39fd0b2ce887849e6f7423873fa160b57bd03c3591f6768755e8cf05e83de684f423b21f422bc7ee847767f4239b3fa10f7bba10f6bba10f567f421e2cfe847667f421e11cbb7d08e4cfe843c24f4edf423a33fa11c19fd087849ed11ab4dbd08af20bd74)]),(32,[(168,0x867da335d4fd19ac2275f466a0be8cd6119d85a11c05fd09677e7f4239f3fa102bf68b2c4739bd08ebcfe8471e7f421e127af6fa165a7a21e1278195ef3423b73fa160ba0f423973fa10f093c7b7d087849eddbe843c24f217421e1ace127aadd74)]),(32,[(148,0x2223e88cee4742390bfa11d05fd0cd6154f84738df422b3e8cd610cf847688cef49e866b0b2f5d3d0cd68d7a17abf0a39e746717867d3e1984f8d8f23c3e4d7bd6102bf0895fc2c57f0915fc2857f09a7c2797e12c3f8511f82d74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_21 : LevelN true corec_T 5 c_d5_21.flatten :=
  c_step5 (c_hints [(128,0xb258b98154400e90031b21e5dc6cb39b8face29f26fecc327b6e37bb96939a4fa93bd980c40629f1bb33b8c92741d5e133a8aafa29d5c770e75ad6a165ae79b41d3bab5ad53cf744cd04bac2722ea813d59175aad22f83ce820082eb2da52db12da52efad12802ad588f62ec3772e99ce116607)]) (by decide +kernel)
def c_d5_22 : List (List (List Nat)) := c_fragments [(32,[(145,0x1121bf27421e22fe84d3e138f843da233bf1bd08ec2fe866b30bd0cd2f093e343c90dd612738c7433584b223b7dd0aa7d42f42567e138f84bef8411f85c1f8433e1037c2c8fc4593a721bb90273b466b08d5e88c1791d74)]),(32,[(164,0x3d73849ed11ab9da10f0d648b204e7093c437a22d1d1111e6ba145e736d08e92fe847097f421ee2fe85bbd1767443da23560ee847317f421ea2fe8511f843c219f0d742251fa234afd11ce4f428bcea57d087a61f42dde8bb3a21ed11abc9d74)]),(32,[(140,0x407926723d73b447a9fa2275ead0d647da3a2295f4eb22c229e887849ed11ab82e84b221e8eeeb0867459657a21e10cf86b24c79c25af849e11d0d647da3a2295f458453d10f06ee74ed74)]),(32,[(154,0xd6455fd11aaffa33408fe89a7e57f46b2cafe89c3f95fa2255ff46b395ff4452bfe89a78affa2215ff447cbfe8cd747e88b97fd12ce098788bf21ad1ea7a11d65fd0d689d74238cbfa11da5fd07b4bc30791ab93e1f474454bfe88788b274e4377204e44f73aad74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_22 : LevelN true corec_T 5 c_d5_22.flatten :=
  c_step5 (c_hints [(99,0x17544e404b9dbcb6787bac7af966bbb8dd7719b983de9aed7967eb635dc7718e73ce46cd0f619b183d7340b88a685b4b6d5756ed2da5b6a82a7b623a893d739ad55739ad5000817dd2ce739cb04f266c13d5499d55c714ebbb80)]) (by decide +kernel)
def c_d5_23 : List (List (List Nat)) := c_fragments [(32,[(144,0x10c7e1707e154f8433e1037c2c8fc23aff843ef85b5ff091df0babe177ba7a24f978eb2258caf4456bfe88cd7fd111affa21e127e2fd10fa1fd10f15fa359957f443c359c24cc3f447abfe8876afd10f3df445abfe89644419f974)]),(32,[(123,0x4b25fb922c9a1e46ae486e4e9c89390ddc813ac2c6ff848dff0b99f850dff09c3f0a45f84eafe17cbf0a11fc269f0b85f856afe1037fc2faff85f5f08d5fc27aff8575ff0a7df0b55fc246f84aafa7974)]),(32,[(134,0x111f7d10db1fd1610f08a3be8b2fc3f443c22077e916446a9fa338bc6c7a1dbf45843c23d5f443ac7f44e1e53e8b087847bdf4432c7f449d0bdfa2c21e2dfa12bc83cf27abe4d87c9d64727c8c1e4a87d27974)]),(32,[(132,0x1f64f87e67c2f6ff84edff0adbfe16abf846dff0d64cae47d92dddebe16b7fc256ff852dff0955fc216ff85cdff10dc75f88b274e3c458c79d12c887e88b37fd11a6ffa224dff44e1f84d3e17d7c29f7c24e52be8b0863ef974)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_23 : LevelN true corec_T 5 c_d5_23.flatten :=
  c_step5 (c_hints [(167,0x1040241221844d50a776aee3e63d8ce264733c2b8a7418d0aebb337b07215d04c15d76d0575f2b8f3e018a0e39e0d60ab147bc0c5343686b30db46d97646b23da66d60f02bb8e955647ba35a06d591ec057546beeb35b99d443fcbaeeaed59d1a709de44e5d2b3f4b9834f233f4b9f4b9cb9f39f52ce8e7dcdbbce5b299db75b75b778957c55e2a9548a56eb1b3e1b3237596bac8f6b664aebbf5976d1566bbb8f2ce5cefe7173)]) (by decide +kernel)
def c_d5_24 : List (List (List Nat)) := c_fragments [(32,[(119,0xff27f7f23f7f25f7f21f7f26f7f22f7f588b274f13e343c90dc93dfc83dfd7785ddff116e1f84ddff09d5fc3591f69ef855dff08bbfe15abf86b23ee03f0b3bfe22e21fc24eff851dff083bfe11abf86b232be673974)]),(32,[(119,0x93911cbf47da18fd1f6aa7d3d9e46b4bc307e57c33bf7c332359195f1786bd0fc45b47e1afa7c35a4f86b217f0d7dcfc437224eeef86b265723ec96ee6ef86b232bc8fb27c3e13e287f9087f9307f9107f9207fa3974)]),(32,[(108,0x74f809f0d64f57c9d6411fe46579183c8964157932b922c9a1e4e1fe42f723572437230ff24ebc9d3912758401f85b5f0a45f84f7c2ff7c22af85c2fc407e267c3d71e8939f974)]),(32,[(162,0x335b446761684776bcb6a3ed1c94fa887a219d16114f69ba8d68e91fea23aad0cd60be97a8923c686b4bc338bc773d65e87b4b89f46697849f1a1e486eaf7a2b67e8aebd4e5116b2c76f475912d65a688b5965687da46fa2cba8fd124bf4d0f24375bbd22c7974)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_24 : LevelN true corec_T 5 c_d5_24.flatten :=
  c_step5 (c_hints [(192,0x39ecae93f56bc4571f59916739ce73910de1cf9ce739ce6e0f71e1af98e770d9586ee3ff5eef99b76eaab5aaad6a96b68fbcdc6bbbb8dd77aabb8cb367078a6dbbaa133abd9f9567ae173e173ae173b8f976253cccf58e7514e8f77488ba2aaad6aab59adc3eeb7774d0ba2aaad6aaaab5ad6aaaab5aa1ad83eea8880037563acc001757100200054000521144909122999d5db9c8ead81727f9c88a209a561),(11,0x29b03a0ce7309d5cf2ae6766e7b)]) (by decide +kernel)
def c_d5_25 : List (List (List Nat)) := c_fragments [(32,[(157,0x803d3c843c24f79f97515d7d15eca15d7253a16ef443d19aa9f46b23ec8eeeb0a27c2ef0b778433a2295f4668a7d16114f45978664af211d568474d742c238c7423b7dd08ea17a11d23a11da4f42cb3a22b38596f4)]),(32,[(179,0x473e7e1c10f4433a2c229e5511da3c9705b5c68eb5e3e9d6803d3ca2e67e178e3d178f8401e9ef3511d2387ba887a219deeea21ed77511d23e53ea21e8d647da3a2295f458453c84755a19ac16c5d44768ff5144e77d3d44755f13ea2ece51fea75a1e9d693de5f4)]),(32,[(192,0x2af4766bd447643ea23a55e9af508b4779e3de0911f285fb253a17ecacf945539d1129f44567c8474efceb6087849e42eba3845e22d1c8474efcd46b3aadd547057b2ae56b5e1168e423a77e7db0474efce35f04748eb277825a39435f04748eb54f82356bb2f821e50bbc12d0f44b585fee9e5e1c),(18,0x11d81ea2253e88acf916f5)]),(32,[(165,0x22fbcec9d44b474abd44b4d3e8969c7c8473de7616a45acb284b43d1ad2f0ce2f02af25fbac28e7e13fb9d12d617fba7907b467688b39b68474abd08cec2fcd443d10ce8b08a790ba8fb470d3ea21e8d786b23ed1d114afa2c229e423aaeadd4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_25 : LevelN true corec_T 5 c_d5_25.flatten :=
  c_step5 (c_hints [(192,0x9a11cdf66cf5700734d995b02fc53efef8b6ef3429cd62db14e9a2da5ff7bfb09a0f3e46e3f73f75551742c9c97efb34d0b367ddacfbcf5ebef5f65a09c9f685bd8d1175ee2dd2dde87dee2c3ce1f6b8be22fbdd8aeef628b3bded4fbd3e6ef7dd88bdbdf745cf5ad6b5aa02fbadbb5189faf7bbbb56ddadb6d6b5b4c9e79b65ce6dce6b2f64538bb73d73ce739ce739ce47725ce6dce4c5617b1c594ed9b73db0ee792e736e7390bde5cd776697b195fc1d6a71eda5eca13a2b00dc7af276bdb88d97ce9b7ddbce739f730f1b1d),(97,0x1966aa86e00f307aa79fead5e7a801fc0e1edd227fdefef39a8da4aea0eb13afce4676f3d14f7fb895f92ea0fd1b283844fd072b3c05ccb70f3beafa0e5eb0a720f5ad4be7a85d6b5dd4f36ddad583e74f3bd5a41cdffd9cacd34ff603bce895ce5de759b34d0a07e03d01d80e16b203b2acd279cd)]) (by decide +kernel)
def c_d5_26 : List (List (List Nat)) := c_fragments [(11,[(66,0x455c686b4bfde8969fdf44b59af9425afde896bfdd3435a59cf7425a20cf445a29afe51223e74ed44b47393d4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l5_26 : LevelN true corec_T 5 c_d5_26.flatten :=
  c_step5 (c_hints [(12,0x342ebdddc552222)]) (by decide +kernel)
def c_d5 : List (List Nat) := (c_d5_0.flatten ++ (c_d5_1.flatten ++ (c_d5_2.flatten ++ (c_d5_3.flatten ++ (c_d5_4.flatten ++ (c_d5_5.flatten ++ (c_d5_6.flatten ++ (c_d5_7.flatten ++ (c_d5_8.flatten ++ (c_d5_9.flatten ++ (c_d5_10.flatten ++ (c_d5_11.flatten ++ (c_d5_12.flatten ++ (c_d5_13.flatten ++ (c_d5_14.flatten ++ (c_d5_15.flatten ++ (c_d5_16.flatten ++ (c_d5_17.flatten ++ (c_d5_18.flatten ++ (c_d5_19.flatten ++ (c_d5_20.flatten ++ (c_d5_21.flatten ++ (c_d5_22.flatten ++ (c_d5_23.flatten ++ (c_d5_24.flatten ++ (c_d5_25.flatten ++ c_d5_26.flatten))))))))))))))))))))))))))
theorem c_l5 : LevelN true corec_T 5 c_d5 := (LevelN_append c_l5_0 (LevelN_append c_l5_1 (LevelN_append c_l5_2 (LevelN_append c_l5_3 (LevelN_append c_l5_4 (LevelN_append c_l5_5 (LevelN_append c_l5_6 (LevelN_append c_l5_7 (LevelN_append c_l5_8 (LevelN_append c_l5_9 (LevelN_append c_l5_10 (LevelN_append c_l5_11 (LevelN_append c_l5_12 (LevelN_append c_l5_13 (LevelN_append c_l5_14 (LevelN_append c_l5_15 (LevelN_append c_l5_16 (LevelN_append c_l5_17 (LevelN_append c_l5_18 (LevelN_append c_l5_19 (LevelN_append c_l5_20 (LevelN_append c_l5_21 (LevelN_append c_l5_22 (LevelN_append c_l5_23 (LevelN_append c_l5_24 (LevelN_append c_l5_25 c_l5_26))))))))))))))))))))))))))
def c_x5 : FindBank := (.branch 1664 (.branch 768 (.branch 384 (.branch 128 (.split 32 c_d5_0) (.branch 128 (.split 32 c_d5_1) (.split 32 c_d5_2))) (.branch 128 (.split 32 c_d5_3) (.branch 128 (.split 32 c_d5_4) (.split 32 c_d5_5)))) (.branch 384 (.branch 128 (.split 32 c_d5_6) (.branch 128 (.split 32 c_d5_7) (.split 32 c_d5_8))) (.branch 256 (.branch 128 (.split 32 c_d5_9) (.split 32 c_d5_10)) (.branch 128 (.split 32 c_d5_11) (.split 32 c_d5_12))))) (.branch 896 (.branch 384 (.branch 128 (.split 32 c_d5_13) (.branch 128 (.split 32 c_d5_14) (.split 32 c_d5_15))) (.branch 256 (.branch 128 (.split 32 c_d5_16) (.split 32 c_d5_17)) (.branch 128 (.split 32 c_d5_18) (.split 32 c_d5_19)))) (.branch 384 (.branch 128 (.split 32 c_d5_20) (.branch 128 (.split 32 c_d5_21) (.split 32 c_d5_22))) (.branch 256 (.branch 128 (.split 32 c_d5_23) (.split 32 c_d5_24)) (.branch 128 (.split 32 c_d5_25) (.split 11 c_d5_26))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq5 : c_x5.entries = c_d5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n5 : 3339 = c_d5.length := by decide +kernel
theorem c_step6 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 5 202 202 3339 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x5 xs hs = true) : LevelN true corec_T 6 xs :=
  levelStep_fast (nl := 3339) (nx := c_x5) (next := c_x5) hs corec_cfg (c_eq5.symm ▸ c_l5) (c_eq5.symm ▸ c_n5) rfl h
def c_d6_0 : List (List (List Nat)) := c_fragments [(32,[(192,0x36a1cbb03a886444893d846ad7407511cbbd9d4472eae3d4472eb67511cbac6ea2397671ea2397771e38f0472ea88e5d137cbbc11d56baa23974f3a88e5d9b709bc11d57a33444705aa11ca65d08e5aae8472f6f54472897511cba03a88e5decfdd7823974079a7c),(45,0x2397736a2397503d4472e817511cba9b5115d9b75115d73)]),(32,[(192,0x32ea88e5dc47ff6f8239754472e98bdf6f821e1ac6758c4b188e127b44708eabd11d23e8cd60bd11de7a23bcbe88eb87d508e5ce7a11ca65d08e5d1d08e5eda11cbc3a11cb62fd511cba5cf511cba79d4472e8ed4472eb9a88e5d61d4472e897511cbb438e3c),(18,0x6b47688e0b5d2bbc11)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_0 : LevelN true corec_T 6 c_d6_0.flatten :=
  c_step6 (c_hints [(192,0x4bde2b6c310c621eafb3a4d840618f0774e0ccecc20441fa7d490b0330b30ba138751e9a99b92f49688391f4fa974d0cc137ec621e8d16874eb554f5ff9941a0050422029690651847127c7f556df9f4135537bf29cf7bc7fc97f613fb77f6d7fa0b24bd5eff367fa69d6bf84bf201fdf607ab7d56fbadf0a0d2bd7f831b276d7f03108b45556aa874ff69faaa613ce3aaad13f074da751e797bc7e80f298c1a4faa778c310888ad3a47dd3ef2f6fd01e53),(192,0x55415fe94bfab8f692fcee085e734e9d698e99fe894188279b7e36f86341b7fd6fd0626b7e836c42ca17b1784df39be7b31786218c428c770bcc2f60be0af84a40be823f9f4282f7a3f65fafe99e840881c8e10524209e9593d22384401308e18844a353a8fc6868fd5f4cf431884318238a103e3aba8f6a86f7d535eff3dfabbc17dd8eb8e9f474fb5d5d547b5538bf539afab6b34dabebabbb12f7dd5c09fb99573defce72bd3aae),(144,0x2a161345f837ff63bf83ff8ec25f82c7bec0eabaaab821a0c6210880b5c555d555d400aa0c6210883abac0f8555d42aa52fa0dbf51b7e902fa60beab39b2f0c6210e3863c7a61107b1c255751ed575063108441dddd8cffb217d7a66efe5a61efe60b80bd416857eb4eabaaa8757adf)]) (by decide +kernel)
def c_d6_1 : List (List (List Nat)) := c_fragments [(32,[(192,0xb2ce10c893212bd845b6ba84728ed08aec57422ba1b41cbb8380ea239764de71e1168e5debbc32ba3977c7f821872ec0e837821e10ce11114f2ea8b2ce10c893212bcba8457436839770701d4472ec9bee3c11cbbb6ee3fc11cbb78fb1fe08e5d13731fe0d68e5d5a7c),(18,0x22229e5d511ca3b5)]),(32,[(192,0x11cbb83a88ef354239787423b4df459670864433922c62244b5c893212bd84677845b6ba239f3ea11ca3b4239536845762ba115d0da0e5dc1c07511cbb26ea23977b3a88e5d5c7b1b845a397496f0430e5d81c7af0cae311cbaa239740769bc10f08672ece3c),(8,0x8e5de375)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_1 : LevelN true corec_T 6 c_d6_1.flatten :=
  c_step6 (c_hints [(192,0x2daea2eb178faa1b6dadb6db6a53945aa2edadb6f75b456beadb6dccb6db736f6afcbc769c2e116cafee5fa04fecfce7fc29963f809c13a45de5f2f3fe174665eff0aff22d6176c22eb9fbb3feaaeef3f3dfdc2f11674fd1174cfc7bfc136c7f98fc11614c916de7e79ef0b185a7bfe0bd91730bc45948b4fc9f9133fac7f5e7c7bf2e22de3afdf54f774070a609d22d6e70a6e73eece407fb304c29922d6f609bb9aecf8077b3b6117c0be2bd87985ee767403f1996d77d535df2cf5ee33105dbc0bb273599c167e6730a6fd89439d8ef867b19c317ec4a5c0180eb8baba52e6574238c0ed175a161898bf),(192,0x339ce513a8f6ae969c74b0c62108833d74bcf02767b1813f92ee3b8f897c13fcbf6a5db3f59ff609e31fda3fa09e1dfe8cd3dfed168c75a5de812fc966cffaabbd1fe12cc96413f52d897b4bba7e14be67f3dfe94bd47f64b077f185c7bf9a2c22f9a5c12fa9684b2505853f2667e94e72babb6e7aeec6ba797e32faebe2c697d4bc9dcfd5cdc726724b5a5cbec1f7e7b0b3533325892e697b7bcb9cce7f33bdf25e52faaf6973b9edd4cc968a7b93dd4dcc49724b4c8ecfbbb1f8bc25912f3d5559ef1704b4258b9f56bc3b78b025def42efe77925d952e4cd49684a3384ca68618571738b89a2c338c313451728b),(192,0x33c2ba95f35ecae733df02d7f742b6158052b539e4e7d39f20e79fdceef05634f627baaeefccb02b4158c95e1ce87391cf07380f9c7d8ff96e66babbb9ddf38f8bbbcb3e58be5a6efd677ebf51d973cb5e5def54fc72c6ecd975cb1db3375df55016cb3d78d961cbcf1ccef3b105dccfd4bbf3321585d2d19cc7723398ce81742130ba61ad4f7538621110613d8ac2eca6ed270c9c20340ba34272a65a84f5e2fec3bd7a5e99d6b8cbaa67aa38be0bdbdad6f6f7e968cbd33865e6b5cf7084f556bea427eec5ef41979997b7b66bedb5d175ae73c74bcc922bfee),(125,0x1397a2b31585d2a0c4202378f6590af25548ea3215172b7959cacdd959b207103f38efd4695e598e03b01fbc7ddda44ad256363079fee7dfdcfedfa9b65f8ac2579bd4fdf540170f3f99e0adccf2cd5f7973db98267fb533f330b30966d73f69ce473efeea960456e2b032bcfbdb5cea73e1ce0f3aeefccc2cc2edef53ecdcdfa034f330b31d2bfbdd3ee4e7439fee78a5859ff2da5677b07d89ce14dee7933)]) (by decide +kernel)
def c_d6_2 : List (List (List Nat)) := c_fragments [(32,[(192,0x5dc1c07511cbb26ed9c10c397607c1bc11caa3ea88e5dece48f817b8c472ea88aed7ba88e5d01efaf07da39766ef04779aa88e5e1d45967443c3344433844453c2257b44708fa239b7a2382d508e5d1d08e551d08e5aae8472f6f54472ea0ea238472e86d8dc),(17,0x22ba1b4239573a0e)]),(32,[(192,0x1cbb03a88ef354238b7a2a9c8cc6224453ec1cdbc2c16ba23ab7a8472b9a0e5dce8472d0e8472a6d072ea0e859743783a8bf67688ef3542397874238b7a2cb384567c21911224c84af6119dae88eadea11ca3b42395cd08e5a1d08e54d80ed9c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_2 : LevelN true corec_T 6 c_d6_2.flatten :=
  c_step6 (c_hints [(192,0x10afdc57ccfda7fe45748fd857d6fe96fe82b585aebf2f7f4958b2de8ee66666ba0850b63957f5079e15e6b9612b6e7eccffaab9adfe75ff72fc57bcbb95bd3f115db3f5eff515f23f247f42bab7f8b7f815cc2c75fe7bfc4af997747fe5f8aeccf255a714fc8d9fb23f2b7fed7f1676679ce59a174aaacfe6328aaffeaff70f32dfd36e7def553a328e85d237becc721cc717d81ecac2ee4df49bf537c2034acac2e986437ea18986fcbc85d2debe188444bf899585de76be1884440f2cbcca963284eff659998eb72f39ac38e910e8e90e8e8e8e8e9110ee4aa2368e810),(192,0x57bb3578bd6739ccca9af935f9ccdafb739ce6f720a30c4e30c42223b1579c40affbbaacfbbb80ea3da2558ec55863108441ddddd0abeeee22eedb3f91565b1a53b18ea20ef42af8957567dc09eb9a15982ac25e924bf947f816ff0ffedcbf959ab2b4e59a6ccac0b0c00e1850fe68084001cba959a6d8632be95a59b8652b97ffd8f257b1ec6797d740579c8f2e2cf23b9ce739f95dee6d5fe72459c96739cc72f8573cbc15972c2567cb795f2bf),(192,0xbb9eb089c26ff70077ea424327af31fbcea802d1e7ccc7ac1b9c1ee00e06d9abaebd76e67a09801d4cf8f42cf6ccecc21b9e3f4068101d9cbacbd6273f053ffdc99f7799e73e6bbeeb18ccf7c0b7fdf3bac0c03ddfec0375dbac240f707b01a4244bad5d693bbe71f174323af1d6133b77811bad636b419b184cf9b1aaf2d656b156bf59d906aac7590172e75ec1d6dd5d45eadb55651e7a9cde7620b799d77b6cc218ef8467f1da040cabe55d732ab15bdeae9af825d339cd739cd84fcab155e739),(192,0x35aface73999e35ec6bf395b5f6e739cdea626265a9c7aa0466a47a4c27817105d234848a8f532183882e014608a87c7843d3042aa4751a040eab6b302bbf3f02e03755bc7605ea1ab6b83f1002fff3a05fd5612ee3efce307a8d2122d56d0ebc8af679b20a86adaa9ab666cd5d38eccd5a15ed56b3afaaf49b46ad11933da4d0538ed5156ab05acaa54f20f5aabadaadcd7decbaf1c3e7af34c6d1a375610dc86e8368119a2077ea02f5d7ac301fbc74),(18,0x19ce6b9ce7b575ab6d5e512bdd9a)]) (by decide +kernel)
def c_d6_3 : List (List (List Nat)) := c_fragments [(32,[(192,0xa238b7a2cbcba23ab7a8472b9a11cb43a165d21d07511c2397636a23976fef511c2253e11cbb79d4472e9fdea23bcd508e2de87b470cd111d8442d744756f508e11cae68472d0e8472a6d08ae90e1b511cba937a88e55b7511c16ab9d4472ec0ed9c),(23,0x8e0b5337511cba74f511cbb44f)]),(32,[(192,0xb5a2ea2395add459674668e112bda239b7a2382d5cd4472e5ba8cd1ca25d444a7c22b3ed11d3bd11c16a84756f73a88e5d17d4472e97519a22a9ce1129f0895ed11cdbd11c16a84756e87519a3b44705aa6d4472efe3d45fb3b44779aa115e5d423977390ed9c),(20,0x11c175bd519a394f3a88e)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_3 : LevelN true corec_T 6 c_d6_3.flatten :=
  c_step6 (c_hints [(192,0x109bd0e151d083ab075737ee6fa1c2b06b4a9a11b72e231d481d1d88f30e293703b83a5e3c46f5e1b36e333205846f5c3a830762368e8701d03a49e3f86f5c3a903a3ad1a61c126e2d563663a3a3a3b9ca21f477b87475dd74f98ee60ef70ee6a832dd7c1d9c8e841263ab503b5a8ecd99557cc2d71dcae1d403a3a987cc3f14b57d59a6b356ac89913d4044fd5d49c74d40d7a1bc8d916aeb575c9d984bdea89af425d020),(192,0x1606d023370f7a2622f7f1af776cd0f7fddfa816787dd4b5a7dacf771d4b5de438579041d3ba936241a3bcc77d0e090b1a932d5f9acecf879700b11dc677482f4efe6bab09eddb70f564b2631ad9cb6fcc0b36dda776666d35b56a52a9accd73abeb36d35956a46dbd5b7b84e586dcb66b965b31e6feeb33e3599ac4d726bdb34115bf7599eb6f06df2371c07475070e926f49bd3aac8d786b1d1d1d1d6358ed1ac7723ab1df8dc74875e37238de6371d1dc4dff378e8e8e8ef26fee1d1d1d635e4749e37d8dd137ca1ac7420b8dfb875637),(192,0x40518a4a915ed668d86bbb5ac4e9d1b789d48ee278bad39d77139f1f067d9d60eb4389f09819f0d5986d262738dd89feab72694809df5d3ad293762735290a4700f8f48313d2112b900d350644b1e9002066ae72b6b44ae4034d60000065ad79441c71a673d64d0d79ca64151ea4c4d79be5e96aa6486a4f2c1389e13ca0c1d47c93ca53900d3520a8f032948963d20be6feb0d56bf59fac0c4e907df421572f7d1ee42a2b91b),(142,0x25e6ffcdf38bc22df103415422bc9c360a3789ab666ad52c056a8869a88cebe75d3ad20eb175e73e6b275e47739ce739c8f3c17f39ce7b39ce72167db9cc1b3f09c20ef33d89d726bcfbccd6a818de19ee67b320bdb33f076c3610305f333f2356c96000ad41d736b7b59a935281c4f150067c419f0627a404a40)]) (by decide +kernel)
def c_d6_4 : List (List (List Nat)) := c_fragments [(32,[(162,0x358c7d8c77744513917645bb2219c2295f08f87e19a29f0888a785964664af688eabd11c70fe88e9afa22238c7d11dbefa23a85fa23a47d11da4fd1659c22b3e19a223b08cec2f44776bd50cd1c2257b44736eb7ad9c)]),(32,[(181,0x91b9d17ec94fa2fd959f217ece9da11c35d08ec9d0bf6708e7be0b433187b4459645539c2253e1159f688e9de88e0bf3423916f423b8ba0e90f423ac75517eceada8cd1c2257b44736f4470596d0aebe15ece8aeb929f45bbc21e19aa9f0cd1cbad9c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_4 : LevelN true corec_T 6 c_d6_4.flatten :=
  c_step6 (c_hints [(192,0x33c7137e16b2f98c7832a905f1bf6b5a0c47fdc3898437f637e10662df6f9b43ad0710aea3841bfd1bfcb3365b39cd7256ce733259a901bf8ebfe7246fedce59b350859a910a8fd7fc37e12c1f922df437fe1b08460fc80b1c42df837e7661101ff63df1c1f5fc0df8097f7c01f90163805bffafe6cf23f7f324ff37d7e3a198e07cdfbd7eb662f7f89c1fa699ebf08cc7c202c717d8181803cdfdd7e3a1058e717ce5e9090904b7d96fa0dc27c8466b9309967fa5be548c5be5),(192,0x103b1d51ff19bfe5bfdb340810124bf947f9a6fe96fd055020537f8b7ec83850ea937f0b7eccc88d9ae7392b67aab39ccc89bfaebfe73e6fedce598266bc28755678dfdcdfe7dd612b518c50eaae637fb37ec10810c0a3fca37f337e0233582152dfb26c46b00512dfd37ea6b4f5eeedac3d7ba7aba8df5ad1d796b10deb1c3d64567bdfe5c8fc91fbbafbba3d7e6646ff3afe6ebd85a9bfaf7fcf5ab2f77753d6dbab68d8426d34a7e44086191ff61bfc9bfad5b9accd75275eb3fe8b3),(192,0x242469bf2b7ffdb35e42334a1364e63486f9f4613bafef5fce5e10df8bee739cddaf39ce739d8de54377b9ce664b26afc856fdcdfce66dfdb9ce739666cb6739ae4ad9ce664b352f37fbd7fce46dfdb9cb30ee73b1bc91abfe5bfd6fd999b2d9ae7392b67aab39cccb9bf9ebfe72d6fedce599b57eeb555ebaea76bbb3ad6a36bc7595ae437ec7bb3a9ffaa955d23fee0b3b37fdd7fb75b19d5bf6f7f089f5975a800132df2b7e810202afea0d020),(192,0x8d0387f627dab2a106e036684691fc7cac89d52a119a81fe8d6a1bfd581ad0233643fc07f440da44e6846e1887f00fe01b4ff59a118ff7f84df5716b408cdd0ff7d44a9a6ffacdc71f1c734dc71c0010487f0043fa0012682960d701b66ad510d3404400da44ffeb40dfbcd39ae6fd6cccccccc6a4d49a9352cccccc000000c0000006abce4fd6cd5c817cbd269a8890000025c98095f59a6a4107f485cbc0c0fe909),(102,0x19ab502a513e7354a21a6a400000031af63602e5ea4d3a27af86da27c0ff513a446fe3fe13ad59804434d44eea89da2788df44ebeb4e6b5cb3220196f59a6ce8e00000644c7f22615e9c1b63423fea306cd)]) (by decide +kernel)
def c_d6_5 : List (List (List Nat)) := c_fragments [(32,[(192,0x2397689ea238472ec6d4472a11cba39d4472ecf3d4430e5d81d4472ec9bf670430e5d81e7af009d1cbb13fc2ddd1cba13fc275e311cbaa239740765bc1f68e5d07bc10f08670888a79754472e8ed4472ec9bae3c11cc5d43dafde134f8488fe138f85f5f133e12fb9cad9c),(9,0x239742dd4)]),(32,[(192,0xabd11d3bd11d35f44764fa22238c7d11d23aea88e5d3cea239755dd4472e8ed4472e84bd4472a11cbbf9d4472eb23ea23975cba88e5dc77511ca8472ea5ba88e5da47d439770ba88e5d0aea2397579ea2397745ea239774ba872ea97511cbbf8f511cba66fd9c),(28,0x8a57c2253e11114f08f2bf688e)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_5 : LevelN true corec_T 6 c_d6_5.flatten :=
  c_step6 (c_hints [(192,0x126a4d4a223c4e6d4d389cdb89cdd89cd35269a8b1b446602a91bab86cd36b113b0000011005d5c46cd3502015f8fe083fa400cd5a80895b0d9a6d67d75150077000015019aacc89508dd4c369634d44e8dd5627aefad2cccccccd9ae7436cccccc6d4d1f59b937bd6c000000000000d966cd6a88067269a89d9ce73d9ce729),(192,0x118862174dc66eb5acd86b6f562f1bc75abc6f1fa6c33719b2cdd6db6bdc99ba7c5eb337cf1e63c75ae5d163abf36db50d626ec6189a52e5a4f2ffbadb6db421ea3dab4d84a50c6210882deb4ddbc0996269bcc9c31b4b25fbc6d93714e29e2bf8c9e99fe4ff9a4e88fd527d8be527dcbf68ba2be2cb78f12764d933feaae649f137493ea6fe9fea4fecfcfbff93708fc936b178a4eb97cd16457f996493ea6c136460b7eff2767e997eb2fae84aa6decc203271dc42030b66ad999999992d75a9c6d92cccc6a4d),(192,0x118b2b143122904a142710ce8012828620a10a221a0942cccc56a94b05bc2d916cbb9b62954a4cc50c5965965e2826c0b645b2a16c9b710978a09b284a165cd964eccc6b54a59cdb2932a13634aa522e73f1b660319432932a1368840c65010a1b9b71080940e4ed9bad55b618dbd58862178de3ad5e378e7275c9db37b93d631af7766ebad7d0e6f9e3cc78eb5cfa2e757e6d8e4722f18b6c9b61),(192,0x3c684d099a6f5573c798f1d6a0716297c213427108c8f2300250188094143105085084d8ea78847860250c153bc6ccc6b54a578d9be65426c696a5e2e63c6cc38994337cca84da211c4ca021436d4e18809454a5529ca84da318b3354a544db300c69e6cf2748625a67c8250b558312290521884a1c84ab61897290a4314e29d4a512d970a7668b45888b09b66),(192,0x4588254c2dbd4fba15ba6dee814fad3b96f6b6a5bd29cd8f4db234ddf7f9423fee7b3dddd1cbf98b62beacb7a9daf27369c312ed3feff220942d2db486241285aa716dad6e21ea4d9436862132d943940e1c4250da19ad863c5ff92872178d9aaa766b58af1d4ac55396ab6d69731e32a9499b298b2e5aaa76a94312a9488250b64ecadb0c4a5284a142710e0c00a421330e2116180a42138857400a46938840522a69b5ad5e3),(12,0xb6d831209429fcdbc61)]) (by decide +kernel)
def c_d6_6 : List (List (List Nat)) := c_fragments [(32,[(156,0x11da23b8baea88e5d01d4472e89bef5e093a397727f824e311da23ac75d511cba03bf5e1d3a397527f82bd9d16ef08786b24590272358ccae322c63ec65bb8c7771813a2289c8bb2269c89c724ce45bb22e47c88645539cbbd9c)]),(32,[(192,0x11de7a23bcbaa11cba3a11caa3a11cbc3ea88e5d1da88e5da2ea2397587511cbbb9d4472ee6d4472ed97511cba9b510f6116dae80f26e0cc8cc61ed11659da1cdbd11c16baa2395cd4472e90ea1cba83a88e5d0da88e5dc1d4430e5d01c4dc11cba26e53fc),(22,0x11cba03ff5e0878eb18968ed)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_6 : LevelN true corec_T 6 c_d6_6.flatten :=
  c_step6 (c_hints [(192,0x235ad749dd6d09a13023115415ffe93d6a044295b86dc4310c42031110836e8a70188161936e21886212c97f1080c444310c4310d40621a1a7884a1a096999a316a94af194ca76b4b55c5cc78d9b258b2e621aa43412d443578ca1a0f545a2d1a94a75b662a13636a8a29b660031a94a1a096ab83128682f1f64f3538635a94341eaae0c4a941),(192,0x5b6f39ce4893a7af3fface9c8a50a204220ce7301fe81fe56cbb6cba7cf75ce50522d20de366069d9ad62bc752b7d4e5f29dad2e63c6552933644ccb96666b5aa52bc656adb5a5aae2e63c6cd9ec5973b93cd4f14e29d62b7adbad6be5bfadaaafab6453b94e1c7d6da4ffd5566d11ff77d9d6b397db17c57f596f9bc69f2b718e54ff93fb4e253c54fa5bb29e2518911257faa6f18f0dbac5885f79b469cc38c71b6f9398661bd6ecb661a1330d0981188705c2ffc57fca6cc306d81ad9862b1),(192,0xa1d8471019d09cf7e727a72e5f6cfa73e5e529f2f21bf6ca43c1970765896254422914a5294fb6ddbdedce996211d16476da3ae2d170611c48b51a52114079f3419e47611c4b8034c45d6edaf6f3e60301e7cd77bb6baba3db9d311de0cf3db2973e71880d13b8b985cf980d31310a45a8f0611c68a58ede76edb4893b7517ff5dd3914a1ae9c0003084416db11fe91fe56d0e2dd38f4e5ae9c076f0dce501a14a501da52bf87611c70a54832973313fe17fe6db),(192,0x25cf30bf7642fb23840490c3384ee48fbbe27a11c3108846a6ead1fd1df011c17c1f05afb7bdd6895cf77dcca59d321d9f6d076838c4be65f341a0cbe68983073c1e0d091088a522f9a0cb108d065f34a422a41ae96211a40ed31174b99de9ca7d3af6e211a00effa72e6176cab33b79290ceba5de5e52ef2f2c62570dfa7442b865ec2e16db4a541d9587611c474c8b0cca5037ed839f76dfa7dedff4e934df79fbcd29f79df4ffdb444a1344eeccf79801278b8d3efb65),(65,0x1133e4cf5cf2ed477365fd8cfc27ffbbbb5ffbbdff818fd257fbac7618c426c70c4220763eb1c2131f93fd108310a6737d47713b29beb17e6dfa19dc67c63eea6df48bc22fecbf747)]) (by decide +kernel)
def c_d6_7 : List (List (List Nat)) := c_fragments [(32,[(192,0x861cbbb6ea21872ede3d443064eb1896760b6f0779e0ef2eba1cbc3ea0e5d1da0e5da2e8397773a0e5db2e83975368cba83a11174378380e08ed11c0eebaa239776dd4472e80ea37823b4470d75d511cbb78f511cba03c0de0138c47688ec9d754472eae7febc)]),(32,[(192,0x43d847cf08f975d115e1f508ae8ed08aeb9a115da1d08ae817422ba9b0da887843cba56ea239756dd4472ef73ea2397549ea239508e5d1cea22449e5d227a88e5dce7d44b472a10c8138c432672449e5d5cea21911cbb137a88e5d9e7a8860c8339760701c),(5,0x3344)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_7 : LevelN true corec_T 6 c_d6_7.flatten :=
  c_step6 (c_hints [(192,0x1dccdd5e159fbbb820fecb622262cc2c058cef67780beeeeeeeeeeeeeeeeeeec05f19acef01733bbc5ccce6cb6eeeeeceecee296b5b6d22e9d8421699c8a50c6210882db7afa56294b6cc2f5ce9df4ce5b79fa58d6b6194ec8b27600a99cab50c6210880a6729df297fd5ab5b0f217ae64eea764fbea7dd52b5ae6569fd6b5ad73922899d1112672ad431884220ce7a76ac48a87),(192,0x64c2f5c8c4075ab71730bcbbab95f54b394b18a53918c72b5cc85eb888bb5ab75732a4b3d532eeb54a513111319aad5a975579aaddc173f777777757a0f893812d7e7ea3de3db9df139e39bf7923b4e77df3b4738f3e205ef599b9999bbaadd99b3be3df5ab3bb66675f9c397f1ccef35cd4417f33d6b5b4677c8bbd99f8db7df3e79999bbbb9b99a54e54fd4fd4dbba8f78f6b80bc73ad75568e756e),(192,0xf19d937d3726af4127ed3674a1cc57a8e666cb77164ecc2bb6c91774fafe95d93367af34df8d818d79702bb62215c0c6318083186bde22e5c772e1150e3af777b2e5f3976e5f90f267287f336e8e5e812a1e9bd97a8715d9f7373ae9564ce62bd30a01a3cca865354388f3a03af7173d721e267943d69b3ecf790e62bb6721e950ec8fbea194d81ef56b5af77739d4f6a7bdd5eeaf7756b46bce1798bbc6eb57e04ebabe397dd5cad5bbbbab8a5),(104,0x76676366536766776157756cedbb75af166f8edb72cab3b2cccf3eb8ef16f33bcf5c7470fcebbeaf63ae3b51dee173eaf70ed7bad77d5ea946775e1d2f39d6b5ad6b5ad4f6bbb46b972e70f5f5d9e9e9ed7bb957756c7da26faa)]) (by decide +kernel)
def c_d6_8 : List (List (List Nat)) := c_fragments [(32,[(192,0xcba4eea21e5dde7a886449e5d02ea239779dd459670864499095e5d42395cd36a1cbaa5d44575cdd4668aecdba887849ae88af0fa845747715d4472e99ba88e5d0b7511cba04f511cba76ea2cbc21912797507511c24d7636a335843c758c4b188e126ba1b01c),(3,0x43)]),(32,[(192,0x576bdd4472eb5ba8968ed11de6a8472f0e8432459224f6116daea11ca3b7350e5d41cbae785d4472ed6dea21912797773a88e5d99bd443cbaf8f510f6116daeb3ba88aee8bd4472ee97510c893d845b6ba84728ee87511cbaa0fa886449e5db2ea2397641f01c),(23,0x23977edd443d845b6bb0eea2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_8 : LevelN true corec_T 6 c_d6_8.flatten :=
  c_step6 (c_hints [(192,0x2bdd5dddedc797ddc7b5ead4bbabddbbd5dcdccccdcdd99cdc45dd387ef5d9396e52826c70e84be2deccd9bbb8377ddddbbdddd387ef5dd96f70b0edf493a16e413b16fdcbeddeeec6cc66ee6ae617717ae666c4dcd995ceaf7572b5ceeeecf5eb975e9c3f7aef1cfaac8e7d5c1daf5dbbbabcddcd99985d521d1d62226cceceeeeddeeeeeaefae493c12e7d7dd222e),(192,0x1e07e48f67a047e259f2eff72e9d10fac2f0f7d047625ef2cff776dc21f985e58e7e703edb6087d376fdc103e40f40260feecc66ccc22e3d2667bdf09ba2593eedd9999ab3d47f75759f33af7e359ea37bd6d67eabdca5e49e2f7225a5eebcbcc3df736acaad6b51fdd6b5ad6bddddc7bcf2c6f7adacfbbddd773f77777777564f7649f09627bf5efc6b3deec4f74bdc777c7bc5ee55bbce8194dd7783737e80f977aaee1c30982e77567ee57277aa7ef04e77568f3ca84ef5594f856b5ad6bdd5),(192,0x39b319999367a8c9f5cd9d982cfa26c06cdee49e00cc33e467d80264f38fcf748cf853c79eb867c136ce123d71e95b39eb49fa93f9c7f059891d4cdb673d2e255891f98df62aceb8fee6ce5b333922e8d9c80600336731f447647ddcbefbc8fb13f50b3a23a99decfb7b3d4a3dc8f313fbbe67cc7c99b29ecdcf128f0d9723fc8f40bb8747ee8fb0776e8fd4e8f826d96f521f1fdd9ef11f623e247fbece90f04df673d2eb4dd21fc87b5b9f830f961fafd9c21e09d1ceb7b3df43f987f75ecc10f0a6d8fdcc21f443fb1df2c168f79d5),(127,0x29f75bbc7e80decffb3c439e13846ce7a09d3ce5d74bea3f35bef7e651dcddcd99dc5ddb67f36ce5b1a53b18ea20ef32223736559fd67b0c608867c99e13bb7207bd3e28eba7a6866a0e03d69eda7845dcd9d5f7c5a7851db4faa99f59e166c282f8013673bd9ee69f5a7eec99d59fe66da7b5d2d3c32eef334f0a3a2e8)]) (by decide +kernel)
def c_d6_9 : List (List (List Nat)) := c_fragments [(32,[(192,0x2384758fa1d1efa2cb3843224c84af7975422b2f7a0e5b97a1659c2191264257b08b6d78742397b6fd511cba5cf511cba79d4472f9ba88e5d1bbd44b472a1659c21911224c84af6116dae8ed4472e84bd443224f2ed17511cbadb7a88e5d72ea21e5dfb701c),(1,0x0)]),(32,[(161,0x3ac62592bda33188e11d57a23847417d11c23847d11c23a77a2335f443c22229e10c893cdbd11c0efa2386be88ec9f443223a47d19a221ec22db0bd1659c2191264257bcf44737be87213f4477175d01c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_9 : LevelN true corec_T 6 c_d6_9.flatten :=
  c_step6 (c_hints [(192,0x2609ac5e48b0a76dc5fdcd6dad996da45cfb39462d18c58d379b319af677ddb337c6887b3945f917e47e6117bd1d6979668c7b0bee8f34b695fc7e17c45f52b753b0bd3142fd0bd8405e817e92c0e41be7bf9f8303be30b33cece5ce4a6bb3dde72de7d79ebb3ae9de5fef3f767e19ca501c620309482063a92c0ca6807675d1f47773d3b67d73cdcfcdd1c5cf925b99a31ee8ef475d08f47125ff2c22fc9d1c5cf11e655194fe31bba17d542f04db33dd4715bbc7e80c62fa39e08613806ce7a09b3cef67945f68bfca67d470b3),(192,0x67b21fd580ca67a7bd5eaf736026dc7ac5d87ad5cc26c3dd7dd4ba8f7b995cdbdcf18abdba825ff77f3b7f2b9edb1ec98ef77e8cd1ef8f4e337f6dff04ef2b1edf1cf4c7bbbe30b87bedd3f4df5b7fb4bb95daabbed5db7c5f8cbb777deef95174e575af3663371cf5dbbf563db335b18a235ae77fcef9591177438eccec73b672d5aab8e03355ec62e38b8f9ca1df83bf87b23de8ed800d188196cfedf03bec000f9b319998fc701d1cf51dbf543db335b18a52578bc29ec5f48b),(192,0x1dcdce7b1de444737e71880cd36db72dcc7e58ff221e8e3f3b73de5ed9cf95aec6bb61de99ce7a718ffd1ff9ef10266c7b18ece88bb7b7b97ba8fed1fe20b73d1e7667bcce72b5f59c40f9cf23f647e273db998ef00182776c0719ce6491fd23fc081c3eeceecccee2ea96102c973c8575ad6b5ad4f6bba7b504c5cfc15f7776efbefbab52eef1bf89b325d85fdd8dba1fb6ca954f7bbbbbbaad6f6c3f2b46203627df0c3f6445d6),(64,0x17b77ddafded4be6373dde8aef952f2e7fd8d5545dd9d17bc66eef39ea92f7943b026fd26dc96e17f76774a5f9444e617bcb6dcad6db5b1fd63f)]) (by decide +kernel)
def c_d6_10 : List (List (List Nat)) := c_fragments [(32,[(125,0x4d39170bc901e44e3917d724ce44bee453ee4411e448dc8864553910ce440dc8b23ce10c221f8553ff0959fc25af86633ac6258c7d8c445e391007917ec8bfdc8869e10c195e5d01c)]),(32,[(117,0xb2d3d16595e8cc6758c4b1888b99e45e3917cbc8bf63c219f081be1647e1ac91646ae4e9c8139198c6b1995c6458c2f718d5c64ebc674e31271813a2289c8a45e44f722847ce5d01c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_10 : LevelN true corec_T 6 c_d6_10.flatten :=
  c_step6 (c_hints [(192,0x3a4f7dddc45dc7bc099749ef634a7635d445deeece44f7dd9c91771ef0265c27b49be69b69388a5a95f1dde73b1771573b9f053e7b30e3acdfbb7fc673f499f799fb1fe8edeffbb74377dc7bdddddbbdddc7bc09f6eac5e14c29bd9dd1e4cc22ff33e5dcdedd2f2d3f4bfa7741d3cdedd2f0a7e97bd9ecbf99be76fc9671bd9a5ea0bb4bf2775f138decd2f933b4bfccc65fb65faf7fddddbbdebbaf57abdebb3d04f9e795da81f88f4f7babdddc7bddddddddc7bd589bf08bb8bd936747f25f85fc2b),(192,0x18b5fc536012edbb2b9ebfe2b29f57357b9fd51153fa6736ecae0aff869fbd58bb645dd72a4bff5493bca7f58ddcd95a97572eb539d72bc94ba94fea976c733b5eeb95a9252ec53faad19c976d0bbabdd72b521594c29fd528cece6c0bb2bdd72b520d3f7c9fd5439f63026c7ad9c7a4d9c7b9dddd8d9d9ddc7bccccd9afee93e52e22fee2db697badb48bb8f78132294071880cd4a4deeee),(192,0x981e9fc2bf161e6b9a762102bfc373ca9ec625d3ff97f94c2c7b23693cbfc294a1c89d3fb97ec4e385003c19da7e72ff2b5194f02d3faf63767b9d72b0bab1ba2e97acbf2f36656acccdc0b01b5b37ba997f42fb668c529e65da42ea7f5cd52cbea89a9fd63721a5fd2ff9b32b566687d8dee9a5fd73ed992944a5db76570b7fd2977ab9aa997d51553fae6ccad59999b3d7baa97f4cfb6),(192,0x3634a7635d445d859caf65b6d2d6b6da5e4ffa8f681304ca501c620335293733b322f7dc0b308bb5f65cae6537d53654b48bfbaf732ce775ddea6ee40e06603bdfe9f2bf6e7eafbbdd3de4df94d85ddf01c67b3999173ce57426626dee5f7953de51177b8b985b5dbc6239915bdbe9b2bfae7eb7394a62be3101a53cd5ccad6a06608b9ea95fd4dcf5ad6bffa4e0767b9d72b08ab3dcf95ceb089b2fcb3d8ec192457f8bb7ba7b),(181,0xeedb9f77abddddddddddddefbeab4dfc45bc5fa9bd73fa97917f8afbabc2b3f755df7dddddddddddba7bc7aae7c59f61ea5ed8f6ab88f5ce73d04fbeccd8fb37dedf9ef9ecf54cf82cee3d63bb9fdefcf7abdd5ad7b8bbab5d8bc1304fecde8ea668c70b33d17dacbff4be96717dbf565fd574ce47bcfba95e09f4bfb4bd977cfba7df4bfaaa9d962ced7bae735ad73928a7fd47b409d4cf5ad4df34d0c9c552f4af8459eaf75959eae7ad6b61d5ce414ffa8f6813499eb5)]) (by decide +kernel)
def c_d6_11 : List (List (List Nat)) := c_fragments [(32,[(192,0x2eb9a165da1d072ea6d07512ec6d4eb1896b616f35d425d7342cba9b0de0e0cd1cbb88f82382d74d9f066888b5f39754472ea0e62f04705aebbde08e5d5cf6f7822ae72a88e592ea2dae7211daee8473174238b684769ba16ef45963d3ac625acbc289f0923f0bbc2dd95d01c),(10,0x3975cba16)]),(32,[(192,0x33188e5d3cea2397476a2c16bb45d4472eb97511cbad6ea25a3b44779ab9a8cce5d12ea2c16bbb9d4472ee975199cba81ea2c16bb65d466760e6de160b5d42395cd36a23b0736d742dd459748ba8b2e813d45974edd46644b27ec9d6312cec1de783943d743969df507c1c),(16,0x4758ea8472c53f54)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_11 : LevelN true corec_T 6 c_d6_11.flatten :=
  c_step6 (c_hints [(192,0x12199999998b52f3333756bc5bb294b67cccbb9faa3fbaf01ce52dc6c777f8bbddbb2eb56fdd6b5af756b5ad6bdc5afebdfb2ee373c25785fb6af3bec72fccfdb57b33d97fb9f9d98cdcccccdd981fbae66666ef6ef6eb37bef3333df752d7f5efdb6bfa64e34b28bd99999998b52f3333756bd9bb295b77999b73f55bf75efd9ca5449fb677c59ecf6cb666666cc2d4bdd5af66757ab5e),(192,0x281c99b634a763059d00e5b6d2f2cf407b6d4f7f1eff00e8665eff3df901ec672945ffc07de3c6310180cd4437816dcccd6b7735b31c6331917707bfee79c998d4a4dee2e725ee0180fbb3922ee177fd4f3914a038c4061291f33b335ad5a80c06ccd6e3bf477f8f3d79dfd49e709db3669c639a66a21af33bfecb9c965cd1e701e7cf63edde72a6fe4dfffee0ceadfd9bf003f8eca501c62030948b99d7f65ce4acb3c3cf9c8ebfed7ef73819aebf9d7e7fb319ca501c620309),(192,0x1cefa2a953283d3cee9e6c5f39e956e77f53f5362aacee5543f3cceecccccccd1f394a9f3b73333714bddddcc4444444444445c458e75eab36fdef3a39dbcfd56a6df677cef39bcf5226ded576f3f81cde7f65a41fbbbbb888b0fddc5c50eb9636fdc33bf03d620f5e46dfa35122a2b81c8252ecb03a521152771577776bce607ae1016390bcfa072a0329aa1c2eb73337377372ea22e91770a7fe),(192,0x360f4543aad80bac1efe7983f1202f9f03a473f3f7701f9e0cc5548ea3150950dd56f1da57f3564ecd5f3911177317171548a552a9315ceeb2a75d2752a2a783d6aadb63134d294e775d275227f9eb544675ae9344ad6baa54fd4e88baa8a8bd4f3e7f5395366f534f3297d4dbe0eccd5ab8ee3ad5abe7aea95322aaeaaaa222a2a2ab552ef455ad12ef452a75245de8aaa1772aa),(98,0xd99e60e6db6a96747752c9357ab6d72d2042a118041fa5cfc82a86a8bd8aa91d462a12a19aa9abead6b952e4f3b79d0251ef454de73d3ed4ed0cdf53a460d5ffce4176093dabd5cd7325164d3)]) (by decide +kernel)
def c_d6_12 : List (List (List Nat)) := c_fragments [(32,[(169,0x472ea88e5d73827823975f9e08e5de5bc11cba2cf82398ba11c5b4246f843c2a9f0cfac8cd2c893922c635719d38c49d1da23a0be88e11f4474ef4eb1896487c5e4261f9b7a2d23e9d6312d60bd199d839b78582fcf447717d0e90f5dc1c)]),(32,[(191,0x1de7a1cecfaa0e50fbd072a8e8397a7fea872eb4ff50e5da2ea21872eb0ea1cbbb9d4430e5dcda872ed97510c397536a221265d41d439778dd4397573c0e0cc87b4768736f44705aea88e5d21d4397507db706643da3b439b7a2382d754472e90ea1cba83de3c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_12 : LevelN true corec_T 6 c_d6_12.flatten :=
  c_step6 (c_hints [(192,0x513510a2d514db6087883dfcfa4e7e702b40a5ce63102a45f3a41c150b63823fbda92152148b12a8af8e522941502733f9daa56d8eea56873e7f9dfbced52f87f7b52a879ddc1daa5931dd4b295e6ad79ab44febcd5e6227edcccc5c4cccd93b37c1dbbb8f7bbb8f4f7b8fe768397fcdaa0e4cc2a5c707af5a777c8e0eef399dfb6a5695560f4d4cdf3b33333b8eee3b3672d58c40),(192,0x5aa2b39d6aa0bd475d275aa22c631a95731fa18c421105562eeb54401573127618c421103355be676ac82ea2bdab51e6ad8a3666ab356db427758c734cd4434b90784395e67605c3e7a05f49e79a0e10e52d1bfce7c7751c635184a4355322eeb5805eb5ad4dc7371ea8a5ce63100b8bbb99bb27ad4817aaaf777757abd5eaf1551539d6bff3d559febea7555ae7201512461),(192,0xb6de85ca72bc8ba1652685cab0b9513c199cb8d0bd516ab657d463492a22d16aa9217a085d349489409108ab44ba988bb5caa5daa5288cd995a842f5a85cab859a956a50b966b98d3bae55442f5494422aad6aab4bbad5c17aacafaccafaa2a802a55cc5d0c6210880c17b05ebe0b870f1002e1a0bd6aaa4bbad7a57e93ae735455444a957332986310844),(192,0x245eb52d5e22f5eee3dad51777775577557755755766501afab6b347abe8baa8bab8f7b8f4f7b8f5e17b85d117f85cf4f6b8f69157d422f50abe8117aaf71ed4517574dd5e975655f775755b55d5f2bf617aaeccaeacd6eafaeaad6ab5aacd66aaab399506beadacd7557355ad5550c2f5d0bd46349a051891168841658e44065caa10596314a59b0b85),(192,0x884252339ce6dcf5567399950f39c862f18ba530cde59975cd7e3eaaef8f32b9abd357d6ddb5f6d6b7b5ad4545739785cd17945d517afa2d2d7d708e18a1a6a286a1fcafe55ea1a876e6dcf55728798a1e736da68bda2fa8bba2f5849eae8bb6d945edeaab6dccb6db736deafcd6a1b435b6b70bb22f393db9e45eb93c5f3d5823c4280076ea339ce6dce73dd9a1b5f59ce73336e739645d10f6fa6fe979cfb6eb9e3dead4727),(192,0x5b9cdb6daa1db9b7358bb62f5b6d5e9c8d7da8cbb09edb6daaeb732db6d155f9b72e8bdb5adb5b6db6b5bf9f5575fcf32af1d7517235f5655f5c912f52c5f35adb5b6b6db5bf9f5575fcf32af1d5517c35f5c43d7384bd7cd7e6b58d635b6dafc7d55d5ccf8eb4abedadb1abc357d6b7b5ae739ae6b9cf55673999f45f36e739ad735ce735ce7aab39ccccaafcdb9ce6b54aa6735f85c3175c9fd57d7396bf2e47),(13,0xb6db6abadccb7617b6d)]) (by decide +kernel)
def c_d6_13 : List (List (List Nat)) := c_fragments [(32,[(192,0x119e08e5d9fe08aec6f29e08e5d511cbad6f5f782dde5d59fe0968e5511c35d508e5edecf3c11cbae733fc11cbb9f7822bb1bb278239754472ee9703be08e5d4fbc115d8dc73e08e50e7c17672efb3e0bb397467f8220f0cc9d644b2758c4b44f1c9fb20ce110af688ef35d81c),(7,0x472eae7)]),(32,[(192,0x11cbbc6e39c12797489e07b4b2657217bac22fbce8968c33f212d1d93a12d1c16aa2bd9d16ef08786b18fb445d9c24f688eabd11cf77e8b18fa23a47d19ac16baa239465ea25a394875165d21d075115d8da88e5d527ae7043cbb13782382d508e5aae8472f6f676f0472ea33c),(7,0x11ca8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_13 : LevelN true corec_T 6 c_d6_13.flatten :=
  c_step6 (c_hints [(192,0xf6384aacacb6adab6aaad355f559e55f6d6aabd56d6ab2b3abadaa435f5d5d5559ad557aab5aacaceeaaeb6a9f57f5572aafaacf557577575571ed7bbbb8e17eeeeab66f717af756b56b8bd7bbb8f7aa45c0abfbbbbbbbbbbbbbbbbbbbbbbbbbb8d17645eb170c5f8f7bbbbab28bac66eba675e55a22f58bdbbd3db5b70d7f6ae897a63d510bb618a0),(192,0xeaf70275d45d6b375c65d6557c7b547a7a28bd57eaf3dee3dd55f545abcf7b8f6d17443b62f18bf7757b8f6aa8ba966eb0cba8aacf6aab2b2717aeaeb6a9317755f559059585c5d4548bdb56d75bd96e5b6db6db5b6db6d57e6dcdbeabc21cb702f1ee2e04b86b68715792afaeae8b5fd7b97b9d8b85afbdbdbdb7d17699afad6b5bdbde45e897032f7065717fc5c56a1e3af122fb8bdb50c6210e38639af622eb8be0e2f5a844),(192,0x55980603d8c071cc891192f5564b9330631084405294a5ed25cbdc5e2958a56222956b7e2914b05b941b7978acccccccd9ae54976666663526a4d49a90000000000000006666b5aa52bc65e25dad2d571731e366cb12e5cb33365b35ce7256cf556739990d7ff57fce51ffedce598f6b55dddc7bd5a9ed7727025eb56d5fe2f5aae),(192,0x1accc6b7622ee3adfb9d79336f295e97eeeea5eb515c2aa76831884220265ea74ab9cd6b354d55aaaa87f9acccaab97fab6b340771f430a89d0122773a498621111a19a12a8ecd5aec7b1b32eaea662113dafaaa43933063108441d34bceaf697ee1a5d697eeeeeea5d9097d5bb11776d6fd76bca5b794ae4bf77752f5a8e8ea572554b1e831884220cd531e4cd5),(192,0x2a00151508387048484053b6cbeeeb6fe1956a55a91548b9ab562ad36f296a45dddc4962be53aaad6990f5552feb547b5aaaa12ffaea397fa1f7fafb3e9bce61f9c6718b5fc0c422d0cd5ab34bafd65c66022575f552cb9330631084402cbab2e54329aa1c3333333367b3ccccc6f1bc6e4de000000000000e175fd67ccbf7532eccbf767bba97ee),(192,0x6cd5b39992cecbfe6dc915739ad22535569312a932a1fe6b332a965feadacd5556b489552feb554afeb54949549590febaa65fe97dfeba8397ccbc30bf0bcfe45f9265e085f89e7e22feb9cd6b354d55aaa287f9acccaa197fab6b3445babf65d1375b4d69fee93b2fddddd2fe24bcfbffd2e44b8fef1fa43fe9d1e181859ce6a4884d9ab6733259697fcdb922a6607f3a3c316cbce925f5),(131,0x15a911a4d5ab11bd9cf111f2f7cbd440ae37977e5c5463018a018c111eae79722ae5cbb93971e5f74acdc7ff74ab97eeeea97f925f7dfe19722ad27f00221167200043822004494d6b5aa27700880cba455020b8fe1227739b8fe2a1cbf879ce6a4592)]) (by decide +kernel)
def c_d6_14 : List (List (List Nat)) := c_fragments [(32,[(191,0x8e58a7ed6be0b77977bef0472e9cff0472ea93c16d739457b28664eb225916178f85b5f0bf78455ce423a55e84779a11c9af5511cab1ea2397b6a2dae7215ece8cd1ca8472f6f54472d0ea239736a23940ba88aa115d8da88e4239508ed11cbaa6e39c)]),(32,[(192,0x6657191631f632ddd11767093da23aaf4474ef44764fa2c63e88e91d754472e9e7511cbaaeea2397476a239508e5dfcea23975cba88e5dc77511ca8472ea5ba8b2e8575165d5e7a88e5dd2ea23974cdd4472e85ba88aec6f8dc10f2ec8de08aec6db9e08e5dad7c),(10,0x16ef08786b)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_14 : LevelN true corec_T 6 c_d6_14.flatten :=
  c_step6 (c_hints [(192,0x17999988889dd794b0ebfbbb8999998888905729450e5ddddccccc44444dbca5275e45dddc444444dccccc4444cccc44445e2f333311117777052e52a32e45cccccc44445e2f333311111739e22015ca5465c6305045cccccc4445dddc50a5ca8cbb333111177771104a50ff2e52dbaf0319404a50a028),(192,0x34d2222e378d6666363134888b8db4d22cb33336739c91117bafc972cccd9ccc911114bfe6dc910c62a3457a8c6105160ae22b8c6063018845a1863cb176480c9a68c613801802720d727bcb9a6e0aec319ac55348dc9a31800441a0a69bd934d358d2b11bc5c69a69a69a0d0444c44cccc4444cccc445c45c5),(192,0x2040060188988102e6cf678b8d18cd526c88c444885dddca4d29526c31e58bb2401b936857071ff8019190183fb14d62a9a46e4daf5e695f9734d115c00861fc1a0200629ac55348dc9a1ebcd2df2e69bc2b8012c1fc1a0d001ae4cf9734d615d863358aa691b936857000341a273722bf71b9c9adf1b1f5ec5dc469b9cb0afc2bd0ae23d78666634d),(192,0xe236a697af5cdb77af150da2b954d6a91a5934d515d998d66a9a6c8ae68341a68152a9368af918f2debc576c68c66a93526cc180010e3f809222266662222666622223726f000000000000314d634b269bc534888d22341a0d359998888b269bccccc4444446f1bc68341a69a6b56ac55033d9e2c9b5354984),(192,0x884220b6a0655ead6adaaf15f50ed55aaaeccaeacd195fa22eead488220200bb338318842120055ad6b7ab715f7d7d8ae330114a1d10fd79300c18c42110333311111111333371a6f111133331a69a6911171bc6b733331111111133331739e22226666ce73922224f5f92e48989888b3d9e),(192,0x1217c3cae21bc3115e26004c2f83c9f54c05780af2289448ccf94afdc44011b5a9b8e6e3c4a24cddc44011ac2c7e6b427c3909cae1889d093a36570c58577870c07d7782ad6a4452a9406f595cb9ab5622916d6faa36faf7775556b4d2bd574ae687297f5aa3dad555317fd753f5fa84be097ea95fffcafd5744afb9bc95fb8257495fbb8a5e604dcd6ec45dd75bf3faf2ee3adee4bc36f7a5ca5ad449b461ae0d540e831),(192,0x1ddc45f17fc978abff4bad7fbe3faa8186d0c6af95fe55fe85ff982ff0e421c3aa9d0e504ef756a51895a1f5576ad5bb338ad22cd42afe7a9a73fe061b4350abd0627e7df9f4005225572a0c458602e57c02ae18e65f2cbe03657c575756b46d57552ae2abd6ab555d995d428c98eaf95e437d0622b2300291cab862cd470430148995dd0e4188f0c27862b5e34dea0dfc1bdab5634decceee15),(153,0xaf56b518d62aeeabb556a391aa8e766575668aafd5556b518d106fb55ca5fd6aab551a8d546b0bfebaba868f5957ebf271e7e1b426bff27fe418d52148757fc4ffc317c9ec37baff840ffc2e0ba95c58655ee7e1fdff0aafff1ffd10636bfe13dff0caffb1ffd7ab5ab6ab037861daab555d995d59a4abf44579386af18a2ae6abeef69e8ffee9286fe)]) (by decide +kernel)
def c_d6_15 : List (List (List Nat)) := c_fragments [(32,[(192,0x8e5d61d4472ed0ea2397736a22bae61b2b70472ebd3c0f68e115e11b9ffb4471ddfa222382d754472e90ea2cba83a8b2e86d6dc11da23b8baea1df047688eb1d760ef822ae7288ab9caa2bd9422ae7215ecaea88e88aec6d4dc127974a9e0af6744d3e138f9778dc),(23,0x23aad508e5edea88e5d735)]),(32,[(192,0x4ba88e11cbba5d466b2ed0ea33597503d466b2e81750f68e19ad8442d7508e11cae69b519a5d9b7519ac2fde3ac625a3847cd7508aea6c875115d337511cba16ea334bb12f5115d7341c3608ed11d05d770ef823b44708ebae37823b4474ed7526f043da335aad74adc),(18,0x9750975cc2ba8cd65d)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_15 : LevelN true corec_T 6 c_d6_15.flatten :=
  c_step6 (c_hints [(192,0x3354b972444c44cccc4444cccc445c45dddccccc444458a5ca8ebcbc5e2666662222ed5ca528de5dc52f333311111117297293af2f178880a7ad5c8b3572ee8c396afba69bf1ffdd2cd5fbbb889e2f921daafc32fdd5a915a44abfaaed5ab766715a459ad55fcd6b518d56bae3eb8ed554046228bfe8e3a02b5a8c6ab5aafe5ffcbeb4046208bfeba8550),(192,0x262222226666eeee222e2266662a932e32e44445e2f13173333154995499111178bccccc54452644445e2f1137333311111111113333777711113333178bc444454a5cb8ebd999898888bbbb8b9999888888bbbb8a1284aa4cb8cbf3113333178bc444551bca568decccc5cce222222),(192,0x501094215002d626fae2ffe65552aecb7ab94f5729625896252a150a85296bdc93b53b95493b55852d5462fab9d441d3afbf996db56d4ece94a5a7d5ea31a44aaa2d572525256b5a9f4fa5a9da8c512ab5994989895ab556aaa7682004220b6a74ab55ad66aab5ad4747449b46d55aaa81d051021106735032666622),(192,0x884220b6da81956ab5e35e980aaa9da0c62108824d7135ea74ab55ad66a87475912aab98f418c4211067343b7f7c8f6b5555ad7551e91afdd5547b592ff47eff5717ebaafd777503f2eeaea4bf0f7a8310c6213d6635fa820440188a483dea08802442946a761afc7bc4eb8e9f474fa5435f576529403794b49bca518e0d7294a31b2251221173375708),(192,0x7781f2d78f9a7cc74ad71d1d1d1d1d575fb8fa3b999ca270e8ef6623cc1d5d529be2d7aae2ac66feccaaea22aaf9f7cea88abeeb966551556aabe75a911568874b32a8aa8abd50fb9557037c8f5c1f7a2af9e66fc0f5fef72a1daebbdcacd71d735c88cd71d1da0df3088b3dd983b83b11b47502b877106fdda1bf7161fb33bbbb94d722c38e9f4753d73d2ad56b56d5093126c10d5540e831),(129,0x7b8e79bf71ed37f7cc77be63bdf31def98e9110e6f2222222222eeeeeeeeeeee2e21d9b5c746d7eb5c756d71dd4de3bee38ef7753afdc3bddc5c5d9cc5af56ba66fec13eb5ad730b3921d1d66ce424fd402001672544056668b0f969faf5580df076bc1bd7b2d7cd70a)]) (by decide +kernel)
def c_d6_16 : List (List (List Nat)) := c_fragments [(32,[(184,0x335b0885f9e88e11dc5f44758ea84708e58a7ea88e5d2e7a8cd111cba79d445755dd44708e5d1da88e5da97d4472eb975115dc77511c23975add44b4744b47688e11de6a866b09c7c331916311138e70cd1138fb08b6d75cd44575cf0b86c)]),(32,[(145,0x7d92ddd1d19919f5919a5ac289f09a7c271f0bebe12fbe14fbe1047e10f11631ab8ce9c624e8ed19ac23866b55e88e82fa2384708fa23a77a220efa2235f44727d1191f466b1d6312d10bd0f68f9ae86c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_16 : LevelN true corec_T 6 c_d6_16.flatten :=
  c_step6 (c_hints [(192,0xcbdaf220379e5d7ded9f78fbdc7d4f9c7ce3e69f31d1d6e5a46e36b8bae7d34de3a3b6dbdc9f38f9a25bd89f38f9f21ba1f755ae8eb8d99baf96bcbaee9bfd37ddaeceb83afb6b999d86e61bf3afdd99dddc5c60bb3ae3baebf0e8e8bae3aa1b9777766777771f477bbed71d10dc88b99d7e75f0fa3a3a3ab6ba86f61f161c74fbdc3a7d1dac39170e966667227122217677177267673daf5540df3388003b89d71d3effafc3a7deedb5c77ad7e0cdf1f312787dac3f13),(192,0x1a31d1d66b6d8c4a31892536da54518d0ee0ed014811d7e075f23b583b40570e6f5c747d7ee1def5c76b0e45c3a59999dddc1072f5c76bd754de3b98443a3b9cf76476b82b80ee0ec46d1d01480770762368e80ae05eebccae43b1eb910e90e87ae3ac1b9110e96666777756b5ae6135af52cc66ad5109110be3a9512250e8ef75bce6eba7ccfa7d3b5e6d7d75fbb23bd44),(192,0x2b543a3a9e3b465aaac888e5463549eaad73ab2b5aaccaac40994895d55ae66b2b5aa22eaaac006750aa1dd555999d583a3ad55555941b08a88ab66b966551575052d7290ddcd718febd7bbd7aacde7dbaf5faf2ebdb45e6b90779efd78edf66f2b6d28359f730a5b6d244428c512db4a8912b2552e390155ad6b9856da480b),(192,0x149ccacaaf5665763afdd55d542b2ab2bababababa8a9037c3ebaeffd7bde4eafd3635ca87705cf3c3345501be5aeca1ea7d32c41f837575cb5d45517fd5d5c55d35c1d7aaaa2aeeaaa22ceac1d1daaeaaaca1d9d55ddd59c556955f8e518d7bce01b8ed61c88537b66f2cc1267d3d30c7f91de92221093126897a54489592a1d6639015d55ae5b595),(192,0x757006ee1b9baedd455555eaccae275daaa85665751556b59955a8e8eb501981bce925fe80ad57ab32ab5aae1dea033075750aa0555ad66556a7d3eb5226624ed2256ab9accacd6ab39ea099899aa44a2aad6b32ab512624c816d1b54639914d3a8c6935aaf566556b55c24cd9fda32d08e647aaa31a),(64,0xcc22a911154aa43a3a55eeeecccc22eeed0df874747477bbbb308ab32abdc587cacca6aaa226)]) (by decide +kernel)
def c_d6_17 : List (List (List Nat)) := c_fragments [(32,[(168,0x3ac8964585e3e16d7c2fde11573a24f466b1d6312d1da2384779aa115edea88aeb9a88e11cbac3a88aed0ea238472ee6d445740ba88e11cba9b512e90f1b04576f382398ba11c5b4333dad1ac87beb21ed2c9168ae86c)]),(32,[(192,0xa23b5cb8b3d44768a3ea2cbcba8472b9a6d444472ece7519acbb36ea3319d6312d1178e45fbd85bcf0b287ae8b2d3bea165d72e859753643a88e5da07d4472e99ba88e5d717a8cd65d897a872e91741c19acbadaf83359778ef059762dc11572aa2dae50cd68b2f4668aec6c),(14,0x66b2ea11cae5e87)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_17 : LevelN true corec_T 6 c_d6_17.flatten :=
  c_step6 (c_hints [(192,0xe2e222204dc8af37fe6d0b78c6e4445d1b8efc6e3a4444f9bc740b78ef7771117117777777756b5ad6db6b5a9f4fad5ab5b6ced5a38c6a6a21a1f3846f2e711b85af9cf86ed1b46d1b4624c75dd7b75c74b06716fcb9cc0fc3768e3168c2520b32bddd5767faf37af570df1b31bb9bb9888b2b8445527cdd47476b21be677177572b0ee1b8fafd561d1d2509ca737929ae907b0dcc3710def36bebe60e8e95ae91bf7782f0d7bdbd),(192,0x2eedadfacb794d6f296337eeee1dc087005d1f3b66ee4dc9c06f52de5e2de54cdd83165dbd8ab52ec3a66e52966f59be92e12bf5fafe725c537acdc337ccdf1b7f7466e8478850d350a5294bc19b958a56222956b7e2914a35bca25b97b83c509078212294a5294a5e2de52b14ac45a914bd872ba6fe9b8d2f4cb94137f17937f4dc4b7da6f1dbcbc5023a00babf0dd02d9a6fbbbbc6bd4df74537e4dd53794dc88beb72222222222eeeeeeeeeee),(192,0x358e80a562958af57a94a445295657294a5295b0e5296f37f2dc2b7e296137952575a5d99754dc2b73d5c8bc54ede5d2ddcb7fe6e4c7e44dd5e2141ca5ba16ccb7ee604dcd6ec45dd75bf496e5dd99be96f19bc96fcedf39bf77463c512c625dcf9bc9ac0b7eeb4dff376b331add88bb8eb7e5ade465bca59cdfbbb33b913893910b93e73cde0b6d5bd337296f376965d76f62ad49b0e99b94ab9bee6fc0ebf9e9794df737aadfdd39bd91c2523bb371358e6fdc25bdcb7b212fab762),(192,0x9999888888bcb794b75bc027294027e2978bb8a5e6ad58ab522d4a2dbeb5222a917777173333131111172972f36f6666222222d2de52f56feeee2eeeee222fadc8b770b6d5bee91116ea9aeab7dd22222cddd37f2dd737eeee2e2eeeeeeee22eeeaf77156ecccc5e2a96fd9bf73e6fdddcc9bb511714b95b9a6eb872996fd18916f363c43c84be4adf5377adc73702df911a37),(192,0x1dddc445dddddddc44c4c444445a95db7954a595beb522dcab52eeee6e2ee22b548a4ccccc566a952b794b85b95ab7f14b85bdab75c397257d35b54aa4cc50c596db7b3369ad9ab52979097d51bd56ef5bed2fccb9113113333111133331111361ca5ec3b333111711714bddddcc52b114a452911148a2b794bf5bd4b7978a5e2e666626222),(192,0x18dbf776f46dc9b71edfdddddc445ddddddddddddddccccc444c444444cccc52a5caddbc8889999bbbb888b88b8a5e6666222622222266660ade52bd6f22226666e297888b88bbbb8888b52fb6f66662adf5ad16eccccd9b94a79bf757ba8b7b333714b12bf4d2fc2ebf81579c2fdddddd522dae1ebdddddd5335bd6f5eeeeeeacdfd370adf737),(192,0x321fb6dddb758fb4334681e290f91ef5111ef71edbefddf7dfbb6fbeeabefdd222aa227c3e5659ef4f87c7c3f2b6f40b2fdee343df3f7685f7689a7efbb98fdefb7bb83bcbdf7e5edfefbd5f7cf6fe605ef6fb7dc5b7eddb3dfafb9ef4eee04e849d1cdb80ddc2705f99454eef454454454455d5d4f3bea177a79de8e77d11576646346c6a31a6aaa2aaeaccaa38d13b0694894d55455c2b3f77777560a766debdddd5735d36f5eeee),(41,0x3d3ede8593a4aa2b93164cb555d45a2d5576651b49a8d16370bdb6f047a)]) (by decide +kernel)
def c_d6_18 : List (List (List Nat)) := c_fragments [(32,[(192,0x707be8b2f2eb97519acbb0eea2397769ea22bb5eea23976edd4472ee3ba88e5dc97d44b47688ef35423969dd0b2f0b2ce19a2271c916311cba8472b9773511cbb0af50e5d73c2ea2cba85975cc2ba88e5d947d466b2e897511ca42f519acbaceea23977b5f511cbb24f41c),(32,0x11cbaaeea2397476a239508e5dfcea2)]),(32,[(175,0x8b185ee31ab8c7d8cb7747093c33451f84411fc23a8fed19a223aaf447417d11c23e88e9de88e077d11c35f44764fa2cbc21e91f466b05e8b2f79e8b2ebfa23b8be88eb1f45a75fd165e50f542395d9e859475f42cbcb4ee8472aa3faa3344472e9e741c)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_18 : LevelN true corec_T 6 c_d6_18.flatten :=
  c_step6 (c_hints [(192,0xd9e12a8e13cc7b76ae19ec3bb77edf48ef3a7a1ba1848beddbb50aa3d3d3d3df358f6e7a7b6dbf76f1db8f2f87761debb73d3edfdddc7a7a5dbb76f9db80efe21f50ee59c8f3117d3b7a6c1dc1ed40772000aedd83b701dc007ac5e654105551c176efdbdaa928676e45e654b196a8f1dbfb6f52f30002281dc88a888bb94cf94ae015f6ff6dc3b73da001510f534eaaaeaea21f75557665593a4d2565097b721dc1524f6f2ad63f2999a),(192,0xaaf6fe576fd66954e21244522a22e2916314a61172dbebdbcaa7afda1cb6890772a22ee281de8808bf7f6f6edda2fa202860c2103d2f32a16184b0c6f6e174270eaaaeaaeeaeaaaecca54bf46d0a94be3a85646050d5f0b19426157976fd9dbc02f877a39ebf32801de45e65408897b72ee2e2225edec9a5364c751077bbbbfb7b179952d9ee17c6551e8f5bfb721e184f0c1eb179950),(192,0x1522e3dee223d2ee222a2223deeee317fddbf7fdd18bfbb357f778493fae927e845459ddd40fcab8aba92fecc2a56dca881fdbcf7f2dacf9dfb72f32ac07f7acf7f2f6a5b72a407f9c7bf99a2aaabed5a1bec7a8ab98f48dfe162fa15554ed6504ed557ab76aaab9b7cedfaaaba8f68bbaab88f711173e9eb443bfafb7eede98e44522e2f1177117148b18a25f6e556954efd5b5317d05b7),(17,0xa8be7c1dd877567f4408a863a222)]) (by decide +kernel)
def c_d6_19 : List (List (List Nat)) := c_fragments [(32,[(171,0x22f3ff688eba7e88e0b5d51111cba439db8458c472ea88e5d7301bc1ab8c472ed1df0472edf3e08e5d3e7c2ddc6239748ef82383dd08ed774238d1f4238b684515fa3ed63ac625acbc271f097df0823f08783da5922c9d390272358ccae8e5d41c)]),(32,[(192,0xbdbd511cdb573511da239b6b43a88e5dfc7a88e5de2785b83347688eab5dc9bc19916199110e5d22e08e5d3a783358eb18968ed11de6baa2397587511cbb9b511cba9ba278335859783da3847e7fed11d1afd11c16baa2223974870278335859783da3974edc),(4,0x8e)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_19 : LevelN true corec_T 6 c_d6_19.flatten :=
  c_step6 (c_hints [(192,0x77111111e9e922f9e3871f117e7edee31edf59ffb1eb554555ad5750154341fd78bfd0aa1a0bd6aa8aab5aa2190fa912a9141fd522516aa8a8a5aa80594b518d54641fd54635493dad5515775551ed7500dfa2dbf48e7d345f45e771dc65cfda9964c3bcae3535f877a1dee376de477e9ffa1df6c7c1dc41fb1aee2ff52b8052294538a652af8e5e07e58c529a9516b6f5483bfd4eab554c0feac5fe802a2c2a242),(192,0x65063108441d5c7a5c3aaabaabba8a8014554d99418c4211014a0e52ef6fe1de5294b64dfb794a832cbbfce4a58c4a129044522e294a5dc4445ece4a58c4a12905e297b8a5297b8a5e2f6614b18942520b907294db711dca5296c9cf6e52a0ca06ff3929631284a41110ee45ddc432ee22221dfb33ac9a5364f289922ea),(192,0x28e3a44a0489455547f7eb157d6aaab5af0ea9477d193a44ac8f232a4a44adfbf55446755f9ff19595f0d2a772abc34aacaf0fc323389deab54f54d1089f77e35ccf7ced4ee84f563bb8ee40bceb523be8802aa9dcca0c6210880c77d1de820aaa38cd156b34488555cc7cca0c6210880b423be8a312aabee650631084405aaa51dea8a5400a2aaecffc),(192,0x6669dc677526ccd5a8c7b8729480208831efe6346e18c42119006aeacca05994555455d18d443953bf22520aee44a884524442946a0ae155b6aa31aa34146345554bf7ea917ad5556dab6a31aaa49de8db4c99546a31ab6aaadab5e7fc39595b63503caab635596e55b694ef55189a6915b56d5b03aaca81d57c77a),(192,0x7f5062bbf2ee392fe4617fc7ff22eaf62ee5a97e779cef5afcee444555564dd99999998bc5b9deccccb3bf75cee33bca559de44cd5ee62df5295b57add2f5375f45d55cd3bea8177d9deab67791151131113111377317713214f4bbb154a4c16b25dd8ab522222222222262622ecce0c62108808888888bbbb8888bbbbba77ccee8bbccef2222eeeea9dafae46fafdafaebaf),(71,0xd5dc3861884243304ca3e3357201a684e01004a46465832613152aa5ef63dd0541414254051a6bcaee38202aa)]) (by decide +kernel)
def c_d6_20 : List (List (List Nat)) := c_fragments [(32,[(192,0x175445774b98de08e5da07c11ca8bfc12d1c84b4705aa8b2ce8cc635a3b44736f466b05aa11caa3a11cbdbd511cb43a88e5cda88e5d52ea23977c9e66e08e91d75c5e0b18ebb0bfc11c16ba0bfc17ece423bcd544736fe9e86688a273b44705aa11cb55d08e6dccbf42dc),(23,0x9a72299c8aa73b446af44727)]),(32,[(192,0x1271813a224f72269c8a03c8beb914ce453ee448dc8aa738eb18968af688c17d119de88af79e88e427e88e90fd11b1d7544b472d175115e5d4d90e08ed11c16bad4f0472eaade0d68e5d511cbaa5fc9e08e91d77e6f058c75de07c144e72ea88e5dfc7f13c11d56bac0f804e8e5d31bc),(4,0x553e)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_20 : LevelN true corec_T 6 c_d6_20.flatten :=
  c_step6 (c_hints [(192,0xff7f124f3779d124c310848cc939dc910199d0747e008139066b9aef34b77395cd373779d3488d9d000883446ee427581f7a09d1abbc4e860682747aeeebb84ce73522c9366ad9ccc96485ff36e48b1bcd58ecc056d7734d095040066a9a69aee69765734dd5dc008e183404200284f46e18e080abfa83670c7041d542fff6fc386cc720adfe2fb030e186210fefe1c98c265),(192,0x1affeb57fa31cc93ecd735469b24f2067233b1c62cd9aec790339069bdd3bbf77777710042a832250631084404444cccc4444cccc44446e4de000000000000008a75b77735c7779d9273a18001274049146efdbbb9ae99ce4b39c8eef9c911aefce635fe73984566bce89d080a7476ef3a10713fd17e276ac1dbfc26ef66b96ee2743108),(192,0x1c047f35d4f7c0e4f7c5ae76744f7cec0db0cdf7fdb1132751282004220f35e7710a540de52b1ef70e8f795c3c44c2aa22a22e84a0028422081858b7030c43cdfe62fca8b64181b43ef8860617ddf7bbc31c8be6fffdd5a915a4bbbf777b56add99c569166bb57f2c50943109682522c4250c6ef5ddc3d51a86f7fc3523ff0518b7f86834dff430618e72c1bfec14dff0818d9bfc341043ee8c78ebfeab6bffa62feee),(183,0x22acd67292feb3ff354028ee507b97285fe67213e196b6f5c217f95117fba56967c367e7ed802ff2a61fb79ee9131f3f6c2cbf2a767774a89db9269e7ed8997e540d34eb2aa07595500fd817c07b9a6f40b363b4efa9beb1d5b703deadab6d1c7f7e3db6db189a6cb6ffbbd66b39c3df328fd98f9b57f9c80a9b931eaef96ef86d377db333ff37774adce72cd811ff82dbdeef59ac953fdb9d53ce72477e5c7ce7318807bb81f7fc9beec1ee5e7bef77)]) (by decide +kernel)
def c_d6_21 : List (List (List Nat)) := c_fragments [(32,[(192,0xcd15da1e6dc11c5b4334b224e768883be88e4fa23c5d762b82397657f82397457f8269ce5de5fe0beb9cbacbfc14fb9cbb4bfc1237397497f8758c4b4708f8bf08987ed11de6baa2397587511cbb9b511cba9bfc782397505f04708ebb3f782a9ce5dc5fe08e62e84716d091be5d21c),(39,0x8e5dd5fe0cd15d55fe03cf472a11ca65f54472e8975)]),(32,[(192,0xe69b0472e8ade08e5a17c11cbaebfc19916198c4768cc62c16bb39c11da2382d7466f047688e0b5d32782591ad1c239efb4668896705aa11cbdbd511cbae6a239758750e0b5ddcea2397687511cbb9b52e08ae893c11cbb6bfc11cba6bfc11c35d7799f04575cdc),(18,0x44af688e6de88e0b5)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_21 : LevelN true corec_T 6 c_d6_21.flatten :=
  c_step6 (c_hints [(192,0x415952c76f315953b3a9595034d38d6540c66a558c4831a955108254ab1886b1a95510552a8841882480c508d42a82a8cc5efc44c20086600c621088053789ae4991d565731c677776b6db6db6db6a5afc36b69dfb4edb6db6c6369a8869b6e7870b5f39ce725ca5bfcc0f39cdb18e40ca529c8ddddacd65f97db9d53ce732afe079aa8c40),(192,0x34f733df304f013d10579a1ee9ef9aa2239739ce6dce4b9237f86ff396b7ee6ff39ce423b7318c73903294a723344fd92f4b3f39ce4b9087fe0ff39ce7398c639033905b4b6dbd6cff696db6ae1fd5b6db6c631b6d4a536d739af66b9cd543face7282ff02ff9ce40ce416d294b6db695df8bbf6db6db18c6db5112dc8c7082122c62030c62108831130802aa22e8631084),(192,0xeeeece735ece72c0366651338330063108ca226411667489b242fdb00c088031884220299dbb4bfec3ee7f4f23333333316a5e6666ead796f794bb7bf3331af7eacdef5e2bdca54dde17ba2efcbdd977b33366b9ce4b8061551044010e6318e4219111857555516a35141a6a8decaceaf1deb2b09fd4a6febdea7be5adf0a0c3141862d7),(192,0x4220b72a350717df4f7a5af2fb93ef9de7dc802c44c9d44a0c62108834f7a5ae84544ba7dee3b8e317f7bd9ab547df1f7294b3fd9983062262c222d79db1f790b1d107a9e847a4584571c6ef8fbdd8e25b84db1570310b5a1c7dd99f72ae040d618c29d91f7e4310c903f3222d15f247247de896c55c088d9472718b650e2146350888abc5b87dea444559b307dea4444f7bddeff7bddefeeeecccceeee),(192,0x3356a0301b3266215513306310844045c10be8fde6fbd82ebf7bbefe7dfa0b2fdeefb91133571ef1eeec96cbf7dd3dee3ddd5b3cfdf74f7b8f59f7ebefefb8bef223d3d3dee3d37decbb87ef3ddf2fbf177ebef55de47a558547a44f872222e2e22b95d3f722b65e3f722cc2c223d27c3e13665063108440547a59fbcb88bf7787ee449bba7ef2cccc27c3b41d5f7b6d81c0e074fbc8212c8c720718d0631),(101,0x281f69be74334301f98e0cf0467f6866e41e13a30067e0edf47e9f8df3b3365ab56666d8c06036664113fefabbffa5fdc9983188422066666666cd737fbd999998d49a93526a40000000)]) (by decide +kernel)
def c_d6_22 : List (List (List Nat)) := c_fragments [(32,[(178,0x11d23ae883e08e5d0dfe08e5d467c11cbbfcf0472efaff0472ef3b845a3908e9daa8af6745bbc21e1ac63ec63bba2289c8bb22dd910ce114af844453c2cb233257b44755e88e9afa22238c7d11d23e8b2ce19ac16baa2cb3a33472b9a6c)]),(32,[(192,0x17503c1ad1cbad7783ed1cbb0f7821e1ac63ed1c2295f0888a7b44755e8cd60b5d511cbf9ecb8334768a3e0a27397737f82397641f043c219cba4ee08797779e08e5d4dfe08e5d8dfe08786b44513910ce127b44755e88e91f466b05ae81704755aeff3e08e5d617c),(17,0x33257b44755e8cd60b)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_22 : LevelN true corec_T 6 c_d6_22.flatten :=
  c_step6 (c_hints [(192,0x672e07c428283fc50eaaecf1df0e7e4397fc61dfc74dfc0f52de01fcb5d01f4e5ca0fc03c40f003dff7083e80fddd85ed3fdd2925c07fc90effedf803fddc807c7f7263841f647a03fc0f2842125f29f910a5ff1077f991746dfd37503eae4fc855fccef277e900f7dbfdbb7c137f8e03ea386725b725ce6dce72cd9c843f2e5b39992cd4adce72de0fcb3522151047417b7f976f8c6ff177bb1dfcd7dcf6ff1313fce6db7503f23a1f3b739cf41f9ce739d33fb4fce739ece736e7332d7a83ffa3a78ee),(192,0xc30d96e8a730cc330c0000b0c7acf9ca41e880196f0984203863392db92e736e73966ce5d5f972d9ccc966a56e7392e4b6e4b9cdb9ce5b256eaace73336e739443b81e453901fffdf60795ada0f003e607901f207c01fffbc41ec07d58cce5fd583feab7f703bfdd3fbd31e20f723b01fa5be03f61fe385f813bf62fe8eff011c2287f8a17e0a55f91dfca8e15517f990ff143a8b92db92e736e7396c95baab39cccdb9ce7850eaa),(192,0x2a50f933063108440b07deef8b703fe5cff9ebe100bf6ffe5c96dc9739b739cb00c5544330043944c8465113238a7b73aa79cb6685fb100433005102110147e7296cf7b21fb27487c802154176fe61428810882b5ad749d462b40802ae67e1c28810883be7043f9cb14e03ab5ec7b1cc1e03d8c06031980aa898060a20426c680681f01db7a83d1137790795afd07867161),(192,0x6604318842202f717bbbab5eed2751c6b5128c4839810c63d10f04407bde5b783f50fba1fe3de383ed0fb61f1dbf58c3e09b2bfb97e987ea01ff54b079e9c1fddfe7dbf78e7f9fdc31129c54e2c4e3db7dc5fe442c82fe89c6a39d10f756b9fd138d47aabbb9cb7707f77776c1e687eb0fee8533a7fba5dc5db07f71a9f5fb835f1fdc316dbff8fe62f0c4313d0c5b81ff483f0c4313d9dbe897d6df6fbebbbc5b6ff375f0f3335addd18b665b12ea3d),(192,0x8eed7742b7bbbbe47e28feeee96ec0ff9053eedd363ee879fddae7fddab16e953f228f73f88f5feeebf1e8eeffcea69a69a6d4deaa36dcc34d341a68aeaaaa2d65675726a8d41c6a36d443dd6da03eee8e6443d47b548785a3160c6210880517c43eb5a695e910fd43f447fff7911faea2cafff9fafa21f82ffdcb07d51f9fefdcb9ff7f7b710fa8d507aabbb821eeaf3cbfe097feeeeeaabf3fd9cffc518946aa21),(58,0x69de92bffb16ebfc18f44df7685c72b61c639651fcc9e21ad6b15bad6b50a3e947eb5ad57027dd50e3d63cfd5b9fea95b4dbf8c7ddbf9b1473f288f3f)]) (by decide +kernel)
def c_d6_23 : List (List (List Nat)) := c_fragments [(32,[(179,0x4695f9754472eaf3d4472ee975a782bd9d16ef08786b18fb18eee88a272218bb22dd910ebc886708a57c22229e11747f688eabd11d35f4444718fa23a47d11d68faea88e53cea239476a2397f3a88e54b7cd8239774bd6ff0472ee33e0cd1da5bfc)]),(32,[(192,0x1b466311c23aaf44748fa335b08b6c2d75466311ca79d44728ed4472b97a1c11d56bafcf82397645f0472ed17511cbba5d8ef823a475d207c11cae72cf08b444e39cbaa239770ba88e5d0aef6e08e54b72e7c32ba39195d1cbaa23b4472ee33f46f0472fe71fbc134e72ead3c),(21,0x1ad1144e4433849e19a2b)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_23 : LevelN true corec_T 6 c_d6_23.flatten :=
  c_step6 (c_hints [(192,0x1943cc50cab52ce6db6d0fec7c312ad4890d4c2386210d4351b0e188424350d963f0ab9a68b1f0223066d51b83001aa9bc30f37d0f055cd35d0f022174d3574050fe0d36d0ff95cd35430220dc8cda9b55c6e66460034d726f2b9a6a860443713358da9bc6e6713001a1c9b1ddddadb6db253dbaa768730251894732218c4211057555516b2b3ab93546a0e351),(192,0x80d435221350d4aa9ffa8710a035293376a1b9372710b162d77fd990d4cdda86e4dc9e06f1c3d4350edcdb96625c77fdbaab943cc50f39b6d0c7157dc3cd4a4eaae50db0e1884645ff64351436c3c3120df3879a949d55ca18621090d42cdfb0ff23f987c61c38f9a1f8c3c00f7fddf0fd43f7731663ffba448741ff27abfddc87d91f50f263be1fd87b61d1578e3e189792f83fe4486a442c86a6b1f887990f350d4886eaff1a86a286a1b93726a1a86bbbdd8fdb9b72c98bfcff),(192,0x19c80011117673c00069a684d084d342c6c42684dc23e95734d50c0341a38b36a6d571b9991800d3435343109b468678f9a1884dca84d236213423c7c269a6c426854350dc9b9350d43255ef0fb736e584cdeffd943cc50cab52ce6db4b76a1b93727e2b9e1ea1a876e6dcb762f6ffdbaab943cc50f39b6db45db0f0a3f587f4aeb87da1f4c3e00fffdff0f343ead8babffaa73fd54a1ff57fb850f7239a1f4c7fc3e212c3cd4352b16a87a11e21),(192,0x199bb93310ba8f6884f933063108440ac72cd6848f75dd3b73fd6cf069bd4335b97b72f34d6e5ec4781c47a20001a0f1669bc88000021a1013e0d0c4269a2c3342cab800d0c426d0fe3e004d0c68884d0ea6f60de121348d1109a135c9d06f34d50c0343713358da9bc6e6713001a011111167b3d9c80000010e0684d09a69a13426862134d22),(192,0x9942a5c91f84474194a4ce41dd94a4eaaee4a3fbba28feb5ed1fddddda47e01f547eec99dd3fdd2ee2ed23ed4fafdf03ff90fee59dfbb37e8bebd8c27c28faaaee6b5ad1fdc2bb89a3c201ee27dc9704fea850e4bc405f643fbbb8204087a13941f840987b9cf651e447ab31eb90a3d2a872003004e0f35406706339d8c6700812bb9032ba321100c01290cd5401a68cf2ee91678e),(6,0x447ca3c25d1f9)]) (by decide +kernel)
def c_d6_24 : List (List (List Nat)) := c_fragments [(32,[(192,0x32e98be0b05aed175e782397666f043c219cbaf8f043cbaa45a395cd4472b9e176770472ef6be08aef6ff0472a8fba2f0472ec93c11cbadbfc12d1caa2cb3a3318889a73b44705aa11cb55d08e11cbdbd511cbabcfd2e08e5d307c198c472ee6de195d1caa21e5da1c),(36,0x6b382d754472fe7dce08e5d1dfe0cd1ca42f05139)]),(32,[(192,0xcc62397651f0476bba32ba39508e5edee33c11ca32f0472fe79dfe08e5db17c11cbb5b7823972dc19a39421f0668e5c1782ebd1c3344664af688eabd19ac16baa33472b989706b472ed5de0fb472ebabc10f0ccf646b2358c7da38452be11114f688eabd19ac16bbb9c),(17,0x11cbb85c2b823975addbef)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_24 : LevelN true corec_T 6 c_d6_24.flatten :=
  c_step6 (c_hints [(192,0x13310aa8800c621000cd31f5cd6166aa59140898f023f90efefc84ab7b1ec64c7b356b9cadaf63171c5c703318e44444672188880d6b92ce564b35ece518f18c7f001329e50910800c621000cfd1f9ac400c7809d944aa40031884000044eeecc1a3f394a739ce7b803de1b5bd1ea47d91fc7bc647901ed47d54cfe5fd4eafd5091e7a647a05f6fdc83fc50fee),(192,0x8495483300631084404444cccc4444000000000cccc4445934de0001c3f907d0afefc86b779cab1e00623b22325520018c420015ece739cd7b39ca569091086600c62108994190175759ab5d8f635d5d44ad404a5b2cd9ad735ce524fe624fe6b90323333922ce72cc7d73590c7b35739d8c30),(192,0x339ca66671322a80cc018c4211328335d5555d5959588a7ebab935471e529307cbc7d2010bfc006f3eeeae3fb977bb93310751ed091c34c9f444e60c6210883557c71f5ad321e838f523fd8f003e5c7d7196d7ffdf67871e117ec2f949fe3dee93e247bf9fefdc43fe50faa555f1c7d2550eaaef0bfddc07757815ff6c5fedb3fbb8f7bbb54fee0ffeaa4633f8cfbd04fe3ad8f6a7f4949ff1a191f24324),(192,0x134fa409f4179cee55bf677a613f2bba459fc13939f7d5af553a7c542d034f82923bf1e0ab415ad47e753b5d6b5ad6b5aaeeb3fbaaaa7f79fad79df987fd6bec7ac91f78faaf8f5a80257e94f91359f247ca9ede7c94fca9f543dd8f7c7df1f2178a9eceff773ca7d3bf923b1273f24ccbd37cf93bfddaeeedaf77777774b7487fcaacfeedd5f3f5e7f77771dfe87feeeeeb1f76ac5bb54fc89132f49f3e8eff78f923959fd967a720f9f877fbad517a6983bf6a9114f8e05401d55df1e654bcf993a9b4e79b5a8ad6b9ce735),(192,0x129a932c4cfd4044eeee4a52902a00eaaef8f32af67eecfd4df4be6d6a2acd5093f49b330220110573218f0c62108819ab9661980aa882200c621088199999998f77ad6c4f66664a5294a5290113f4fd6a327df4fc2ef433fe27ef4fa5294a6baaaabab2b2b144faeae4d51c794a4aad55516adaa913e844f8d46a3c27d20cd4a4755e9),(111,0xf6dfad705667f48faa6192cff13a2af326b5c99724ad10a2222ee0880110ecce0c62108808b392940e001111767252c625000003499f0c42d684888bbbb88889294a4888929)]) (by decide +kernel)
def c_d6_25 : List (List (List Nat)) := c_fragments [(32,[(192,0x4755e88e9afa22238c7d11d23e88eb47d75870397777f833188e5d511cbae7d6e08e573d5bc19922d1da2382d508e5aae8472f6f544b47688ef35423977fe8b2ce199d839b6bae6a23b5cf59f85c11cbaf4f822bae66cf08b472a11caa3ea8968ed11de6ae615c),(15,0x11114f08ba3fb4)]),(32,[(192,0x39b7a23a47d19a2271f05aea8cd1ca79d4472eed3d4472e94bea239757ef730668ed11d56ba6b782382d508e5aae8472f6f576f0472ec4be08e5d6b7097c11c16bbe2f823a475d8578239547da47c15ece8b77843c358c7d8c77744513910c5d916ec8875e44338452be5d61c),(7,0x2335f48b)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_25 : LevelN true corec_T 6 c_d6_25.flatten :=
  c_step6 (c_hints [(192,0x349f5a93eb167c0ab11333306001d9f30c549edd2795bdf26cdff4bec0f1b2cf8621670ff0f294e89b60c42d6a600040af4df4f3cbd88f8d3d34336c334d64266a4c38edf3c4fccf87ccc9e6477bb6b802d8e0017a84d09b213815e767cdddddafc75f8fed7e18cc04884998818c421101f6f893f3e1f673e1f99fce524fd53ce622226266668ee41dbadaf5472a23b3fc5fd877b69bca5721e1a425e1fe1e9b5d39323a8dafddcbd2d4ed0cd),(192,0x6e9432f43fe4367fb9e4f423ea1e047a03c94fec397d2ec3fe44120316091d67f92121212339aad939fce6dcb640bfdb39992cd4943ce7259a91048723844848ec386210824111111111b93780000000008889999999980013b7f4de0993b7d93dd37fdaef6b9c9eb27f84f727f09f6b3e0880aa0998818c421105dafc27d051daff18993d02401dc88567cd49a908cd5),(192,0xa1be1884747f8ce7ca7973f9cdb96cfdffb6733259a92879ce4b67cb56c5cfe736e5b277fedd559ce66543ce7318be29ee53f39f223e8a79a1ec07db9fc73f5d65f5ffd56cfd5029f367fbbe4fc239a1f047603eca74848db3fa7ff64740909090919409141b779329e94f0c5b3bbfecc121b779e25d9cfe736e5b33bfedd559ce66543ce729143aab39ec3862118246714f885228755764210485cdc94fd29e9cfea1f4079b9f473fbaacbb1ff),(165,0x3321d6947ee4ee4e03cf4f215823f2242424ee0cea601e846107fda0fd0203d2c3ac9f897d49fdf7c741008eba0a00be8250463b3e8551c43ae988081d7af36201a7b49fdf47a13bdf212c7047d7c21a3fc6c6188444733365bb806ccc82ea3da20be4cc18c421101791d9acfad0f53c958fc402c717d81ba9e302fb083fe3cffd63d304fd3ff89d6)]) (by decide +kernel)
def c_d6_26 : List (List (List Nat)) := c_fragments [(32,[(158,0x25a71ce896895e88a6bf90968e1130fcdb425a382d0b2ce8cc645a2271ce112bda239b7a2382fcd5466322d65e165b8e7459657a21e19c59363c63318d631a3d1144e44fee4510f91447910ce127866889c72bda23aad75cc)]),(32,[(192,0x397769e0cd1d116daed7b822bb5eeb77825a3908ef35519a39508e551f71dc11cbabf782cb3a33444f2f3b44705aeb5b833275912d6178f85fbc2dd7ce423bcd08eae7d54668e5d4b70668e5d0e7833472eefde08ed77511c5b512d6594334b2657225c590bdc893a395cc),(2,0x2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_26 : LevelN true corec_T 6 c_d6_26.flatten :=
  c_step6 (c_hints [(192,0xee503df4f8b3557fd127f7771ef1e969e46b9ee3ae4cff63d34f323fb8f640f8a38c9f5c93c2cf95fc2bfa0bf5733f54ea79e991e827e7f798fff93fb873ae006675d0579961d05798a0d6c708267f131618e93c25f8a75d05798a0967fc5fe613ae81b05ff862826042d13fcbb9467846de7e438066f416c7d798a1667eb3b31d73d41dd56e7fe18a1d55ddc8eb433fbb48feee103ef4fddf337a7fba5dc5da47c09f1fdc63fde4feeb9ddf37d93ebcb5bd1c704004693c09f911d020),(192,0x6672aebe99e8869a000909d60bd19fc991ebae370ea67816f7b02bd350c9fd5e7633c0ee4444434d009ff82040917b9640191b9f74c7dc4cf3eac7f096dbddbbe9f69f7fa7b6db6deb43e76da1f3b739f958c7fb7c3b543ce65d74dd3c1ccdd0ea3f9e2d3fb66e863cbc04b45d74ee3743471f88f7d3ff37b7a0d74d0cd111fdfa7ca3de8bcbcdd0ec3f843ef09ef4d0cd3d2c3e479c19c9f94d7e63bf576f991e6c3ce507723ecca49e5dc7bd8dbf7777713ad4cfee),(192,0x967f130818cf78b3d337d79d606e8cde0278af3081a25fd777767b3d9eeecf1a93526a4d49a93520000009000027b7cf3f33dccfcf6ef3667e5dd7b75c2cfc999e6a4d49a93526a4d4800000240000ce723bdbdbdc8fbb23e1edd4cfbd3edb6dedee47f1def86838dd7b93c30089dd999cf71a68000ee004c9ec8807766771a6a52647633ca4fe33fb9100ee9f9e0cfc),(192,0xc9679ad534dec372d666359aa69b69a0d069a057abcc967e713cbdbd637899adf36f9b306000aa009629ac6f61b9694d34d34de34d06834d6ad580cece36a6b7cc270200356ac067671b53542f8af0e00314d636a6f1b9969a510de69b6801101a0200629ac6d4de3732d34bc1bcd36d002520d06803898a8),(192,0x1c584d29c263a883bd0ab008b323d7bd34df0c300880243d7b4067348b30d9b3dd0e69b680323fa0340401eebf863c3081a25fcd9e3c3661be18842c7f8af77777756bdc2b408024cc40c62109c8073559ab5ad6b5ad6a9544ae657c322ccf8cacfafc759967b7c6c95aa4a8e9f195791d9acfa97bdf4a42e6666e66ceceee36a6e85f0a9daacf8a8),(89,0x13d788bfa07a45f20085504cc40c6210880897b725edc889271a4e338c9075077065ddddddc5dddc5dc49c269c2683a83bd567dc9567c9c9dddd0abeeee2e)]) (by decide +kernel)
def c_d6_27 : List (List (List Nat)) := c_fragments [(32,[(192,0x134e44705aed170472e9eff0664eb2259055eb0bc7c2fde138e7211de684766bd54472a8ea33472a11caa3efe705139da239b6ba90f8239547d647c11cbadb782fd9c84779aa8cd1da23a47d11c16a84728bba11cb55d08e5edeb97043c219cbbf6e0879761dc),(10,0x8e727e8cd1)]),(32,[(192,0x519a39508e551f55dc1ad1da2382d7566f04b472a8b2ce887866888670888a7844af688e6de88e0b54239747423954742396aba11cbdbd1d83ed1cba50f825a3954472f6f425e0968e0b5510f0d631f68e114af844453c220cfc23cafed11d56bb45c),(6,0x8ef35)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_27 : LevelN true corec_T 6 c_d6_27.flatten :=
  c_step6 (c_hints [(192,0xe19813a8f6ba8e8c030631084414c052c5f36825040033551b317cd2f2ae69b8e7801188e0d010800860820afea0d1cf043d63f90705e3f2efc10d58fc404317d81941425405008618a0218c73c10c3108b416afbb3eb50e3ea81cfb23d34f303fa2fd655637ffc9c7871e6c7f73a9e4479f1fde3fbfbf3ffc27fd45f053eab37678aaa4eaaebe3ecfffdc89dd5e457fdc47eeeee7e3f447f70bbf04ffeeaa),(192,0x36aa8d345034daad540cace36a8c9d70ad04155aad701959d5c6d56a5fae15a1400340766d4daae3732d349cf90de69b6800a3fa03404006d76cda9b55c6e65a6cd1c55734db401c1fd20d06800dad4d34deaaebf9e655e3ae11f347a8a84fffaba5f1918a1c67c50b43c9cfa8c8c0621049fe32290725f41c01f4310844ff1dd9cf1c5fe),(192,0xb2f1ca7c8a360849f905638663fa18f1c298fe87e4158e1237ba127900e1b26f320ac715ad7e3ae6b91995c194aa44cc40c63588435095402b5d5555d5959d5c6d55a5f633e281af1a4ee6d1b5c6f61b969a69a6d4da9a6da68341a6815d5d991e5e9b919a64ea18002a80240aeaecc8f2f4d1c59a697ea2a0015bd0383fd56ab559596d4da),(192,0x198f839fddeedd2e439a5e5cc7f76eb71f3fdfd3ffecff99ff2f5cf1c3e42e9721fa9f9205d0ae78e1f3d1bcd0bbc817405d641807481b7f8a63e17420340ba3d0f0ba18a05d1047f21171fe363743d746c6188424065f1b4740088a30802631e02518fc0c422d0dce7d89fb1fc427fad7ab75ad6ab47ad6b5ad57511fbaa847d5d3fea7675e73fc4f923eefc6c59cfc8565e376bbbbbbace7eeee96ef0ff9731fddbb047eeda7feeed9eed58b75a9f910),(160,0xef5ed81d9a6f661af97e55734db40161a0340400debd860f4f8a16c77cbe2c330c314161813e7af9e924721d03e791379a056380176dcfaf5fdcf5dd8d74201560139cef6eae7e47739cfb9f9c861f9ccce48b39ad5e747e3dc5cfa35cdcf575bb9f527ca2ff91e147e63f0e7ebc7b5123d57511fbabdc7eff70cff853c2cdcccbd7a33e2864e8f9cf5cdcf5d1c107557216fae7cbafe8f9cbb65f723f34f)]) (by decide +kernel)
def c_d6_28 : List (List (List Nat)) := c_fragments [(32,[(192,0x19435f5116d7ed11d23ad3ba8cc6239551f511cab2fa8878433844453cbc3a88e5edbf419a3954668e5d2dbc19a395a5e0cd1cba5cf01e79198c4b585fb3954668e19a23318895ed11d57a239b7a33444705aa11ca65d08e551d08e5aae8472f6f4f3825a3955dc),(3,0x11)]),(32,[(181,0x5539da23a76b55d459674668ed11c16b14f519a396e5f510f0d6332b8c8b1813a2289c89a72271c8a672219154e7093da2384755e88e9de88e11d93e88e91d7b6a23aad4e5f511d3b58d7d44764eafbfd4472c53ef7fa88e91d5a1f5198c47294bd44705adcbf4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_28 : LevelN true corec_T 6 c_d6_28.flatten :=
  c_step6 (c_hints [(192,0x1d5c6d5015f813c50813c504142ab55545acd5105f5817c6a28348a029050aad55431e8e3d13eb74f8aa402ab07f97f0671d4200c0c7809ad015fe7d1c747182a080527cef45becef22df231bcd18326418301478c1fd1fc8380c1a0e0efb8c1b79a0c18563e306141a0c18963e30618a0c1838c60ce3418302c7f0603108b401dd983ebde9a6d86100aa009),(192,0xd9ed17f2d9e9c80377421444719200808876670631091772040cd5a8bc1104012b9996786310b32040babfc2f1f98fcea7bd5eaaea3d7bbacf263ea07d1efe79faf5f7bfce3da2fd89f6d3f38feb9f5a5a99fc6bf3f85e813baab921cf13dec2f62df22fddeedd2943da5e5bbdd567e31f903f0f7d3cf97adbdfb72f5efcc4fd69e9c7d5cfcd2e4ce7d7c8bf8b728e5ed2f24543a0ee5d19ab530d86602aa240103188599020aeaaaaeacac),(192,0xee8a3fa30f0ebfc87f21f28ff793fb96b79d7fba31bbd3afc693775ff551a88a5f1eed63fed7d90fc8ffee0c6218843188015f7e1c39adc93ee8e731ad6aa2008e72deb927dcce3b38e067218c4009e863cf9ff10c421a6bff07c4393633efc3861c9b12b6b4317851aff5e7f9627dba1f6fd17e728448954833006310e706810107df26adff19bbbb5ce7299884010cc018c4391f7e810204aa3e385f4),(192,0x8c6dccb6d224da94da00bb739b47afd6daceebf52b63512b5bafdb5813defadd75fa23fcd7ce0fee3dafd9e2bfac31faa18bcf4e0fee4c3e3af8a1e287ea3ffe4f98bf5af863153da1b42a9b26bf86d7c31b4368518fd9ffa55af862f5bb52d0ca6f1afefbf16186375bb43687d27ae4c5f10da1a0c42cd7ed0d06a1afc43d6a506bb0eb6188a6d983687bd7d9d10f75a1a0f557443686820c7eba5aff76d6cbaff76c1fdddbaf67f4ff74bb8bb60f),(24,0xc4d885f0f87210e1b5acd6d6b6d6b6c6d)]) (by decide +kernel)
def c_d6_29 : List (List (List Nat)) := c_fragments [(32,[(178,0x195c6458c7d8cb774708a57c2253e11114f08f2bf688eabd11d3bd11d93aa8ea23960ffa8a27395e5f5134e7281ff5138e72f4bea04e88a67384619fb44764eb84f5116d7ed11d23a8bba8878433965dd45539cbfbfd44d3e138f843c458c09d1134e45339cb55f4)]),(32,[(188,0xcced11c171ee84748ea1e8668e23fe843c219c22229ef2eaa2ebd1da23aad4cba8d68e527bd4cae8e5c3fea45a3971ef5154e7444a7d1159f211d3b42a9ce1129f08acfb4474ed6b6a21e10ce11114f2e8ea3ed1cb0b7a96ee8e543fea21e1ac916409c8d68e551f4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_29 : LevelN true corec_T 6 c_d6_29.flatten :=
  c_step6 (c_hints [(192,0x7186aa23b52f9a1a9a1884d36a1358d884d08068579fcd0c426e4f3f84d34d884d094250c425c01be1294b10943fabefafd6a887d57f5f743fcd7eb59b5bffe243d10ffc3fdc317d5581e8a7ca1f887fe3fc14f7d5f7d7c35551eaae0d463138d9afb31a6a11f86bf551139c60463dd5e34deeaa9f5993ee03ba31eeaf4dfff491feeeeeaae243ef1ffdf47c307fe17a3e67ff847ef4586941de90a435a3ffa343168dff60a423eb2),(192,0x186235ac4d36ab70fd749d5dc7771c5454436d68fdc1f1fff0c4d1830c41b6619b7efc587bb69c1fefff0c4d0bb8c762b9ff20c0bf0ec1f6fff48c6f7f3229ff20a42c063ddaeeeeeee0dfdddd2dd11ff2043fbb749b7bb987a8dfdd583fba507ebfff7453ff76ac5bb23fe441017e1983e5ffedc37d252dfe41aeff089d41bf8c75c3fdd87c3c1183f9fff387f290a427efc3879aaa1f0e42276b5b6dadb6da1ccb7036c6aa31cc88636c421b4c9da81040df0d443551),(192,0x69b109a1ff7e1c3a35f137f7c7df1d1b7b37d88fa8bf861f3e7faf1ed690faae843fbabf67293db1f19be4c7d20fb81f183ffffe3ffcd3fe14fbf9f41e26f80c3c1887aaba20fbfffc9efe37ecb769be953acdf88df337fd0fef3feef76e90caee979021fddbaf662939b1fe9bf8c7c20fd81f303f7ffe1fffa9fff67f7d769bee5b8406432ba8ff9442030f81f3fffb1be171bf1c83fbffe1d8e2176b5aef8f5ad446fd6b5ad6aba10feeaab6ebaebad61e637eaf07eb507d7ffeaa9ff5ad631da3f347c8af0f935f16dc36cb0fd1bea87f41f9ffff7ff94ff5f5e46fc571661c4d36a576dff3c3f8d7cc306dbbccc37f7e61bbcc341f),(192,0x1878db8830e83f8b0d634a663183b2df032987c82dfce4d09a134d00000207fdf9c96fac694cc60673938df63758dc56ff2dfc9c5e69a684d0a91c0002e5e000172f00a8f0203fe529e8f2b9bf30b7e0f79cfcdf00d09a134d3e3c00303fe40000c800007f03de72f37f294f4794c3e4e2f00d34d09a1000007fbf342684d0c426d207f131bdcdf3426848d884d08101fc1a134268621370000fe0d09a1),(151,0x66ab6dfad6dfab11462cc94b358af41d6df6edbe51f7c9bb7fc397fbe74b6ff4f5f8f442b1c483598bdc5f504fabd5409d7b81304dedf891f04cb0f82748b04eb8fdfee8f7fdcf827b6fedb8be218f755745fa1dbde2fddeedd20a7e9796ef70530a776fc299dbfcc3e14c91614cb8f9fef0f7ddcf8535b7ef17949357f4bca2fd885fb14c5d0611a3e71815fbe7f0a0fe0fe88782195bf953c4b18e138e23061)]) (by decide +kernel)
def c_d6_30 : List (List (List Nat)) := c_fragments [(32,[(186,0x8e57bd0cced11c1684f4238fdd08e2d7a11c82f4239b9f42cb3a33470895ed11c239b7a2382f8ba11dc5c4ffa11dc5f8ffa198c47107a11c4cfa0f67688e0b90f423ac3d0cd63d7d07b474668e112bda239b7a2384705d8e84758ec7fd08eb1e8ffa198c476cbd74)]),(32,[(162,0x19a2289f36f4476fb85a11d05e4ffa11c239cde8474efb5e857b3a2dde10f0d631f631ddd1144e45d916ec886708a57c22229e16591992bda23aaf4474d7d1111c63e88e91f459670cd60bf3433188ea0f423b6ef4239bdd74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_30 : LevelN true corec_T 6 c_d6_30.flatten :=
  c_step6 (c_hints [(192,0xcb0aa0330534f6e50281c87264f39ed3f394ca04c8b739c916725262e28c40eecab8f9c3bf9cb65b35cc6354ff681930f39cbedf3dbf9aaddbf44c73deef1dbf36db62a92eaf92553884e55c76c80186553884cc1cf6fe8ee8efe739aac8a10312e3c0e313f5c93019c7671f259140b2d90180d54e21392cb474589314a7ebcedf8914635510e6049a741a0d0710c428101c683),(192,0x5b18db01bc8d2d44b732db3bf7ebdb55a77e3a1942efa76fb4aa5babda5a1c6bd7a1c1cb6da5cbbf694b6a150a91894a852a5b6b5a8ba8c6bba1f4ad4a42d0e2d6aeae9aee8569f6b438ec1c516c1e4ef82202a81fefccddbecd3a0d02817f59c6718e9e81020ce341a0c00f20aa88660c95f6a0503930d020ce73c77d9ab9cb6599a3166019b39583b09df24fbe4cddfe53b7ebbed1ef3963bec1db),(192,0x1033546efd7aefd588a314466ebbecb77cb3ef93777f94e90ef6bbf6dac5dbb592a913312d4d7f30df6db6e40406d0906f23b6db5020b45b9b72488495485cc53be52aaae52bf3f82841404873a7a040521e0efabbf99bedb6d69e9ed624424cc40101c0df868105b6b223155126625a5d0df6db6e40406d094b6db6a04168b736e6db52ef96dbedc2efda7dceddb6da451),(192,0x5ac5b5adccb4ab695a5b6ddddf6e7252db6daa1db9b7255b492a85aabda18d31f076cfabf271ef453be18a0fbdd4f797bee3a60f7d077d77ca84c52d66f07be844895483fbf334effa1d0683017f0101e0de0f07ba7a0418341db696d7f5ed45db50aa893310040583761a04052966ffbbe99885544c88c03fe7f0101a0daeaeae9e872b08ba8174065ad4bc7bad4eefa5550910a7f7e6540406b54),(192,0x88746fb47f263a4f4e8c9ff43b9bbf10844e4ac43690cec94989ffd977e212dac5b5adaaeb732dc4bbf6db69430f6db6e7252db6daa1db9b72949d6d57645df0c5d57b6df8bf067aa526c7ff5570636ab9bbf416e26f24fd5d0831f2dc12fdd419c19fee901ae34fcabf7ee73bf147d46f96aeaefeb0f875f083c08e21b08fe3cbf87faa3ef4f7c3d08ef87841e6e7d1cf825e5244df34fc90937a11aafaefc310958b936e15bf35dfe0bbefa7a2ee86b910ec6eff59df423de9a77fdafc42e27f8cefa7256213d3ed),(154,0x3bb8f5a8b898f69ab322d2b5a3ae8e24f7ca9efd3eed5fe7dac3de96ddd3259b8de83876dac5b5adccb4ab695a5b6df55edce4a5b6db543b736e4b6b16d6b6abadccb70aefdb6da5d43db6db9c94b6db6a876e6dcb62ff17d447723b819c95feddfad27ff7ef5471fedfbf779df4a3e637cd0f6efdb0fc75f883e08f21be8fe5c7f45f6a3e28ff87e11ff0f883edcfe39f4c3348cff61daddf)]) (by decide +kernel)
def c_d6_31 : List (List (List Nat)) := c_fragments [(32,[(145,0x823f08786b4b2458c6ae33a718938cee78c09d1127b9134e4501e45f5c8a67229f72246e45539c3358afc232afe19acf7c220cfc222afe11fbbf08b2bf8479efc23d1fb466b55e88e11d05f44708fa238474ec2d74)]),(32,[(141,0x5967466b08786633ac6258c445e3917ec886708f43f846d5fa474222a9ced27a11d74f423a35e8eb1896b2ce84af183cf18cc8cdac8cfac8cd2d6144f866bc7c335fbc269f09c7c2faf84bef853ef82d74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_31 : LevelN true corec_T 6 c_d6_31.flatten :=
  c_step6 (c_hints [(192,0xe17e45b17f3a4840fbf45fd06e4497d4985f95645f95f5bf9fb140bf2819292f3b5926f36be7ec559791578653acbcfd8b32f2bec0f436556d6673599c87ee57d6327e12be9102ef9d4fdf8de62a4de6ca4fc12b1c8b2752a53adc4fd0a74afb032c4d38d6b323b23f7d51fcf2f7edaab6c7738fedb6a318c0e37e3c0e269b695b51897471bd22fbf4fb9a3f3ed22136ee970717bf9aac98ed51fe7340084bed77898fe120fd0ff92cd0041c3),(192,0x67ee2fb93171766331e9defd557de85d3f76f3085e3f722cc66ce6a90f7c35f70dec7f01c17c4bf32bd9cd541efeb0dac7fee008b319bc35bdea8c373a89d2bf39ae657b3d5599dce5108b319adb6a934e0718a529a703505d12fcc296db6a9fe703ee8c5297f9c0f33b3b32bcd97f05efeaae03de9dffdd5bbdb7ff1311486fdbba27f2c4bfbefd52c3267dc25fd61c58659663d464b284897b7df28589915c5fb138dfce52),(192,0xccdd55c59859d47b47b95510c428106caf6a2718df6a2176eca2731eb9baaaab3abac9f8628d7f49f84c0bfff3ffdfcd564976c32cc801fefe5544310a041555990ff39fdfad5f77aadfbe594f258fbba224ee5544310a040f075fbf6d55a4fd626596c63181e5544310a04193f7e1f7a297dcb35f83ee3bbf42fdaf7fbf7d7ef113f02f085dbf797ef22cc3d7c3931516167ef6af4bdf2fdd5f72),(104,0x553355575556651defceacaaaace798f6cf7eea07ecc7af873de262aa3d3d3deead7aabaa09f777552c1efbbec9f8c5e247faefa4fdd4feeea4be8ab328b881ff463cf7c38e18fc1fb01ff2233df6f63846e6)]) (by decide +kernel)
def c_d6_32 : List (List (List Nat)) := c_fragments [(32,[(160,0x9c73b44736c6ba11134e7393d08e1af4afa11d30fa1659d198c09c622299ced11c239b793a1117d73aeef423a55e84764fa7fd088a7dce67bd08891b9cc2f4238eef433275912d6178f85fbc758c4b470b85fc253ff8c7423b7dd74)]),(32,[(155,0x11c17fd08ef3fe83da59d10f0d648b2357274e409c8d6332b8c8b185ee31aba3849e1137bf0886bf0445fb44755e88e11f4474edb684739ff42cb3a3347688e11cdb07742381decffa11cf77a11c67fd0b2ce8cc628bd1c35d74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_32 : LevelN true corec_T 6 c_d6_32.flatten :=
  c_step6 (c_hints [(192,0x66dcda4e7f2d97b97b7ad52a93325f6a62ed9b7f2a9d999b2cd7b7b5a94ac5b5adb72dcb6d22da444120ec9fcdb9f63f6b56addd9d9d92b6b682bfd6a4440854ad2ac6255b431a9549992faa21356a118b6b5b6e5b96da45b488ad22c93f9b72ec7ed6ad5bbb3b3b256d6de17fad488b24400bb83fce4910b00ca0398f10c42ca7ec1ff51ec17d020),(192,0x2aab127591189108088621071ff80190001900187f6c8b2f94e777c9313b54c44d918e550b4f0381c0e2188502092703aaac8a69c02f10ff3559649de1ffb6640103caae69e0710c42513c93408249c0eaab322a9bc6743ff6c44caa81c0e218872279d40808b3b3b9989888a8adada4eff553b669fcd72cc97dad96e5b6b54ad2666b59adb6b6aa9f),(192,0x15581bcd9a1faeaedaee8cd54d98d95580645afc43108600002a8a1fd6aaab9ace6556abfd4abfe6b4050aa22ca43faca54e94e8cd6b9ca78d9c89d19ad53653cb622601992710c422778000015165f2d9cca796a75f24c09deece6ab35ae4545466efad6bdd51519cb646530c276a9889b1132aa49c938862108dcea04),(192,0x15686afa51bef16db6aad296d89625894a5e894b14a6fc72db6b5b101c5afb16b40603bec6577a4899a76c2fdb00c401354ca21887237e1912041dcc88d8323339331221886b5ecf679020e1555d555ad78799555aa5225556656dee2a58e49fe7b14eda1fa5560e4e6787e8ba8d6bba55311360195510c4291b78fe227e4bfd020a),(192,0x1132e1f170a5cb6d2a0bf315e5296314a59b2b5cce6aa3ceb5bbea062b9f76739a7bbdcd59e7629ef89f776ef77777177176ef4b5fdd2ddf9dffba947f6ef2eff6ffddc8b7dd59e21bef1b31bbb33999b9b9b77766227f9dee6597aba33993734b6d68c5b0368732d8e644b6db6f5b6c4310da14081be76d51c3f2d5556dab732b6c6a31aaa4d26ab397f9db6ac3f),(140,0xad6b5c44c2aa25dac4310b86e1a04052e46385544032c4310a040ea77b7ad9660d7eea71e3ba9deb356acc52d7bab5ead7bab55c09d6a3bbcbbfea7a5a7d55778effae666771172b9f6b5fedde4d7f28fe923c3bffbb1d4ef73fd7bdce58d7c17f7ba7bbd56bedbbf1afba9ba981907d87fcf6666f72a7b)]) (by decide +kernel)
def c_d6_33 : List (List (List Nat)) := c_fragments [(32,[(163,0x289c8bc722fd9c3345784461fc23a0feab41ed1d19a3844af4174238e1f41ed61659d198c8b4440af3844af08e8cae311d5cf41ed1d198c445539c2253e112bd3b417b8c4752de84765ff423ad9f42392ffa3ac625a3a6ba11d17fd74)]),(32,[(144,0x479efd11f7bf447a3f466311d47f446affe88cf3fa04e88a6730cfd112bffa2222fd154e567c8668e8cd1dd4f433474cbe866447466311c75d0baf233187b58596746631128fd095e3079e3198c6b19d6312c623aad74)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_33 : LevelN true corec_T 6 c_d6_33.flatten :=
  c_step6 (c_hints [(192,0x15510110c420000070f37f7f39ac2cd66e37c9672b240719eff778adf2c55cc8df25b1bf09870f157d9ddae7d88985545d8ab8862140838b694b6e5b18c4b85545c52962188502004397252e732002e155100ca52c4310a04052e22615512e9621885020e8c6b10f7c3fca25528e82b5c030aa8b29d621885020),(192,0x8df368862166ad789deb2040c0a5bd5da9def6f789e656b7a6198661a218761f62e38bdededebf6ee8fef4fb9bdbdf0ca4d7227bf7b7a6aff7a64d32344bdcc327919e9de806fc2bad8f449f97d2c3b39f05e8cafbd4c8db379553df4bd73dba3f4adef58ab8d1bde91c6f4b7af43a5f76640d1fdd9b3df67bb3200ec2aa2e3a5f1b5f88621913fc81064dcf228ff39cce66b90339cb87fce23f17bf94aea270c1b9e72cc7c44c),(192,0xaace7aaab3bac0fd55d4bbf845ff888e00c2fc297b9ef227905e90bd567aaab28aba2f785dc98fc54e31ecebf10b92f909fe5139d8eb47a0eef73eaac22ccaacaae98be2188488fc810775556570c2e78ff961fd138c6fa90bee3faaca24b1fb1772adf99372e14bc29d7e34d7eb84d1e81a7dbbf3b7b1fdb6e5b96d6d8c6db4d36d4c7f2f7ed0d75147a30bd81ef95bdac55c22df697471515d2cd806155120),(192,0x51577faaac15d4490c7aad55556b355c97d2bdf36a956f8e9fa2d3e2850aad572133e6b9aa84bcdea9cda9b54bd7cdc9a3cfe0000000000019aae4be95efe25751769f19cbde6b9aa84bf329e732ab003726db5f886210000009c5eab55e7bd5e1eabddfe9ddfd44fa5d3f555558ddee755d5cc66e477f6a9d06fc69fede3d09fce2f5aaaaaaa22a23df32aad5fe955fd14fd429f),(192,0x16611611656744310a041810e1462591c8c4310a0418061221606f7b898910c428106a9f87994f2ba07ae56a2f3b62a1f1aaacbe33afb40c030910865315886214081b99b0b8b1b29ab319b99bbb2b386a76886216a27e8106560b1e8c1fe003fc8aad55516adaa14beb5efc6a351d77fa41a6a8db6a852fad7bf81aea),(99,0x2441c8c72b58d4606ad3c0e070388621408249c0f0172e0185545929720060a8140a04184c0cf405d89fb4bcfc2fdb00cce45081cb4f0340a04627926810493fd3e0724e07032ca2a22c2)]) (by decide +kernel)
def c_d6_34 : List (List (List Nat)) := c_fragments [(32,[(150,0x12d65e138f84bef8411f8441e19f5919a591272458c6ae895e8cc622277f45139f17e8d68e2bf447affe8cd3ebfa33188f1dfd134e695fa289c987e889bdfa35a39efa220cfd11047f466af5fd198c46d6fd110d7e88fddfa335cafd116bff974)]),(32,[(139,0x258c43c2817f07b18aa7c219ce88887e8cd63ac625a295f466bf5fd11f0fd19ac97e91688edfa25afa3358553929f46ae88dffd1993ac89647d916178f8401f85fbc2ff7c21e3ac625a29e8fb58eb59657974)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_34 : LevelN true corec_T 6 c_d6_34.flatten :=
  c_step6 (c_hints [(192,0x4b1e2188794f946e13feb7fa041dd24ff891092a93b8506886214083b88897793166511c671a27770a220dfb81101543b9293a21885020e513fdddd88982a81bef92957c9c9d10c43dc81077022188995aa524ec4310cc4f3a8101106ef262cc2a2203bb8b918e06a83694b6c7a25e2c4310979020),(192,0x4e53a345dd1228c6aa21a0f44310f7720d02068863d5d1e8e218df5c0e64fe37d9f1cbc52946251aa8f70682d10c425e408088a4c5994518f71a6f25177211225520a1d10c42810776562b1e849fe743fab204eae4e4bfdd806255266df7d91c3a21887b9020ee408ac7303a93f41f3d13fa11260195a8a),(192,0x3bbab5ee4e4e4e18ca5aaa978a44b5b978a5294bd12c4b1495254e78e5aeeeeaaaaf77771174e1fb8f7bbab353ea5f5eb8dfd31bc3dff65fff57dd6a97d7a7d7f10ae29ff92fff8f7bbaabbbbbbbb10faabebfdddddddddd1c7d55d9fdddddddddcd87b81ff17e29e554bbcc7fd2a25dfd5fe8af5452db8e5b6d960f7727f92babf2e62589620a0a149c19e5509de5e6aafc6b7bd9d5cc316195487d5be4757),(192,0x134fe15fda3649fc880dd049c32fddae5cbbbb88948f921c69ffcbfd46f13f911572e45dc507f87f2eeee2eaee3deee04fbbbaa55e2e2ee9c3f7757711f195fd2fd17fe48dfb2ff9a4ff21ed2f7b3f8b97197fd93b9233f258e312eac7e397b06afeefc3109dca19f924ef442ecbdbd9724fe1088f4f48f4bbbbbeb72e222222dc5e016cdbbbed70f55c5c677a6df9d1fbd6ea67d6b555eee223adfbbb9e37f2c6feead7b870e15ad557bb88b6b7eee),(192,0x51979755efe0a7cd8fe6bff31fb56e397eeeeeed36f7706fd6aeeefee0f2ebfaa7f6160cfc3cfc03f4e7c3d7b6713bc832f2e933ed47f55bf65e547f3160cfd6dff7777743d7bace7cf2f89ff68f433e80f847f223d23d222eeeeeefadcb88b28f9a6e32fb1befc7959865e197c888bbbb888888b749b66c7dd2222eeeedddb3d63ee91117777211c08e4c7b23eecc2e8cff77e3797777111b4feefc8821393e24bcd3f24bf1c7f5dfeec74f197eee6ae5dddc45ad3bbbf222cd5c8bb964fc92e34ff12f871f577fbb90bc33fdd5f5e5dddc45a47fc97),(192,0x88a5456dbc51891771a6b3100480221efacff3237c67bf10b86f0c6c9c42cd5aa30464043c33ca522f1de545ddc4719c6448845dc42cfe59fd1798d57e51bdef86f30c58644459ecf1111111ab539a437c8888dc9bc0000000000004593bca8b3904dcb888022ee003c6e6afc802cd416fce508aa77951777731311351fed3467f4eff5a7db4e19fef9f4db26d94ef),(192,0x3aaab2b1baaba21887aab9020eaae24422d556560e7fb9efa886214082b1017ff355cc92215680cace63e6a2188400002ad1556aa0656731f3546f7e21884daadebe000000dccc59d84d9d47b47b8dccddc7bdd8d58d8ccdb68862162e7e810111eb8ef2a2cc2a2258e312cec7ec18d8ef442763b04),(29,0xa4419ffbdaeae205d52fef47e12b52ccac2aaeaae)]) (by decide +kernel)
def c_d6_35 : List (List (List Nat)) := c_fragments [(32,[(134,0x7da22eff784f7ff0a11fc1ec6269f0819fc2e17e15dffc3380fc2797e16ebf88b189c7c2587f09fdf0a23f07b5f5f0b35fc3399f0939fc23bff83da9f7c2dbff83da46f8551f8eb1896b7784b7ff0a6ffe116bf8eb433974)]),(32,[(126,0x4cfff0a9ffe127597844fff0815f858fff1d6312c6289f0bd5f85acfe1473f0cc9d644b238be447fe489d77844afe143ffc2c57f081ffe122bf86b18fb445df8f854cfe148bf0cd3df0beffe142bf86b5fb3974)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_35 : LevelN true corec_T 6 c_d6_35.flatten :=
  c_step6 (c_hints [(192,0xc094b109425884bdc52950205265acc65ffcd573340314a08162eaf85f3de2afca54094254094a8508540a4c8cf2a93296a31eab6b831adb489d5d5c12b5a446ad00949cc7cd4431080000518d44a8b55555958dd510c4345408091290abaaaaab2b1baa21885020aea8c663b6babb52f0c6b5),(192,0x636c9fd382720eed13fddcc07e23f82214d559593b56f7e2188599020763eab3332fa4e7f5194f21313339ae7060ecc4310e693fa041d9a6aa22a5c7f4cefecc0335665635556ab060acc4310e6a94812866b39a4464242ce7323338221887231a0c8ca0ece739ce463acc1e7f51cfeb518b17a2512e2e14385),(192,0x2a55aa104240454d54455b8fd3488cd59958d555aac4c4af7bf1a88621a0d193ad69020a1591d22301898910c422b4000050028abbc17de7f5c03bdea86f502ab4d5c062625744310d70ad00001400a226a6032b258f4ef7e218868faf8600002806ee040bbb0e974cec4ee88621),(192,0x56ab4d555ecaceb6a915feb5aeaaaca5692b80c4c4ae88621ae15a000028009d4802524b1e21884540000accacbeb39fd50892980cac963d379c4310d1c618000045db0d060ceec4c4ee8862158dd868107726621b2e0811a5e48c8d5ac4310cc6d750205d5d401088102eecece88621),(192,0x16177e7e545a6aa2db9595870fead2db56d555b727eab2387db101db10e072db4b6e4723d6bb4f6c4310dbc8101876c7323febc241274bc8a58b45ab5b69c0710c420301a041b180e9aa88a8f1fc62cc9a66905a0eb32b1aaab5591c8d5b5b6a218868356a04064ed4224a6aacac963d07df88621a38d99020aca652b2fa85ef9ff27f469da165e50b9f3f2),(192,0x56733575b55037d78faaca1125355656797fd67df88621a41b3204155a6aad5626255b510c4341ab6b5a4082802a202aa9aaab2b1cbfe93efb344310b3204071a0e9e57d6a99aaab555cd60c142aab35b6a21886839aa5204a19ce731228d3556565f6a3efb344310d20d02038d071e85c605f9caffe7fed3c4667880bf),(192,0xc8f1329999a1423f79cc8cce0c8fdf8e62188721ae7394ca04c8cd739e0bf9ce523fd355116567335b55cefeda7eab36b55b5d96e5accccc160d6db6d353f9b736d29f96aeaecbdcbd66b4b176edbfb330615adede94b6b55b5d96e5accccd6b356db6dc53f9b736b39fcb575765ee5eb35ac4bdb1afeccd966ad6f6f4a5a6aaaa6ac),(192,0x1555aaad713128befc4310d2041432b5599555aaae6b060a155598d44310d05290250ce6a31e6ae8869139ab835fa0c2a2ccaaa6aaa66caceae8862140830368732da8d44bf76e47236cfdfb6dadb6c4310da1adb6da8105a64ed327832332f692933f77b898910c435cd7354082f456b91de993),(116,0x215122555355565675744310a0400a880aaa6aaacaceae88621408303b7853c5cb44e4ff31b5348d33f2b5599555aaadb591c8d46aaada88621a0a5204142d32795aacc)]) (by decide +kernel)
def c_d6_36 : List (List (List Nat)) := c_fragments [(32,[(109,0x198ccae4bf726c78c66322c931e468f2332f72336ae4787c633e9c906f8c66325ff8c3da4e4663361f19d632a1f1896fb2773c806f8c676ee4eb1896eee4d7bc82ffc61ec604e4a7bd6173ff3974)]),(32,[(109,0x199ec8d69786717898fc33e9f07b49f0cc27c6c7933ff91e1f241be4037c89ffc91ffc9ecf207ff228bc9effc8cc602be3065f18d6477fe45e7c96ffc86ffc9affc8d7d64de7c8d6964157915ffa3974)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_36 : LevelN true corec_T 6 c_d6_36.flatten :=
  c_step6 (c_hints [(192,0x6627720cbd368e11044ee5ac7400212126534ad06f1afe2188400003a3c175710a1d45a1b86310c4350883831fa0aa4aa12148b545cf19f2b8fbad6befc4310d4754080a3ae53d03e56b94c608f3cad404242aacca7958f3ac4310e93a8000005151556653caa3eeb10c43cdba8000112a28c6aa9aaab2b3aba21885020),(192,0x21428b07730dec3005151179db1f1312f6f6b0f7b10c426198600000b0c022222222cececf6788a21884dda9cda1be0000004503b902042077222cece1cde5c4510c4281002a224a4a2cc13f4c9547452c589946a34458b132a8e8a4285b8f440301e152006306172548223da2a85e329dca32fc1c7f171bfea7d3cf0c62129dc8d8f838fe21),(192,0x5222cecee2886214082218845b7d38fe212241dc909091077222cecece78a21885020408105f1fce7814949898910c43500002a0015bd00a3f814949dc9c9d9cc4310800003b82151004848459d9d9cc4310800000b8008485fdbc4bfc4c4bdbd60def621884ea761be00000c8fe5e0bd0b3f61df39bec3),(192,0xc34083394eb2b33830646735cd7310c42810673854550b81fa1bfe32b7c181d27cf222c2c22caceee228862116de31d020923bb1c88a4848485222cecee28862122ee4083bad5da2a2b71312d4b6d2dbd9bed88621b6d40808881022cece8862141a0d020eec80e8a8b060ce621885020222944a251),(192,0x443414a40942ab5545c0e06912f8d4431a0a04155aaaacacfaff40a05020aeaaaa4a4e88621408088a25122cace8862141a0fb902022242422cace886214083b88881022cace228862196df0df408054fb9fff75a03acacb72391b636da5b6b6c4310db6a04053b5dacacc4c427dbc3fad621884c3),(192,0x347f21be6bfac59dbf869f0be78be3e48e1cbf27fba3c4cfe03ed1fc802183b979d8ee52cfcbf4c09fd86e21ba06e9affbefb82c5dfe74f800bc541f51fc888b3d9e2222223771668dbf91111b9378000000000000a312894a52293e9fe3f80ddbefa0e315f1d29c819190e7f9ce725cf06f98c72323392008555154aaf1fd125f5ab7e850aad55571312b12f88621a40828556aaab583050acc6a21),(13,0x1d8f9b63a13f70dc80204454b)]) (by decide +kernel)
def c_d6_37 : List (List (List Nat)) := c_fragments [(32,[(140,0x3da89f4664eb225abde8af7e3e8af7b5f457bfde8af655ca165a68668a2bd0cd1f07d0cd6165a37d1993ac896b0845fc2f1f08bffe17ef77a335c8fe8cc9d644b22c2e67e178f85f2fc2fd8f466b0b2ea7d10cf974)]),(32,[(185,0x969a7d19a2afa25a71ce512d1d93a9168e423a77e6a0cd1cb86f82bded72a335b5ce519932ba3908e6debba8cc87b585967211c16c5d4668e437d44736fe9ea33471a3ea3321ed6165e154e7444a7d112bd1159f211d3b4239b68470596d4668ee97a8d648b596574)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_37 : LevelN true corec_T 6 c_d6_37.flatten :=
  c_step6 (c_hints [(192,0xa7ea992fae1f6efeae57d6aa65fd6aa8355410d7556c3fad6ba8341793f55497e70f377f47b5aa697f5aaaaaeaa32ff723f5647eab95fe995feb5a4e3eaa81cfaad534bfad550aaa02baa861f991faac57fad6ba850aad0042a8ab355ff7e8506b5f5aaaa2a02857359aaacd550a19cd56ab9a7de6b9aa7fbe6dd4e6d4daa917f3726bb5f000000000000),(192,0x3b2b3adaa257fad6ba850aea02855356651015d55540aaa8a8f6baaaa52fa6ea3f546b7d04faa7f3f5b6adbad45d6cff812fa97f027c58feb5aeb6ea237eb5783ebafda9f633257f1e7901fe73f76676758cba99fffc5d52f3d2bdfca67d18fc6bfed1fdc771d51f6c592bfbb7fad6b76755a3d6af47c99ed07f47fa3dad777027d5eaa3daab6c38f5243ea9faf9ef71ed4ecfd8f54e3eabecf3dee3dc23c11e98ee47a3dad54cbfad5555755597fd6b4487d557f5f),(192,0x66b4050ce739a6aaaa6acace66a2b6aad6fe09f559b5aadaecb72d66666b59ab6db6ba9fcdb9b45cfe5ababb2f72f59adec5daf6feccd966ad6f6f4a5a2d35516dcacacb87f5696dab6aaad9e3eab2787db45a60d6504385b72b2b2e1fd5a5b6ada0d07e4fd56770fb6ab4d555ecaceb6a855feb5aeaaacd56985650195),(192,0x2da57fad488b245cccccdd99c4444456d52f6bcbfb3337777111111011e52b29fdddddc4445c4557a9c72faf777771111553d7d97d7bbbbb8888bb0ff03c12f253c88877221dc88b3b3b89271a4e3ee4ca67babaaaabab2b3ab8daa75be4278a155a028553566aa21fc635a815aeb8fae38dafad5555680a15cd66aab35b6a31a),(192,0x11a791bf7b7b999cdedef41e31ff9bbb33b9999a1a7660d7e459d9dccc4c445c56d6d977f069da84fcd72deafed6cb72db5aa5693335acd6db5b7f8fcdb9b65cfe5b2f72f6f5aa5526f57f6899dbf6fff53b333659af6f6b5296db58b6b5b996da45b488ad221e3f36e6f0fb6d66666b732d22226666b6db6d2222226e3f36e7fc7b6dff1fb9ab56eccec95b5),(192,0x92a4293733f294973b9bf306fe00f9cdebf02398db9b53900003200bfde73baff294973987cce5e06709c73108f098184f20009c8000184d8172e4a5ce7347b942df94065294a589625c27667a424502e7aff3e1bbebfc97c7796fcb9cb47e1bc0e07181c60724cccf4848aad55516b354dafeab5fc6a28348a045dddd9845c58d3d7bb39ae6bfeece6f6f6f6f5c772d57e5c3bb0ef43ba6bf557f7b587),(192,0xa5843978dfe60cf2c6fc2373d7f141c506832f9a4241c7e67e40663bf39337f9ce725cc46f98e636a729091919ce56d7a12f9cf9bf2e4477137f968d1e7ce739cbebfcc731cc5d5ff36e6d4e5212323390b3f392a525105cadf819cc3e7f5fe73108e211d93b2600005931c0be9bf2a5250339ce26e89bc26f36ffadfe672f526a4e211c423014980005260293052978df94b5195ff653c389bfcc36e506dc6df972529621194b12c4a905),(192,0x877f5077f1ac734ea834350d66b5ab6da4efd99ad66adb1b636dad6da86a1accdb6beb6dacd6d6b6d6b6db6db6d6d8db1b624fff6db6db5aa5a86a539f69b6e4720b83bfb6b5b58276cefdadb6b581c0e3038c0ce373a86a1bccccdccd9d9ddd1ac454ec57b24d49ad2bcb929739cb1ee5fb7e50194a52962589709e51d2123b8a52f17b3b3bba2838a0d06834848ee843d465),(192,0xc2610cfbf081ccccdccd9d9ddc9aa4e34ca65b99999999adb6db4888888888889999badb7bb8fb6d44be4444451ac663905b31311154adeb7b8926a4d22291488b3d9ee28869c434d06834848ee0088888b3d9ece621a710d338ce300000170e2e4a5ce7245e2e294a52c4b12f7242455999aacd6d6d),(148,0x2b8344ae0d980abc7faec7f4a6a7191255307836626222a97777377126a938ea4057bb23e6ab56bd91f56a0225563fa5353260774eced6b5aceceb672c880493926948123bd47f44903d87f48dc63fd8761d87619861a0fe130cc37f7f7efcc3b0de61987befc0103b87fc3df43fa200e1b86e1b8784cfdfc6af84f09afbf)]) (by decide +kernel)
def c_d6_38 : List (List (List Nat)) := c_fragments [(2,[(14,0x2bd9572a6575fb394)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l6_38 : LevelN true corec_T 6 c_d6_38.flatten :=
  c_step6 (c_hints [(62,0x37333333337777111111111111113333178bc56a5caeffe4444056b5aa21101dddd52)]) (by decide +kernel)
def c_d6 : List (List Nat) := (c_d6_0.flatten ++ (c_d6_1.flatten ++ (c_d6_2.flatten ++ (c_d6_3.flatten ++ (c_d6_4.flatten ++ (c_d6_5.flatten ++ (c_d6_6.flatten ++ (c_d6_7.flatten ++ (c_d6_8.flatten ++ (c_d6_9.flatten ++ (c_d6_10.flatten ++ (c_d6_11.flatten ++ (c_d6_12.flatten ++ (c_d6_13.flatten ++ (c_d6_14.flatten ++ (c_d6_15.flatten ++ (c_d6_16.flatten ++ (c_d6_17.flatten ++ (c_d6_18.flatten ++ (c_d6_19.flatten ++ (c_d6_20.flatten ++ (c_d6_21.flatten ++ (c_d6_22.flatten ++ (c_d6_23.flatten ++ (c_d6_24.flatten ++ (c_d6_25.flatten ++ (c_d6_26.flatten ++ (c_d6_27.flatten ++ (c_d6_28.flatten ++ (c_d6_29.flatten ++ (c_d6_30.flatten ++ (c_d6_31.flatten ++ (c_d6_32.flatten ++ (c_d6_33.flatten ++ (c_d6_34.flatten ++ (c_d6_35.flatten ++ (c_d6_36.flatten ++ (c_d6_37.flatten ++ c_d6_38.flatten))))))))))))))))))))))))))))))))))))))
theorem c_l6 : LevelN true corec_T 6 c_d6 := (LevelN_append c_l6_0 (LevelN_append c_l6_1 (LevelN_append c_l6_2 (LevelN_append c_l6_3 (LevelN_append c_l6_4 (LevelN_append c_l6_5 (LevelN_append c_l6_6 (LevelN_append c_l6_7 (LevelN_append c_l6_8 (LevelN_append c_l6_9 (LevelN_append c_l6_10 (LevelN_append c_l6_11 (LevelN_append c_l6_12 (LevelN_append c_l6_13 (LevelN_append c_l6_14 (LevelN_append c_l6_15 (LevelN_append c_l6_16 (LevelN_append c_l6_17 (LevelN_append c_l6_18 (LevelN_append c_l6_19 (LevelN_append c_l6_20 (LevelN_append c_l6_21 (LevelN_append c_l6_22 (LevelN_append c_l6_23 (LevelN_append c_l6_24 (LevelN_append c_l6_25 (LevelN_append c_l6_26 (LevelN_append c_l6_27 (LevelN_append c_l6_28 (LevelN_append c_l6_29 (LevelN_append c_l6_30 (LevelN_append c_l6_31 (LevelN_append c_l6_32 (LevelN_append c_l6_33 (LevelN_append c_l6_34 (LevelN_append c_l6_35 (LevelN_append c_l6_36 (LevelN_append c_l6_37 c_l6_38))))))))))))))))))))))))))))))))))))))
def c_x6 : FindBank := (.branch 1216 (.branch 576 (.branch 256 (.branch 128 (.branch 64 (.split 32 c_d6_0) (.split 32 c_d6_1)) (.branch 64 (.split 32 c_d6_2) (.split 32 c_d6_3))) (.branch 128 (.branch 64 (.split 32 c_d6_4) (.split 32 c_d6_5)) (.branch 64 (.split 32 c_d6_6) (.branch 64 (.split 32 c_d6_7) (.split 32 c_d6_8))))) (.branch 320 (.branch 128 (.branch 64 (.split 32 c_d6_9) (.split 32 c_d6_10)) (.branch 64 (.split 32 c_d6_11) (.branch 64 (.split 32 c_d6_12) (.split 32 c_d6_13)))) (.branch 128 (.branch 64 (.split 32 c_d6_14) (.split 32 c_d6_15)) (.branch 64 (.split 32 c_d6_16) (.branch 64 (.split 32 c_d6_17) (.split 32 c_d6_18)))))) (.branch 640 (.branch 320 (.branch 128 (.branch 64 (.split 32 c_d6_19) (.split 32 c_d6_20)) (.branch 64 (.split 32 c_d6_21) (.branch 64 (.split 32 c_d6_22) (.split 32 c_d6_23)))) (.branch 128 (.branch 64 (.split 32 c_d6_24) (.split 32 c_d6_25)) (.branch 64 (.split 32 c_d6_26) (.branch 64 (.split 32 c_d6_27) (.split 32 c_d6_28))))) (.branch 320 (.branch 128 (.branch 64 (.split 32 c_d6_29) (.split 32 c_d6_30)) (.branch 64 (.split 32 c_d6_31) (.branch 64 (.split 32 c_d6_32) (.split 32 c_d6_33)))) (.branch 128 (.branch 64 (.split 32 c_d6_34) (.split 32 c_d6_35)) (.branch 64 (.split 32 c_d6_36) (.branch 64 (.split 32 c_d6_37) (.split 2 c_d6_38)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq6 : c_x6.entries = c_d6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n6 : 2434 = c_d6.length := by decide +kernel
theorem c_step7 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 6 202 202 2434 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x6 xs hs = true) : LevelN true corec_T 7 xs :=
  levelStep_fast (nl := 2434) (nx := c_x6) (next := c_x6) hs corec_cfg (c_eq6.symm ▸ c_l6) (c_eq6.symm ▸ c_n6) rfl h
def c_d7_0 : List (List Nat) := c_states 16 [(120,0x2397507511cba1b511cab9d4472ee0ea23974076ce08e5d247c11cbaa23974076370472e80f38f0472e80fb8f066311cbaa2397436a23974071c7833188e5deebc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_0 : LevelN true corec_T 7 c_d7_0 :=
  c_step7 (c_hints [(192,0x15d4bcbd5372fd511d34742ebe8fb4d55dd5eead6bdc28be033345d219f56a08bdd3409f216c6690b7859e9f7761eeb768672bb15dfe9bf406037e94ed7574b4cbbaab55555acd50e9d382cdaab05e82eb07428255579f5a3f3ea814ff93eaa8aff557f7fb54117a0ea860faaad5735a79ae6abb4cd5059b536a8c166e4d6d30000000000001a38114700ecfbc9e001980001080046200000),(192,0x1f1778b5c5ee9812ff17b8bec594afd7ebf63101bf4d4a4dfd9d76701dacfc0301c1ce9bb01f739d2ce037e80ca67d8c06bb67b5d0180c2fd7ef575555569a175d5c8ba645d122fa1755013cc2eab8cf2abba902faaaf3afed20ea20fd60eabbabbba0cfabd55d57d3545d7aab88cfbbe175bd3945d7aaba8cfbb61630bc33c45ac2fbba18e947345d191f916c8b0c22e3514458681c2d292e162bbaaaabd5d55d50beeaeeaaaaeaeaeaeae),(192,0x6679b659aa666eb2cdd09cd5659b93659600000000000ee581b470282f90003e5fbd3c00348e004200118800003a96f4b9a5e7274b1a5a32d696a13e729cb8e5fd2cf4eb979cb865b52dd9674b3659a6d52c0da5aeb72d7499607bbdd884fab3f032cb4f0e7cddc84fc4b3e2cf74b7ebf782701c9ce03c65bf4267da5a2eae912e496c4bbdbd125d12cc97b1aed877ae4ba09d49690b933f25e92f096e1892f634a763b25aef12d1175740e73ddae9acfcbaba873d4af5dee5db2ed75faba035d5d5d1a66ba26738b2db69471678bb6d),(192,0x995977efba99691a4752ba8fff751acad236642415095404005622b6ce5905662bcf9e7cd97575a05716642ba15e0adc579c8baf9d6613de9a7acdd6a2b7336608cd34230185688816617577ab4cb77c4b3e2cfe67999a2bd337ebf78560337301d8adfacc8ba8302620d33044459ecf11111a7cb36f9644446e4de00000101c0000000e8e0101c00c00042001188000005974cb2e5872f3a679765e7996ccb),(192,0xad51563b8abab31d855caadaf4f6cdb399b5d2ac2334d08c225500a9f4fa55451cbe60ee732d9963b11c464ab68c45768ec2788eb5825e815638773aac50ad6b5cc0af35cd72f2b349c736a6d4d271cdc9a4e3b86d80000080706c000001202004000000000000000310e000c12bcb36015f4afc56d2bd27a4f256c51946d5aa4aca5712bd95dd9e59b323af3973308cd342302a88950519464432bac3cf5),(73,0x18256ccd665ab3e5eccc436ad63569ab2959aecd9ed6d9608d8d6088c803310caa8a137f70b2d6358f3565735cb5ab58d985d76ed5f8af95682b155959e734aba9f4fb5)]) (by decide +kernel)
def c_d7_1 : List (List Nat) := c_states 16 [(103,0x1659154e70894f844af08acfb4474ef44736f44705aa11d5bd511cb45d4472b9a88e5dcea239687511ca9b511cbb15d4472e90ed9c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_1 : LevelN true corec_T 7 c_d7_1 :=
  c_step7 (c_hints [(192,0xc3602fac000200800001b6f000010000000004001b2cccd96cd739c959a1d60eb66cf5dbad9b2c11846cc935980644460d9ecd739ccc8a98a9e72d87b73966b2ded96b35d5959e7399d5e739ceeaf39cf59b643d6d36bce72119a6e40ca2264787922ce513738df2431be739999cd13a279c926f6e739ce66464516fce460),(192,0x3def48000030001b256cccccccd3abad44d6c966664a5294a52900222786d112d688888888891b4a2222229ac5449ac384e38d69094855dd0cd691ab49591ae0d79215e46cf28abc81ad294a5294a5294a5911111112c3688004444a2222721ac61af86706647ead29094a52118d685895beacb9c15e4b9855e6f566846949a93526a4d49a9df5b0),(192,0x8cd08cd08cdc9a11f1ac000000444e07eac000000230120721e00143c008c7c00c87802290000cccccccd9ae66cd9998da9b8e39b9371c74000011b028d600000090100000000000010009ab29585afcd79a15e5cd79c55d59c5af366b37de66fbccdf799bef33726fbcd80000000c89c04000090100e0000001800),(192,0x486f200099000007fadc30267c499f000c80332118fbd1f0122fc26001d2b6666cb31eadbdd6d22b6de5ecc119accce1b56a366e6b464081814ace1f56bc427e63b2c2cfb63afa3e8cad6588bcbdebe8d99a56b6bcd2aced7967333b36ce59574ab34233423135cececd9bcad83606bb35a01d584a0da0bd5bfae7674bb4da8f20a3fc8f1b5e666daed9645d6b118b0b27cc8ff09c10bedf72d70352bf036f5df7f0f3679aba95b5aead79e15e4ad79255e72d66a4d),(192,0x4d0d8086b0122718c00028e008a3851c099f1c390f063e0645ea4c00199a9d6cc966c22b65d5b3ad8356deab2f5b659949b046c11a58d666618dab540c119041afcd652b0c655a9769ecaebe33fdc1cb98e63ab59518e51f5cc6ccc88d9555e7ed7a2bce76d601b93423709c001436990000320000037c4c70853c691f2320000321ff47c0d2bf6800799e7236b6446c82af3d6b00dc9a11c9ac0),(189,0x6395dcaf39775b64b56cebcb2acc579ce7393b5e5393726847908eb9ce5328106466b9cc5af39ca06f23cb45fce460ccc8c8e2cd6f9f592ce6670ccf3922644f39a8bedce7396446995c7ac0c82af376bce4d08cd08ea000004a8000a8c358101b21820a380a380001267c429e050f863e0145f64c0006572eb64460339cdaacd57aabaf5844f9eb59a119a11a9ac0000d0d8000)]) (by decide +kernel)
def c_d7_2 : List (List Nat) := c_states 16 [(103,0x8aec57511cba83a88e11cba1b511cbab9d4430e5dc1c070472ea88e5d01e4dc11cba26e0bf67211de6aa238b686630f6311cbad9c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_2 : LevelN true corec_T 7 c_d7_2 :=
  c_step7 (c_hints [(192,0x20da2d1d0504a404307832d3ca5d747e7d47ac94cff7172ffbfd6b5a0ecafa0e7d7fd66cc8adb579cebad99b2d9155e4dc9a11a65020c86ce5b311bce7381b4ca0c0988322c3cf65f4fce99fce733339626c4f3932bf6e72ccc967766cd22bcb6595799b5b24d63526a4d49a94000000080200000020080100228e00d238030001080046200000),(192,0x4a41765641b295c5781b2f59caad036feb4444644f95a22222221fad126a4d08d26846949a949a934234801111227101b0b57ffd60037dcb097eb4084233424d08ad5acae7d63ebcd8af3debcd84f96f59a93526a4d49a935290000000901200000090120645e0028bc009178034af800290001966966ccd966d4ebcde9e49d7cab5b59a119a1197ccbe69a6b40816cc360f06d5a91ac2d6fab),(192,0xcadf496f84b6253f62fcb7513b14f84be29da9707b7ddf06efba977dcfde01f64cfcbbc94e0cf90b6502de14fc5b295f37f9b62da14e5c2dc16e8b7053c6318c6211c6211c6318c631884714444444444444422da22222222211574e216c17ca579bc33e5c2c5e14f36f938423888c6318862111110222223256b5a802b16711baa222086d37575ab06d294a528888894a5294a528888513a1686c548486c286c444e9),(192,0x2ef7711775fefaaa726648ea3a8d235b9ca328e99785894fa0cf3b08bba6b7ddddddddddddddddddddddc20b3ada54e20beeeeececeeeeeeeeeeeeeeee2a9fbb91b7c20b13386d882feb644b06df52f3bbb3b3b8888bbbb888888b4b7b1b4adb96c888bbbb8cb6e6715bb2d91117777114ea5b0add14ff4722f2391171104a25120902424205ddddc25beeee22ee),(192,0x3bdb7d5eee0e9fb33332b999999c2d3e6202e5a7cc569f9ba0cfbb9b333b807cfde5de66de671752f2f5ed396562368da388e9d79f4faccb6a622eeee4a75067dd5ce6b5ac0af5b7cbabbcdbb616dd69becfbbbba9d97575e67cc66dbf406037ef767332bc8ea7a485e95b655af9334df2611001cdbaad956e4a7b45da57e34e0169ed6dbbb9b9bb91b6dcb5beeeebad882f2a7105bd6c0578db8a9ff77ccd4bbeecccee7ef00f9c67e),(192,0xa979999bab5e3f1ca53f1db3333304e713de666666666666666662f4fd52edd78fc7294fc7cedb12e7a79a5f66f8ddbcdadb73333731ed6ba7a9ef337eed917798d8cccfd601b18cecbacdc06b9076eb30f51db26658ca558eb572190c597cdd59adad6fbb3a7af755016edbaf56bd5415db6ebd5af202f9a7769d016ddd5ee6ae66757abd5eae661474fd54e9ea5c80b1c5db4e80b675fad3d12cda7e658d2daa5da87),(9,0xcccccccc5)]) (by decide +kernel)
def c_d7_3 : List (List Nat) := c_states 16 [(122,0x4736f44705e88ef3d11de5d508e5e1f54472e8ed4472ed17511cbb0eea23975cd4472eee7511cbaceea2397687511cbb65d4472eef3d4472e817511cba9b01c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_3 : LevelN true corec_T 7 c_d7_3 :=
  c_step7 (c_hints [(192,0x7666773f7b63e5deb6d22ee9adf8fa7229431884d4a4d8c79a37d51bdadf9fa78c7bbb330a2d3e3f407dd998fd7e80d1cd806fdfd9d76701b700e367ec7ee66c6baba03cc2adfafb6467d5bd56efdbec2842fd8c620309a949b18b042fd085fb18bf4eb73db2e725e69f7b6fd01e0af63d8c7b6fd5d5d7eb00e7676e0186cfc73bc7301e6600c06babafd7ee73a5ba96ebdbc3372dc9b7ef4ea5b29431884226c6802d2c001ee6c0739b76de033ed8003),(192,0x33b9fbc03e5deee22ee39df90672e21d9fcd293f9844089cbcbe1e5dcefd833a277766600ee5a7cc571c856bbdd998bbb1ae8cced95d039cf7796e5dcd9fb175faba035dcccc89dfa077467a3bd277819fb0076aa694aa9a8ee00674445d088c0699ee1f283b445dbadb335ad5ab3f599fa0366e64d9d9fb98cfd6d8d9759ad86dc1b7fedd47b7d41cf4b6cc18c426a526b136fe9fb8b6da5eee7ef777376eceddc33be),(192,0xd39c07dd2dbece48bb9df7f28ce5d0e61a669a1a611001d14be0a5e7efef1d81ddd998a3b569f2857a3bee5dccc1edc8ce23b6e1de9981eef76c33b7336fb77d8bafd0180dfb9999a7bf50cfb0bdbde67bf0cfd8a3bd0cd3743024768882338019117510c760699bd6d99be36ad5975999b98b67631de633f5facca7380d99759be345de177219eb0bbeb43b32db3669a539a61106aeecc3beeeee21df772ef777371eceddd63beecc),(192,0x66373d4ebbcd9863b5d01aebf42cd75744675def1d7576c3f8fa0fb41fe9dbc2e60f8c1f699f8a770ea77b1a53b185d099d751175b96ba4cbfadf8cf9dbce6277ad3e53615a4ce033c8ef9c7e71db31bb9b63bbe41de633f406037ee99ed2f39703e00fa4ed8cd00f811e267629cc0f89da81e69ad13d92d77896ba06d2d175762a7666cb56b4cfeccccbacdcddb3b20ef319fac036915b367ff77fdc2775c03eb633d96d9a34cd3634c220a83ed533f776730e7ddddcbbdcdd7b3b7760efbb333b9fafdee),(192,0x6dbcee7e80fb87a75decc22ee263f8e672c85d913253e833e23f22ec8bafb0381df740f9d9db65a54ef3b2db695da705db3e6ff36babab33b2ef534ebbcbb9973b01bf5fa0301bf575fae2b5d5d919d75757575fabb6dbfc7df8ffcef117427e04f939856ca56e3ebbb33a22ea22e9e6d77f27085fb18c4061088ba9dcb0a13c36e6765b6d2db4fb3b6cc6e269c07cd98fd7e80c06fd01bf57406bbb1bf4076db6879a1f333a04fe87ba1eb3bf2d94a17ebf5fb1880dfafd7e9a949a0db69dcf4ff1fc753b369fa676),(77,0x736666666572177999ccbbb62e66fcd9fa03601de628edbba75d6ccce13fb1775313eace7dd194bd1981ee1b86ecbeeea73eccc85de766776dbba0f6fbbe6cc)]) (by decide +kernel)
def c_d7_4 : List (List Nat) := c_states 16 [(74,0x2397711f0472e98bc1659d10f0cc6758c4b1888bc722fd910ce11114f08612bda22db5d01c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_4 : LevelN true corec_T 7 c_d7_4 :=
  c_step7 (c_hints [(192,0x1bb1b19b8166bb667eb3f6dcd806cc22bd5db3234ed0d3b9ed9759b88bb954fe17323d3dbd676698ca598ec0f18c630e5f77777777776377676737777377773777777773777737777702e7b6f3be05f7774a9fd6bbeee759f999b81738b99df02fc67925b4ede96c8db6666ccc666d3db3333316a5df9b333333310eeb58736666df994bbf3ccc25dc2cf5459ea25b4cccdf994bbf389d892ea7674b),(192,0x73aecd17486795be92dd6a747ff16e878c4e047f258c1fce5876fb8567ee5e9fbbb89778bbe2e9fb8f7ddfdb0a6ab3853e0a7cb3f5f6fb82990ce613cace13befa9d967e81df750ce14d7b7f3b0a7ddd0c7b53f0f6ebbe13c9778bbda3e14df16b8bb43e667c8d853703d276e4b525f41fe9da72fe961dbeee8ddf77366767377777742cfd1d3f771efbbb3db7dd9d8dc14fd77dcfd01f71d4f2e7dc0d3aef770a2f80ced4fe75d917251fab77d0b3ad1fbc59a1fd13c01fa09da0fc72db9b9b99b999b999bb98f7dd9edb),(192,0x26a70180e776c03ee7ebf4b6da5c01e02cf5abf407ddcfde7eae80d77637e80edb5c2f80c7678c4071880c6b603f29fd4f2f5dd7f9f487b229431884d4a4d66a9faa75d5dad9d977b9765b75eeae2ee7ccf5a80d7575fb166bbddcbbcbbdc967aeb6ce88ba88bad5b5d329dd4f2973abf3e88e72ad4d4d293530881b309b79cdd1db2a9eaa7ee39ed762e7c8670675eeae355b2b88bb3d4e9ebed399eea7a73380dfa037e9f4e09a1ec135de6daee8ce833ab6c8e7519fb8bbad4f),(192,0x3918bf631c085fb6db1a7c05f559d517017819f47b4adb3042fd8c620309a949abb22b6e9f977b1b7abbc5dc5dce5daeb2edaf6f5adb6ae6035d5d7eb332eb2eeb6d7577477b1aee2ee222ea2601a6761de869e017e567945805ffa791ee2b6cd6a694da9841e12674445d0dddfbbe6ccccc6cc36de66633f5fadcfd7ef6666348ad75ba5b6bbd9998bafd5d7ee66791c8377c94e0ce18e947c3dd6ecbb1b02fd8bf62fd0bf404ce8ba8ba34cd86a7),(192,0x19eea5c00b3c5ecec017e07e53325f4ce6668cb8edd36d6a73db5d8b9976cf4f4f4f51676733d669f25799ecf6e6707304e8f609df4e09b1ce09bf6c133d04e876a2b23dd8ce52bf6a7a39dc770339e9ef0ce09ef4e4e6099e9e9ef91ed4f0ddbaecc4f459d9cee8f82604bdc5fa1eb3b989c13403f133c99e92e60fb4cf5cb865f773337376576f20cf2576abb15db773674f50e9eb4e6037e80dfabb5a6bb93bc9a3e253a833cac22eee4d3ca3774817d71ce4cdfd41a0ffb047c1e0cb96fd7ea76f807d9539aef0078fdce7301d2ced6dacedbd736667eb3f5fa0301bf57406bbb180dfa1),(192,0x9cccc8c6318c62450c5fa2d0cf29766070399818c631886212894484f9efb9dcfbb3333333331294a5294a529cccc44444444444444c444444442e745da2e0cf0bd97660ccccc0a6298a42908888813333324f6d995d3d7baac7beec36de54017ae75ccccccead7aa62b573ae66666756bc00bded82ec0179998a7bc10bcb8f7d5),(41,0x2f779cfc5cccccccccc8c6318c6318c6318c72294a5294a529)]) (by decide +kernel)
def c_d7_5 : List (List Nat) := c_states 16 [(114,0x23bcf44737ff542396bffea88e5d097a88e5da2ea23975cd4472eee7511cbb43a88e5db2ea239740ba88e5d4da888861cba83a8b2e86d4472eae7c1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_5 : LevelN true corec_T 7 c_d7_5 :=
  c_step7 (c_hints [(192,0x5c444452a64445dddc44577b22eeee9536bdadee54c83ccbbabbaa54ea2e7a1bdd4dee888888888888888a5d7ff5e45d35b5adf7777756bc72bdd7bbbabe2bcbdd7bbba2f7d5e3fb9a5eebc76eeee6ee222eeeeeeee143f7761167117171717134afddd5222eee2ad48aa4d5ab157bbb923ad47522a222e2c9548d208848013a2f52),(192,0x349e9387da465194691dbedaa3a8c1e79fdd46c4551d5ff75a8c8df7dd5194651a4691ff71f652a36fce54b618c421100152a8cbdb7d475009b6b6ccccd2a6cccc5e2ca9b333ded982e7eeebdca994b2a64459fb666666666666660f36e3d23de2a914aa552375db2e760f3622226ee62ee269533bdb154a4c12bdbdb156a4444dcdcc91b546c2fb628da888b8b8aa452a95495d762),(192,0xeeeeee495947ddddc51e9328d8a37b9d8bb8b8a348ca3a8ca3eec1f7776672a9a53c1139387227164aa77e791099aad75b6a93ed92366d26c91d46cc4d52d7db73246da4d8a366ab356db74b618c426a526ff5aa5ee2f77724751f777724691d46d51afed8bb8b923eed265194751ff78a5ecce0c63d10878d4a4d8c78b8abb7d47d18915af78fb29d6e3cfdcd1f691d4712b),(192,0x11a444550092a4cd568a9dab373b69366628d989aa54fb6e648daa364b366ab35739b2dd4d3634c220583ed5ebdf777745efbbb8a56cfbee28fbba1f6373b532fee762ee2e28d23a8ea348fbaf0fddd27bf76667768669bc113900e038b8b9f785efe00999aacf5b6ab5cea2bdb256c51b3331354b9f6dcc91a46cc007a8d98a366ab357e3a996ea94e6984406bbb542e7e),(192,0x2a3a8d2328d23d95946518dce519465194691947830fd94a7c7edb42b75c7ca3aa2122548a32085238c63518422029117771356ac4445dddd5a91111475ae9348ea3a911715a41a956312222349255222eee26ad58888bbbbab51d523ad4888aa445c5c552490a95510888aa445ddc55a91356ac4445dddc91d6a3a915488b8b255),(23,0x2adec3f654a9fdf697bdb9d80b651b156a451f73beea348d23)]) (by decide +kernel)
def c_d7_6 : List (List Nat) := c_states 16 [(80,0x2397437dffc110e5d81c11cbbb6e08e5dbc783323319d6312c6222f1c8bf6708af68861cdbd160b5dc1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_6 : LevelN true corec_T 7 c_d7_6 :=
  c_step7 (c_hints [(192,0x8db6e6eee662666e226e666f1dbf6cc91d46cdd2bafdb303eca366e66ecce073edd5297abd5eeeeeeeee66ee66e46df777777773378e5fb6eeeeeeee62b9cee766f1e3cfdf6de3b33767677769feeeeeeeeeeeeeeee62222222e2227dffcd3f7ff3eeee22226b9da571fb9b9fbbb8888bfe68fbdb9ffe6c472222c2c22222c2cc22222222222),(192,0x9ab56291154bbbbbbb8ab5222a911475ae9348ea3a298ea445c569063128842469249ab56bbdd488aa5ddddddc551d6a91d4ab5222a9151685fa9117171549241109081311373333155ecb8888899998888888bc5e6666222222eeee095e5284af6224222222e2222222222666e6666),(192,0x56b51a4651d4651e93d27a4ea348c21ac62518d4212fe9fed9bc4fb6d4ad84358c63509a949a51a59a5ce51d4aa45193dedb6f7bfb6e28faee7c6dd7ef2f71fba8ca328d23b71edc766628d8a3ad4a367de9328c68e51d510912a0160f7f6cce27dedec56ed4d29b53a03c55112a18888889bbbb98b8888992348d8888bbbb992cca362222eeee28d2328d23fe911117161611104a251209024242),(192,0x22222222222222222221545628f52ac19fae562f2ad5bb29c298a6290a422222040f322eeaaee2e2222ab9ea87c72222eeeeeb9ea95f64445dddc3e3e3ec3f63e3a7f4888888888888888899883cd8888bbbbbbbbb8aa3ad523a8f8e7fba9475acbeeb967bfbab11717154aa552a924691fdeea3a954aa3263bd9fedbaa3e1fde54edfb2bda7ed9992348d923),(192,0xe4a75863a51fa0f52ecccccccc0d6304b8d42b1b154ca5a547f2f333333a5e7683f66667681ea0fd99986f3d81f3e7779f20fc50b5f9ebe7ecccc4f9f0274f398da41d8270f9df96c072d45e7a94a353cd4ea079039780f5a881e318c6318c6318c6314a5294a5294a5294a6318c631891435094aa067cb8d8bc28d6c2a70c6318c4310944a24259e7ad680f5ad5aa7ea9c80f807af3cf5aa01d294a5294a5294a52944),(121,0xeaaf55b555ad5709388da32d755575775463546d26ab55ade5ea8397eaea12747da0d52bce607d79ebdd9e75c83941fbb33333333333333c0f5d89ce373f3f7cf1f3d7ab5ecccc083d4e5772b1f9dbe7883d7ab5eccccb79dc0e5f3fbcf9984507)]) (by decide +kernel)
def c_d7_7 : List (List Nat) := c_states 16 [(116,0x14ce70895e11867ed11cdbd11d93e88e0b5d511cb0eea23959dd4472ec57511cba43a88e5d41d4472e86d7382397676f0472ea88e5d0dcf3c11cba1b43bc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_7 : LevelN true corec_T 7 c_d7_7 :=
  c_step7 (c_hints [(192,0x354f803000100440000aeaecb36f35cd571a7139b536ab8dc9aff3803e0e0700000000006007c5f00651c052380100440000eaaf566aab5aae1deaeaaaeaea3680aaeeaad56bf97aa765faa23a68eba92abaabd5d555ad571f7abaaababa935dd489555aad5f2f55ecbf54474d1d750aa),(192,0x66dc910e6e59a951282f55f4ff5a910e888aaac17acd793a3680a444a0cd5546bd6aaabe37d752c745a224a414129050eaaf1668abab52ea2e1deaeaaa22ea3680a444a15aad553b2fd59995511d347444948302620a14d4ccccd9aa843b3331b55c0b9b93581700300000000000c0151c0),(192,0x40380000002000888bbbb88889294a48889294a5110617440022222222225454222770ee090912bbd3a57a5739ce6bd9ce6b9705cb3590bd64b39f27e4f26a4dce40ca2264366add98cdf39cccce454f36e739ccc8c8f2df9c8c0a0b91648b3a0b9164aa410b911517932348220b8df209be4b39cccd13),(192,0x2a12a819ab5d13eb56ad654f8a9fae6656acd51510e7eb50c3a3296bdd9ad564ab79a9221019da7f3726f930d0bf00000003e3c5f1e274003200cc8c23e2498e008c17222cd4a217222a27a7f22f26693caea17229d2408268fed37a3e10e53bd99c9a7c8657df60703be91111167b3c44446f53f9b522223726f0026170100000000000),(192,0x15ba7fa9be4ebe4d3536a00a80004a81500002a001a3d4541f1e114f1447c14004552a222ee2e2905cb8a172c9548bc99793491a55a915490104240d5ab15742f957bbba63296a459339f352442cd6a803726f93cad3f8e85f8000000229e314f1c148f9190000088f8b401dd9ad739c95514b6ea6f9336b5af3875e4),(13,0x2a909085b75c902f9)]) (by decide +kernel)
def c_d7_8 : List (List Nat) := c_states 16 [(100,0x115d897a88e5d41c3608e5d511cba1b2b70472eadb82257b54dc11d112bcaa23844af2e8e704b472a8cc61ec604e3111659cbab9c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_8 : LevelN true corec_T 7 c_d7_8 :=
  c_step7 (c_hints [(192,0xe9fea00095000151500354540000a8be3c629e110f1a4c014545996de6a55446a4d495511a935200401000000000006000d1c0080291c018000802200005681eb54b2beb55d555c9115165346d5793af279aa5204140b3459cd6ab4948302620a154aa7f359995444eada22),(192,0xad51112badb585eba0bd6b50ba22225294a5294a5294a6caf46a8ab04443abed0b8e85fe0e129094822aaa2a966abc17a305cdaaf269481050ad4b0744948282520a1a67b55579f5aaaa7e3ebabfb483a22ccb6e8a8b39ce6b9ec9b937c9a0419585fb39c999f9c8c1999190d904bedd9ce66589e6dce72021215564ab79add4f537c99b5),(192,0x88890910e5dddcfe394afe3b1422e4d0d3e58bb24d7139ac572bcd23726a2af6000a2e00200722e00045c01c00855e00a45c00c004001001001bc780300010044000022626222e62e2b85cb91172c916c2e5f2bf11723499998888888910e431821dddcfe394afe3b3331111210c7dddd3194b3191001111092b5),(192,0x11110211113113111113733331117111169af2e24c5cb88899998888888e172d85cb3172b35e445dddccccc44451298c8bc5e2cc6598d8951726469f98bb899e27945d89e57b2af2f85fb89176028b821c8b8645c70c55e0957822226226222226e6666222e2222785cb8b5172e2226666222222385c815791a2e54abc888bc5e6666),(192,0x331ef51ed7333316ab8bc5eb5ecccdd55d78bf73e2f56bca56b5ecccd476ae23b305a35160d064a4615dd5555eaeaae2b5ecd55dd47b55d5d45aeaeaea015eaad97ea88e9a3a275f47da4a75438bd568f17ad69a74b5f50b5fd8bd52e2f38bc6318c6318c6318c629f2b4444444444444444446aae9d225fab5222429fdc5f2b22d7b62f41888c621884),(146,0x777512fdc24f057893c15fdddc7d1d3e8ef7771f474fa3b998eebf30b3333333333290f99dddd999ddddc9c9dd9d9dc5455e2ea2e225c8850f556cbf5666554474d1d632f47da66aaeeaa3daa22ea2d7575656253aacac6aaa6e66a666666)]) (by decide +kernel)
def c_d7_9 : List (List Nat) := c_states 16 [(103,0x12c6222f1c8bf67688e6de8885e88ef35d511cbb45d44708e5d73511cbbb9d4472ed0ea23976cba88e5d02ea2397536a22ba4386c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_9 : LevelN true corec_T 7 c_d7_9 :=
  c_step7 (c_hints [(192,0xcc88f049c46d1d5a39e5ebc5d5bcbd3465911e60933e9f5a32919f17333821e8c63c1352936312086821e8c6bdcc297e69e297125f39243c46d1c2ac498931df25dc971d88cfa7d88ead18f2f52aa2975f98d19f4fb11c465c3316de5ce6fa4870c62108800e2c5da3ae68f80a222b25c8ab5f3d25ea55f32222a959a92f5222325c8abe624bc92f5f3cccc15f30b3333331d7e6666757566675757575056fcec),(192,0x562388eb5915da3ad4fb56ad5ab59dae69a535088113810f5aeaf2257152f2d3e6666722acfbdd9987d1267da9f75d7d78b357cbd64a90f87d88cfad19f733a8cfaf17cccee4a554f872227044202bb3c8955ad6b5b6dad623ad44989388da3ad78ab47cbd54b997665eb9995ac47512753ed5ab56b6dbed431884d4a4d8c7bd17ad757a31ae4a5c5a7cccce88da3eec),(192,0x22f7cf4bdd2fc24e3e624e3e7d1f3127c7dc558ea32e7d1dee1d3ef71f7c971d065cfa3b34bf32c77dd7fdaf1dbb5e434bf0e83af7b5e5d1f31d1263b999d50be2b5f999c24fa3e7dc87d4ee1d2e43ea2770ef1d2f8ad3e2d2f99999c24f323e75670cbf71f733331c97fa5eaccb375f5e2eafe5eb6972c3ec46d1b4711e676c2f9f17cccee34dd0c0e444e0012252270155ad6b5f8eb5a9f6b53e9f6b5e2ad3f2f552475f0ebeb9995),(192,0x888888ab4ab643d48888b89722224f1c90f2cba78fd5d59989999d5d5d5d497b565dda7d65e497b6d965eb05b3ed4bb17a3ed711f4fb987dc575e2cb9f5a388e2368da388cfb11caacfa7d3e832ff4b9f4fa7d3e9f6233e97117c4796db676597e3ef225227362e7da0c62d1c42188c220ad6b5ae735ad6a7d1d1dad78ab56ebeaa4d4bd52f5cccad623ab475655d5ab56ce7f0f58d334da8440075c1eb5d5e028897),(192,0x9388da32d75043918d463810d5511043518c6826d26aab55eaaaaf656567b2f5c64b97513475511d6a44545dc7deaeacac44a44c02aa88ba935c29112877757b2b99999d99c5d402bd548db795ac46d1d71697ab12e7dab3757bb9b333898929d6bbb99ab8a5af57aa4446cb9111130ae4599954f1f90f52),(187,0xfacaba2a2cbdc0af87dc3ee672e7d4e5edb642ba92f7b7ac8768cfa7d88eb5a9f6a7dad4fa7d465e1973e8933ef1f791291390973ed34a2f12fb6477b3ac87b534a6d4c22553e0e2b5c4287a2c36de6666666616562388ea5545999956559f6a55459999487c3ec467d88db929d773566661607a351e0d0e4a4e1555aaf55557b2b2b0397ae2b68ab5222a2e3ed5093e)]) (by decide +kernel)
def c_d7_10 : List (List Nat) := c_states 16 [(106,0x11cbb43a88e5dde7a88e5d02ea2397536a222397487511cbb12f41c11cbadaf8239778ef047444af4472ec6c0f68e8cd6198ceb472e86c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_10 : LevelN true corec_T 7 c_d7_10 :=
  c_step7 (c_hints [(192,0x102fa97aae75f5e55c0af52a5e897ee7a5ce97205852eacb902f382fcaaca6a6eeaee6a6239b2fdd5d5d5d445555dc5c595958dcbd757ac972ea365cb9a3aa88faab8fb554cbf55775d2f95894eab2b1aab9aabbaaaa88babababaa2388e8a88af682be34785cbbb6e857d25edb790f5ad623ac475ab47119f5a33e89312624da388f9a3e8c6a31ec25da3a6545925f6b6dbef21c318d6210d4d4a4d),(192,0xc57e266f6df773347af2e2ee495fbb889be27543b177117afeeeee9f5fcdeab943b177128afddddda2bf57af4f5ebebfbd7b3676733791cb8b3b3b8888883d1e8f078727270ec36de6666661677770afdd999952f1e857af7776666132f9515590af5eeee2f1e297d65cbc7cec6eee6eccceeeeeeeeeee3b5f9d595dcbd72fd9d3874fc2bf57297aa205d481682bd5297ee),(192,0x2a929cccc444444444444444444446e745d7735222660ccccc0a6351486822222046abd964af12b93024efebd8b557f8ae4c1ab095d8a417715c9bd7e7afdf5e3ebdbdb7cd62b9724afc5cb07e955fc7f3f202e4444c44c4557b2226666222222d35e4a6bc8a572bf5e444cccc444444f0b95c2e552b91faf222009ca5009db9999888b88b0b8b8a5eeeee6e2),(192,0x22926ae4432222b43f667513b6da279f0fc3cfe6e581bfb8d0fddc7bddc43ee6e24dec5545dcb1ac7c5f35cbdde87eeee343f6674fccd367e611001cdd5c1bf406f02abb8657aecccccccccc8c6318c6318c6318c5294a529aa4a73332318c5b83175dcd518c730381ccc0c6318c431094a448aaeee95ebb3333333331294a529),(192,0x14a5fe952b7cc284258c62509a949b18958b435b94b18d15af652acae4ab94a52d93c55ca432958a562aa258de5e294ab194a5fe978b7ce4a1096318942015110a002b1683b794a0571ef1eeeb02e1576059ef7302f75acc157dd3dee3d605acaf72bb02cf4f48cd73d23d3de60591e91e91e91111e9ef71e9eb02f75037b02f657dd395f776b79e906f3d22b43911171e9711302fe5722505de57262835c88a8963),(154,0x173f32afc7a7b1ab21f7710f88764c86c43a4decd1bc887426bd10cbd0e4358ca521f77760d957b1df32f175534a554e4770c1bd1108611086d9a19df910de89444522e229117988a445c5c54564c88644445eb6d2863109a949bfd22978a53d3d294bdc5295632b314ac6b94ad31bc8b5c6bd14963294b64ca43)]) (by decide +kernel)
def c_d7_11 : List (List Nat) := c_states 16 [(99,0x2cb22f1c8bf6704af08fa3f844a3f08b6bf688e91f44705e88ef3d11ca1ea8472d3bea88e5d72ea239761dd4472eb9a88e5d67741c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_11 : LevelN true corec_T 7 c_d7_11 :=
  c_step7 (c_hints [(192,0xd666a218148436228c39170d3f911110fb98b0d7222e2e258d63220b5ca4544445187ece7834cd3434c220d83e451bfaf7c187e3d225dd57b55cf53571abf710fb8878ab86aecda1bc597c9bd937eaaeca1bca557a935e8d5722190d6329563eeeebc3861f8f7cc7c5f4334dd0c030de889eab8015576783d5bef4bde11bc0a222743917110c8bb9890d7222f0dfc4566bf112c6452a2222743f7771fcd293f984401bb9486f),(192,0x290ca5c19708fb6d2be1e52a2522158b418c4b1084b9fb82a2214345cecc81bc63793331551178bd1bd9aa8ab1d510ca5b26558d9906ccc7dad60958b18d3351ac9669bdb31caf51bc9998aa8887dce1bc8652ac6cd5443f55ca5aa66c1b5c1f6783ed64d92c086c4344a66a61bdb36caf11bd9aa9837986f2959988aa8b837f72aaeb1ac741bca29bca91bd63aa664fdda3f76cb27ef6),(192,0xf4ba8f6b899ba8f6baa8bc558c87dd61bd9b9b88fcdd994cd4847dad6cb3c1f66e66663da78df47accc47a47b5987ab8de554558cab190c03790d557e666e3eb8f666ae66ace6823eccc7da3f76b83ec4453ab911173111ae47a45444b1948a65721911311ca757ecce253c9137df60703be87ef3b3b0872adeca5b95c757642d94a566290e2f45a38de452f1763794ab194ab194a5290c357290ca5),(192,0x5fb8a444a0444445c4444444444444444445e2f1111111111777744af296257931213173533535353535178a562958aa8bb8bc5294bc52194b64ca5e2979f29631a8c4ac5aecc2863109a949bddfabf379ef98aa8bbbb8bc558f887ddc43eeefd5cdcff626f44a44e6eaecce0f1d290f1c2206e662666),(192,0xaaf111e9751752af45aa58e963eaaee55e887545abd66afd55dd6ab91251eab32b329aaaabb8feacccaa22756d66b23aa60396a99a8a54555d54babfcaf4529115114875564d63291043518d463410d55171f56d043518c6826d26a99e7ad53355deea54555d5409bde57a2d52c75a9115110c8a28f548948940555671f5d46a749a),(15,0x56bcf5aa66ae2aee2a)]) (by decide +kernel)
def c_d7_12 : List (List Nat) := c_states 16 [(98,0x239753643823b44705ae99b823b44736d742dc19a397625e08e5da2782397409e08e5d3b7066b0b2f0cc61ec6758c4b188e5d41c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_12 : LevelN true corec_T 7 c_d7_12 :=
  c_step7 (c_hints [(192,0x65ac362b515131ded9b8a53d5e157d35d998acd5295632194b64cab1cc65666feb4c9f6b58318b442163592c436a2a27bdb6ded9b887dbabb261c157535ca432ac6ccc4366ad4871ab94bda790d99b06c327daf5ad4d92c1119183311351133331e951ed133331551178ab1b333155110fbbd0e4329563222feb5711db2b19a82d1a8b068325230a),(192,0xd4d4d4d54af3981cf6a7b47b5eae9cf4f7aa7a7bd5805e9af53d3daa3d8059ef7402ea5ab535ea7a7b547a7a7a7bdceab9ec02c9571d5e017ddd0c73dcc3d51ed1ed1ebc6f3da3de3da805d0c6fa88df551be88883cd8998baaaf57b43d54eae5aa58cb54bf321d536aee87aa8c3911571f5d5fda41d27ef583ae6a3de23dea26e66666e66ee3dee2f1563f67f621f7646f64c39e9fcccdcdd98d8cccc4dad6),(192,0x2314a5294a6a9294a5298c6312a868356a8c62527dd37e567a6fc25e8318c6310c42529122a92e7a9daf55ab74eb6bd7ad76b5eb6d7a1b5d294a529aa4a5294a5111111111111111110aa2868f56a4440e3e6d7cacb4de84bd0531a8a4341111102079b31ea2af47b4fabb33316a97e6cccc55f9957e62abd576aecccccab9a1ff570c3afcca55f9a7f5a9999b8f6a66a),(192,0x15af109f98ecb4670fa3e8cbd72f95f2cfafd1b3771a1f8d0fddd9d9d44bf7771b3f3367e6810760fba5cfab9fe1403cfae1c1ba92fb529e5d5817d71777f7fbdce57d07dd787eaeee75ebb3333333332b093b3af5eaaeccccab6acb0f5eaaecccc0cdf8ebd3ae4eb97253aee6accccccccccc0f46a3c1a1c949c2abef75475eab54ed83af57b5eed7a875ebed78c6318c6318c631),(192,0x401100000a037222cbfae581b911712fc4459bcd21d5d61c8bb888a7410e15fc2bd44fc62fe8f3f5f08b3b3390a76fb0381df48981f63ebb3774f96cb12f96f5d9127358d355e6d7ae6e4dcf5d80000037d7023d70000005f5c0c00200080186780348e0040004200118800000ae76666cb37baeddebb774ecc99bcd666ad43d74f5d999c30c0a5c66ce),(145,0xb2b946e24be739a276e754f39b739cde6fcc26f922ce7137fcdf9268df39cccce6dce725ccb6fcdf739c86310819444c803399c8edf9c81932b9106e591e9f281b9712fd41be48db8d9a01b95aaf348dc9ad9bc00c1b8040003fd7000159bc000300392f80300080052380100)]) (by decide +kernel)
def c_d7_13 : List (List Nat) := c_states 16 [(98,0x178e45fb3b44779aea88e5d4dc57047688e6daefe3c198ceb189688bc722fd9c22bda23bcd754472ed17511cbbb9d4472ed9721c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_13 : LevelN true corec_T 7 c_d7_13 :=
  c_step7 (c_hints [(192,0x26225b96e0436c631b436fb8b5112d1bbbb5ce739cd46f9f0f259f8dcb3999a279b739cb6600f6fc3e7398d334dc8440067339f07f390337776bf1d7e39d5e7c3ce725e1bc6e5f1e678744e89f876d26f6f87e1f87e1b7c64bbb4efc75ae69a539a6110227879e1e36efe1fc6899bbbb5b6db689db6db44eda27695a05bcadccb6db736f8796b51b76bedb6da18c426a526c636e5b8bdbedb631c),(192,0x2beda4454418c426924bc3e79fc382def2b964b3b38c972e22b7c3b689bf2f2dd5f86445922a90d9e49a7fc3222a235324904407a45dddddc51ebcb88888b76817b1bd02c88888bbbbb75756b1bee9111117777502ca37e8de8164445fe7c888888bc8e4445c444444444572bf46f24bdb6db6e16ed7cde416bed2b732db689d13b6db739eb3f0edb6df0edcdb92da247db3b6db6e71fb6d4),(192,0x473e4c5347262391517f490652fbcb0656d137b5edbb5cad2b4a157d8df2dcb72637b6dd25edb6db6db6da276d13b6db7c3cdb9b689b91edb631c8c6dcb71ad54bed7db6db421b6318da135293739eb5fc36b5cbc32f0c815758df3c3cbd525ef6f6f6df0eda27e1f87e1e6a37ce82fe1f877baa7e1d91fc3bd44c44f0f3c3c6bd14bed3b7b91deda9a536a6efb8bd444f0c5bc07b50b7fcae56965b9695a4544ed222b48bc3cdb9a27694b6cf),(192,0xce7210e6318e42065113200ce6713b7e720631111137731711113624e69bb1111777731eaf53762222eeee64dd8b78a6fc9be1117f4b0888b8b0b088825128904812121026e666666eee66666e226e6670dd53766f75e5376ce6e6cc666ecce6a3b754a5eaf57888f6d0e5687222ceceb25cb88ada276d13f0f3e1e494f),(192,0x1294da6b56ad9cd7bbb3b3adada2a75af7767b35e813ebc89889d9d9f27cba882fae2ee353353e4a53ddcfb8e444e05b6db58b6b5b5b7adccb70337b6db4a2a76db6e7252db6dbc4edcdb92dbbc7d78fdb6c91e827edb6db538fdb6a26225b96e0436c631b42cfb8b5112d05ce725b725ce6dce72cd9ce66e5cb766b9ce666dce725cc36f06df9cab6fa6df9),(67,0x18b6b5bc5b6db72dcb71337b6d2db6db6dbd6f13cdb9153b4b6e09f6db18e4636e5b83c795b5417d5a56da10db18c6d093ef36d)]) (by decide +kernel)
def c_d7_14 : List (List Nat) := c_states 16 [(99,0x2257b44736f44705ae81706630f688b2ce112bda239b7a2382d754472b9a6c11da2382d754b833472ecdb83319d6312d1cbb15c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_14 : LevelN true corec_T 7 c_d7_14 :=
  c_step7 (c_hints [(192,0xea7dfb07dccccdccd9d9cdccddd6d6d153b15edc4f35cb166e0e7eacccbc7935705f4c5cdfdfeb3055f41b353ef87deccd17e0d9ad6adb6f65b96b5accccd6b356db6de279b7368a9f476b334f1ef27d9982fa33d9ad6085a318b065f735992966cb57abcc59be713cbd6bd66b789da2a7ccfecccd966ad789de94a167f89b33029fb93ecc857c8cf66b0dad4ed4d99296617dc322230),(192,0x31e971ef133c6d9998aa522f16737666bcdd98ab524adfdd55be2b794a55bc88b31899bfacd85c476c6c6660b45a2c160c8c8c1888bb0e5dc445c44479b9111e917168afd15e491b94b2b7ae6e4febee6e4459844c472ec3e76677d1c8f37bec0e077d03de7674fd7ee3d455f9157eee685d76567576f8ed7d7575b3a76a96fe0e7f6cdf3a5bf359bf191ebcf98a68ecc472eae0beb8aabfbc83),(192,0xae194ac52b716a5cc3f30acc50504e7ca50c0a5e8ca8fba2df248762df2552dd96e5ce623243df60710c437ab92724e0b74082fb3b3b7d423c0c18f81940fa8f24c3e30f81e6640e06450310318e7e44fc0c109d9dbedf715787de16e387c8f6f285be7c97725c8b7cc16e6e86949a93526a4d49a9005b6f00001000840000000fbdc0e00000018004000002000cc44cc44dddb666),(192,0xe07ce59b79724abc96f988f7b79ce73962df244ed8e62188721c9934ca041919c916f9cdb9ce6b9ea3e5b0fce460ccc8c8e2cd615fac9673336e739294a25b94a91967b6528de4b7ce7af2a7afd6de5c94a5884a18962129501421502931c3946329598a5df3e52b116a4445050c6794a08161e5e294b31963ccb929739cb16f2f36f2bf4a52c4250c4b1094b84d0b74050854),(192,0x17d81f76665f621e0c7a2149a936fb03e63f03f13f0322ee093fd032cbe84831e88783128e64939d9d81e3ed23294b8fb2896f9c33ce36f0a5e8b788621fea0d0207d59c671e16ffdc1e0ffaec7fd8fa0c508f3e9061061907697dad8f920e88afd20cab0fee41e0f07fdfee5fb8ebe7265be739c97314be62188589da99408323261e736e739ec3f3918333232308ed9cb79e4e7e5bb3c67e4d8fe739999cdb9ce73607),(160,0x294bc52f178bdd85ebcbd85c294a5e884a189621e294a9f85ca6a4a936632b14ac44529f9fe291116258899e52c4a3c52954994632f170b9999c56adcb85294bd9985884a18962149a937a32b314a7a7ca56e2d4b850b0625884a18b47330995c32f456f9d985e2ede5ccce)]) (by decide +kernel)
def c_d7_15 : List (List Nat) := c_states 16 [(112,0x472ed17d2e0cd1c2257b44736f44705aea88e5877a1c11db0efa37833472ea07833187b445967688e0b5db2e08ed147c19a3b44736d7779e0cd1cba05c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_15 : LevelN true corec_T 7 c_d7_15 :=
  c_step7 (c_hints [(192,0x273332318c6318c6318c6318c488a45222b7adee2886212fe917724d49ab1d31f262fe9117171511c65832e2da52db6da45e2e2f14a52f44310a4d49ac52b717b30acc58962ce7ca58b44a5c26570cbdc52978bd8467995ba52f15bc50710c43fd0ff507dddfdefea4d49bfd418b1f963e838d453cfa41c50710c3d90683ef3e9cf41b15517f7fbdc71e0f0683),(192,0x3356d886216b59926a4d6276bf6d666e6933dadcc6b5b2d61b3781eb6dacd6d6b6d6b6db6db6d6dadb6db1b621886d0a6d49a97aded36d32644edada487db6c723996c6d895517c1f6db9996db6db9b723c93ed70f6d6b6b696fbb7b5b6d6b7dbec0efb10c4293526df6077dbe9140e07127c68f8195c1f99032281c6071a73e44781c4a37d81c939d9d81d2afd75bf6666666625294a529),(192,0x11113910888b3d9e2222000000203800050ef007f6e00203801c00001a1a6686991111b93780022122ae7a8ca52d5ce5e6dede85dacdbe52f4dbff6bfb1a8ff7fa83aa41ff526a4dfea0c3fdfeb17f58aa89b0ff720ea8e3c1e0d0756666ab35b5b7eb7aae1e21885bfacc93526ff50691d5998aa89e0f6e6feb1c6d836b5ab6daddbd99ad),(192,0x6675e2f93bf600ed2aa695531b370fbb331c348f5c3d708e1a0c26e1b365c3bd3e227e5bab5ec70c30470d348e427e5193a3295c3cce31df3477cecc4adfc53bf666764b8e95534f01ae77bb332753fd7e09c8249cecc1f3b0c7ce9167924ff64b274104e4523f65092fb3b039dcceeeecf67b3d9e4a5294a5294a529ee153bf0444ce0cc8e4a42529484444444e44),(192,0x34ee00190040ef1b18a35808cc99ae787703269b1a6001833dccab90d957e09dfb2b37ca33cf1dd477b8ee54b98ee95534aa9a60d0208ef91de08d783eeec1f60ce3c1821f843f94a4cf3eb298346c1b39ec5545787c1ff70683c1f77704efc43eeeeeeec515fbb3b392aa7caa69e4f41ac63ee4045f82720eee18d498c6c31cf9f622eebf3fc31911653914cfeca1270c73194a31f777600ef3333477),(16,0x335739467f01800c3c778)]) (by decide +kernel)
def c_d7_16 : List (List Nat) := c_states 16 [(117,0x23975cc2b8239754472ec3be33c19a39744b833187b445967688e0b5ddce08e52178239754472ed175e783347688e6daea88e5736770472ee8bc11cbba5c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_16 : LevelN true corec_T 7 c_d7_16 :=
  c_step7 (c_hints [(192,0x880fba200111133111111128977ba2717167077dd9e22ec91093249c49b4ef2ee2ece78fa0fa0870c81900fa0fa1b314beecb7216766508001cc7a390f00994c80d4fbe9dd999077966cb52f54b8cef9c9dedf1bd8db63755fb1a4efd8c437ce627784ef6a35829deba1742e8c81901742e846c41de6518b3707383f05fc930ee000e63b1c72116dc04ca640),(192,0xa803c778e083bc693002332015ce7877a9a6c69800151c5489d0e4e87222eeeee249fcd27f3067f24080b0645ddb07ce0f9312d1c888df7f11315fe22fe920ca8bbb8877dddc5dc5c43b49fcd27f3e70fbbb90206e913dbbb5f7f7666773372720b9f1d3fc8c9d194bd5eeeeeeeeeeeeeee4a5294a5294a52959dc6cee3b877044448484),(192,0x2b54e69a734c4d73b3b3a8107e1e748a767698f5a3e7495f7cc9d229d49d4e73fa27e75092fb7d9d9d8abf039d9d9d9de55fbe77ecccccccc4a5294a529cccc4444444444444444446222226ee62e22226a49f49b1062e4445dddcc0a3040101c381460a308445fd242007161611104a25120900848403355e77a933f80c006000),(192,0x1be3ad7e77b32ef505dd354e69a040d8366583f56662aa237ddb9bfbfd662abe8366c1b7c6d5f8eb8bbb32eeccdf1b3356a9cd34e69eb3fb2040d966a83ff1b3373599edf1e63313626cd957ed66b0d9820f5ad59ab5ad6b5ad7c3ad6bf1a6a9aa734eb9a75cd729540973bea323c8f39bfdf5aa6266552a85544cfbfe3ae6656a44c89d6d4abf6d6b91d5ae705dfe3ad7e366cade65b05df4bbbcef6f0fe3),(192,0x199b998bb899998aa522f15577b00c010a8218e043050004266feb2121eed8d8ccc168b4582c0232300459c80010e00075dc0043870a1defdb81ebb9400004224ece7834cd3434c000e8e1d77eb9ca3155c862abf5cf4bbe5776cde616cbbc577ea5f97749c6938f4175834a4c1e9af07558325df83915e060fc1b12d1d8aa881f7f760ffb8341e0eaaacccd56),(76,0x4aafc34bf777772fe05bbf00001c066ee9bb8addc003801c20771aa6008bdfd37bf8044eccce4d0cd37820e000ca38e622622)]) (by decide +kernel)
def c_d7_17 : List (List Nat) := c_states 16 [(100,0x968e423bcd545967466322c622271ce112bda239b7a2382d754472c3bb982397576f0472ed23e08e5d511cbae785c11cba15c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_17 : LevelN true corec_T 7 c_d7_17 :=
  c_step7 (c_hints [(192,0x62646c6c6460859a2d18b305b0304646603437baefe1d8eef34bfaef9e5f3cbc00bbb859dc01f1813bb8037770026ee2a389841dc1400073c1daf7f2662687a1f6ee6a4d0ddfa1800205ddc6d1c6eeea1bc8888bbbb8aed797111116a9826f54cd779462e4445dddde18f0c1004070e1e18f0c3111739e444004422c2c22420944a24120109080),(192,0x66b93c3b3331b537cf79b935cf78018000000000060080016780370e00401100000888b3d9e2222223792735f7722223726f0000000000004eef6000bcbe197c00080e00210008c400000ccc5bbd998476cccdf1d6b9bbd992766662d4a9bbcbf196377b300cc0713151c4c7131c4c140009999ccf),(192,0x42deaf7661dddd96fa7d74f89eedd5af63868c81d961284f40c3a3297a3cce63df3b32ab7f39efd99487ce374337acd7b7bf74ee6620e09c820b72bdf377db2d18f3c39177331fd47b964ea120e09c8085f60703bee6777767b3d9eeecf1a82bcd415e6f1bc6e4de0023ee0200001800000fbde900000000700100000000c00066666666),(192,0x78393cfe7bf5ef355eaf7818991a645ef880ebded7ed2f17bd1ee6e866e868e3a38e2ef7a700001c0000701d7bd4459e0b8700001918c1dc193007729efde87eeeeeee0bdfbb3457eecece3743ed0d3c6f79adef7ee41c13900c7ddc3876bdd8396be7d88bb9fcff55ef222e1c3ccfe1bde0870c73194b31f777628ef31697ccce7c5ecf7ec51de2f2f374337437359defdce1e66204f5c21def4),(192,0x425de81065ef016bc7dfbb07dd83c2de6f7edde3bbdb778a05e7d79ee08f705bbd9d77972c7cf8cbeb7bd8aa8b0783fea0d07fdee03537f79efdaabadefc4c4619c4f7fb5e97b9ba19ba18f2f1e5e00090fb800087dc6cee00bd006f76dddc6eee000056ee22cf161861de0c3007a1faf0fd99999487cccc3526a4d49a9cccc00200800000010000200c00da380080194700200100440),(192,0xb77f838e8beef784444a425203571b9e6f76bded919edabded065fe975bded2bdd08b688888889c898888893526e86937434a4d4a4d49ba1a4013bbf72c6d5f1bdc66ee3af70888843ba04d00d081999998eabdaafd97b85efd9487c3261f33261f3cccccce0f9993ec8e2d7927df23ca62662666776723ece4645be56f7c8f3ebbcccf2e17a5ef9cb5df85d98bdcb21f3c993ce6677061fd0e187e53dfb3617857bde97ba5ce97cbdd8f737433743),(55,0x8889c91abb3ef1f77bdf111112f74777a77bdea32f0cb93ef7bb7ba511111294a5294a5294a52b77a32eee21f76)]) (by decide +kernel)
def c_d7_18 : List (List Nat) := c_states 16 [(107,0x2397591f0472ecfff0472eb9705fb3954476bba198ccae311da239b6bb0ee08e5d1ffe08e88e5daf70472ee3b823975adc11caa239752dc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_18 : LevelN true corec_T 7 c_d7_18 :=
  c_step7 (c_hints [(192,0x4a5294a512d6888888888888888888cd863bcf8c3146ee087805e42febee507ba2205314c521484444408dd4fbdb3333333191372fbb706af27dfd9998c05f71c31f78c18007708fbc3743ef6cccccccc684d9ac6faaf37b33318002fb803801cfb80300180096dc00cfb801800800200085f002003000100440000),(192,0xb1df776befe22eeee224a52924a49294a5294a511111111111111111111b9797ddcdc459d9c09110298a6290a422222044d5ca5f796666663afcccc34527345f7946af34b333000efb80400000180002df7018012e78008008004006000200880000dcfb37dd998c77f1b37c68ebe1d7b3eff8d5f764a5929),(192,0x46200000eecc39f67392ee2e8733434cd0d3eee70fb90206e513dbbbb3399b870773f3a7f830e8fa3e2d55f2f757888899998888999988888dc9bc000000000000c0101d3bf800330000210008c400310e00f0de46fbc9294a49292444444444444e9e5f2bef2ee24a5294444e2e2ee),(192,0x3801c000a400011461ca30e4459ecf711a1a66869a04044583ee0ddf5779315d1c88b8b8bfbfd22eabe8322a20090908b3d9ece4d0d33434c000000870675dc3aee000010e1c3fb72f301aaf9c604c2e0111167b3c44446a4d491111a935200000080200000006001d1c00807003000108),(192,0x18d4d5e6c7ef3726fbeec0000005fb8123b80000067ee030010008008a3802677006000210008c4000008888444400eeee4444e422224a529444424911125294910fabe42577a12222102044088111167b3c44446a4d491111a935200000040240000007aee006abe002),(179,0x777767b3d9ecf1b89b35f0e6f1bc6e4de00000701c0000001800997c00800c00700100010800462000006222226ee62e222264a588889294a5111111111111111111888bfa4091138b0b08882512890482222204617da7eecc633e5b38cbe43f76949cd)]) (by decide +kernel)
def c_d7_19 : List (List Nat) := c_states 16 [(97,0x11cabfff4198c472e9e70472eabb8239747608e5d097825a39546630f63111659134e708d2bf688e0b5da2e08e5511cbbf9c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_19 : LevelN true corec_T 7 c_d7_19 :=
  c_step7 (c_hints [(192,0x26e75fdf35ae5acb6807b6735a9b1a66c69cecd9901f3a8104ece913cef087e63ce8f7fde593bf30f0e45c3b83f5c5b9fb13fffbc10bec0e077d9b5cd996afc7fbfb33333331eb7549e7f7afdf8b57efefeccccb5dc77ee384fef183010ef0dfb8cd5fbbf7f666666661a49b35bf79b9abcdeccccb9de001fdc01c005fde00c0060015b7000fef00300332f801001947002003000100440000),(192,0xc000401100001a20f5ce59b35ae6b5ce739cd729c9b93634f31a79cd729940832339ae4e77e723066646415510cef9ce6667244f36e7394664660335cefef57fde6d4d8d3ae33f80c0000060551500001a7701e7c60ef071808d808cc99ae6ff766ae403726c69e619fc060000030e01e7c6e1f23200005f6e2d),(192,0x2a407a222333325294a5294aaee8c8888cc1eafb029dec1983304b0ab333559b35c9fef55fdcda9b1a6ccfec81033360cd77ab33155174eedcdfd641b5d9b65ab9c801eccd966ae4dc9b1a681033367577cb3373159ed9cc6626d6b6599999999b35cfe1d9998d49a93526a400100000000000400800547006e1c0),(192,0x8800015abadcf047b03f2133e4c0fcb3afa75fe07e740f359366c81e6d6af3440f3726f01e00083c000051dc0006b6e0001001800200559e00dc3801000100440000a954b2e33e6a5d92369366d4aa691b93400f80280f008000000000200068e002002001c77803000100440000002222333322223333546f5),(192,0x20fd60d6cfc0fd548efcbde22bc457a60f06c574762aa2b1dfdc47bff50683fed536af2fb183d40fe72779103f9a65f2d079ba939b5079bdabcd603e6e4da03e00703e0002c0f8023bc0001b6e0001000747002000a8e0031de00c000401100003237f241fd999984cbe6661af666901f35b579bd999800283c0e000000c000190780800da3800800d6780100180008),(102,0x62262266662ee264b3331252494a5288844cdfd60423bb63633305a2d160b22222222222222222222044408afb97df6aedabf6aeafb303fa07f3c679903fcebfa0f37c166f01fc18a)]) (by decide +kernel)
def c_d7_20 : List (List Nat) := c_states 16 [(104,0x4736f44705f9a11c84f423975f423b8ba11d21e8471ebe84758e84747ba11d3afa11c7ffd54472efff511cb2f7a88e58a7a88e5b97a88e51d7f4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_20 : LevelN true corec_T 7 c_d7_20 :=
  c_step7 (c_hints [(192,0x94b25294a5294a5298c6318a24251212ccccc333b33366b9983d9999294a5294a51109998c2fb136e1db1b18305a2d160b2232222222222222222222304444408d1bc8888b3d9e2e22224a52922224a5296222acbe444889c58584082512890491111111111111111111022204),(192,0x1fd2094631e2c2c2220c6318c43164a5888924494a5318c62840908171715a33beeb788bad228c6318c6318c6318c5ad68df75adc12cecb42518c4318c6310c5294a492924a5294a6318c5121289096d7dbc1ecccfdb59ade65d997f83edb83e2fd8c6318c6318c6318c42d8fdcb42c56fa2e2abd6cfb4b10fc6310c6318c4316),(192,0x3b8b8888988895cf2228c6212c2c20946318c6318c6318c63188631886294a524449224a5294204840a318c588988999b998bb8a3188499bfac12f2ddb1b199a318c6318c6318c6318c4318c43164b3331252494a528c1918346318b11111377317111146318c6318c6318c621222),(192,0xb1bcdf7587961f939de399b1fce61ed1be65d7e530f8c3db3b9b5cdeb9f96d63e592c5fcd7c45fc92b1f004554e318c6318c6318c63148862910c52beb0948484848090112022404c4462199830f6664736666bf9d6bcc7e3189333551d8982d8d8c168c5a318c6318c6318c6318b06318c6218b332599294a5294a519eb7b0646460c98c6318cc6f22222ee),(192,0x220444088888d6fb6666666c23b35e6fad508e00266648bec4df5bdb1b199a3168c6318c6318c6318a4583148a44316df5b00cc02424242423058064601311188222b63e45dddc445c44c4446e79110038b0b088a318c6318c6318c63148862910c52120802012909e08402101111),(192,0x88888888888888c111110222221c6f22222eeee2e222262226cbe444889c585844518c6318946318c6318c7a222418c631886288888888888889c8881110222226c6f77d9e1fb87866f6dceed5c3e70fb55d78b2f787da387b5a79b029edcfb5a38f95ad8bd62f917ed20e3e88918c6318c6318c6318888631886287eb44444444444444),(192,0x14b52f1730b8b87ce1e5464dcde52a15198a52f4652f4712c43109425294ae1d5ee8beb94215015c3294ae1edcf047db2cba11f6942b6427cb6da7d965e760a79d023c97179c5e76748a76773070f424c8dcf37cea4ea114ec0efb7d81c0efb10df43181c433b7d7f5cece95ee8104ecececedf675998b8fb332cceccccf9beb5023d1109998a2fb135d6f6c6c6668c6318c6318c6318c444318c4314464),(21,0xf7d96d296db6d14dcac479574ac85394a566)]) (by decide +kernel)
def c_d7_21 : List (List Nat) := c_states 16 [(73,0x33586631ac6758c4b1888bc722fd9c238afc239efb44736c2d08eb47d0cc61ed11659c2257bcd74)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_21 : LevelN true corec_T 7 c_d7_21 :=
  c_step7 (c_hints [(192,0xc4d89db6db9ca5a81320fb4606ec3b6db6c3b736e6dcf9cbe7b6dc13e5b4757a23ed3e82eedb6db6d423edb68b76d52d4ccb5313f0fb6d2aa2b732dcbc3edb6d2271b621886d0913b6db73940de4696a041fdf68b6d5bdedc8edc8edcdb9294a44794a5195e765e8de88fb77d7957d7a91e5b4ac52b11e2f529488a84996bca542a1114bc5dc3ca598cb1094312c42598ca529529172842a018daf728c6529463),(192,0x4cccc445c44c44445a87e22666622222f17a24120944a241266662222eeee42ecde409090816f6f29577787eca3294a1fb2911f6e22edbe3eacbc11e98345d3ac1a520f1f9e3f836c29f8b783c1971f6c1955160fb8f0f8a0e21887fa141ff7fa8341ff707fd408083783c1cdef83c1e0f07fdc1dabb4ebdb6809fb6db6d2dbacbda96a665a989dc7edb598b76b5a96bedeb732d8db10c43686d),(192,0x4453a448101551f03739e06e27f08b088adcece29579f2220df4b8afb032222ee8946fa4453b039d92646a4afb0322a3e76ce79d313f8458445d9d9db9b9329e444274b8a073b3b7d292692a0dce9111772124e9114eb0afeee723fb2177999d999845dd2c7f591e590bb66eefd3fba7f9b33399b8b88c8ec27f13165f8f03bec0efa5e8cbda3be4eb7af3a787e40ddc3e22262),(192,0xbd3eb21e073b3b7d4da9a6d4e7676767480f9da85e76776f7460deb0e127504939d222623916666661666631117d1c88b3330b2fb7dbedf4888b333224128904a766d73bf872222cccc4204840a76fb3b7d81881e077479511efa59d9c4456948ecf2a2744c88a8afb03222be9144310cec0e764991a92bec0e7500f3bb4790b1f3a59d9c445d529b3c87379d222a281cecedf48d4d24c1b9d),(192,0x15140efb03be9269d11c8bfa8329ded39d683c8c17163c88837c19111616311cd8f2c222363cb3b3bb888b98f3723cdc88888889857e281df6077d9f1e7c725cdf5e7ca763173b107bcefc63cb037653cafb7dfb5ca0649fbd63f207903c4a3e06227ede43fb1f6cd6f818d6f8c4a3181940c992b6f476b6d88f90f03bec0efb7dbedf60703bec437d0c60710cec0e7649a4d49b03bececdac6d729d28fdab1f93b9147deb21dd8fbdeadf3ad5bd1091274a74af3765cde2b73e7965fc63dbc3),(90,0x11167122f3b28fea73e723f6b79d6f5adef9bb761c8d8f621439b2fd4dba69db1e9a6b874d3d63d34e2b7ee4d324d3aa3cb977705e49fe83c1775b5ab1ebfb98efdcc7b9406e5479269d16f047a69914eae53ab91111676711b2e5c5df9b816e4c40c722)]) (by decide +kernel)
def c_d7_22 : List (List Nat) := c_states 16 [(79,0xeb1896311144e45e3917ece095e11f17e1130fcdb42381dd08e1ae84764e8584718e84748e859642d74)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_22 : LevelN true corec_T 7 c_d7_22 :=
  c_step7 (c_hints [(192,0x8904a24126075dc9f622705cbe4f911666621024204edb836f5e3e7bbdb3f7dcdc7d71fcccc8bbe663deb65fbb8f3dee66c45de71361ef253a45c31d28e247e93f9ccccc693cc9f6e1d5e5c7f256fddc87e39dbc311bc538f0a21f67b58c9f6eb05f38feb1dfbb8f74a1dc666f4693e3f77b6df8b7c23f777e666661111616111785e4415bf0b3332aff3f63eb9999984444444553b5bb1f5cccccc22222a0dc8889fe6c5ba11eff3),(192,0x44444f8dfcfc7f466f9799f32a7c54fe5d97e553f9e6cd56d4a7ecbf96653f9949d4ce700249ba4f24c48ff2eaf927d24e437ce560f143f19261cc721243f3bc1b0757e747709de19032026404c813a274666666312f1e59998dc9b9e3db33308237393e4d0eb053ed999857ebec9f2f6de1b7ef1fbddec444bc79116666666666666631117f488b33333333331ad27793ec453abc878f222cccc),(192,0x315c32f46d84d2ccd5ab338677bd191c3666295757e6d3fc99bda0b3db5a7cb4fda1cbf209f6f35a35beadce5fb5b34fe5a1be86dce8c631bec6318c6318f46318c6318c4318c4314a5294a5294a5294a5121289094c6318c4137f469feef99fbf8fef65f804fee672ded5b729c72f869f6353f9c3fe7ca3fa9fce4444a5294a5294a5298a4298a429410da222222272222222220444),(192,0xd562aa25da96a5e8d26a69ad6bddd5e70d37d7a84aa0e66eeeeeec6666c666666e666c666c6c66e662f179999998bc5e6666eeee666666eeee6666715e52b8af2fdb633616a5e666b70b9d1b32a6ecde7d825601b3354acc5e8e2d12b3338652e136352c5e8cee76c66cead7999af71c3ca13d9a5376f73ec1c365d),(192,0xccc8b05a2c166666ead7b3331183230670ca5e8f39b9b319b99999999bb2b8c27d6c8f662e6e6a6666d3daeed8b52f46de1bb79f670eb52fdeddebfb9f6690394a5662f14b5b4a5b70b85cad3e52d3f6db25bca58c5a312b158aa89fa5294a52978b1094312c42e194b84d26a4de8cad807ad6acd5eead7ab5ecae7f1fdde9bd6a88c895),(151,0x2b54a5e6fdb6173a3666b454caccc69bb639ecfd66662b354a5e8e2d10c42c170ca5c26c6a58bd1b86d5eaf57edb1c3ca13d9ac4f6bdb2dee1b336a6ec8e7b2eb15c32f46d6a69666670d9ab570cef746408cc0a56e6666cc6ccccccccccc26666a3b13636333316a5ec)]) (by decide +kernel)
def c_d7_23 : List (List Nat) := c_states 16 [(89,0x11ffffa22fafe8cd128fd117fffa237afe88dfffd11e57e88ba3f90cc623aad08e82e84708e8474ed08e9ae83da3a334736d74)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_23 : LevelN true corec_T 7 c_d7_23 :=
  c_step7 (c_hints [(192,0x2ea5df77711771167253eeece22cece22222a8a6fc4fa977177774783d1e0f551d6e27d4bb8bbbba4f7e4e1c9c383b746de7c7df77e3666663333766f8d9998ccd617b366663478ecccc5a979999b333199ac4f66ead79999a3c72963c7ee6666e66cae309eccdd5723fb99989a9a989bf76c5a97a36fea0d9c3ad440fb0faf836),(192,0x25294a5294a5121289098c631dd5eee7493dccfdef2ed976527ded09f7b9cba72f927dec51f97a3d97b47893f284f222de84badaf58bfe67cb84fa2225294a5294a5294a5314853148528888888888888888111022251112137f7ed4cff19fc92cf8b3e99fc909e31be6397c851fe47e651c34ce109e59825e6d7cc5fc9309f00613f49f09c91fc27babf09f61fc279cca1f8e130e6390d21f70c3861c30e18c81901320264070cdb785abee18e2e),(192,0xe55dad9fee5eab97aca3f3b98818ec4d404bd311cb28faa66dc216727931f495e92bd07fd41ff45771d36b3f207d477f59fc1c66fc191ef7abf7579f774aec577367f984fe6e5f86cff767177d1f64fc613f39bf176a3cc9f9c94f916c8bfade536b27d21fc7abcacff656ea1bf76a1f543f10adc361bc72cf8590ffcef275d59f3fdfbc17193fbc7771dfae4fe2bde9c3bc3bae8967c61ee7dbf1b7df1ffdde7ab8feea4f8b3f6f39d2ced27dbd1cc6f6972f6a51e227f2d0f461b73a32b7097db5fb17ed2d23e318c6318c6318c6318c63188631886294a529),(192,0xc181c30504454a79131112e5f222006666661666662616626266649354dc93523e444512094482599993a274100402100840660cc13a27431131166611337f588b3333333333333333319998aa528b05a2c16cccc66662ad491832306cccc8edca503dfddcfabdeaefabf749fddc8ba645ed9fa),(192,0x168b05b33311111111111102220444444444222d73e44c445b97c8891133333333330666666625294924888a24128904b3331111111111110222044444c444446e66660013331c5f626cccccccccc4ccc4ccc66662d4bd160b4582d9998c0301c2a118046),(192,0xb3cf9131111e5f2228c6399999999981ccc0e6646318c6318c63188631886318c63914a52924911121024205999918c63ddfabf7eafddc9c8e8bae4a48f3e9e7f99dcf98ba57aead73e5d9d9d9727f59feeeee4878e90f1d07ddfd4083b07ddd836e66664442666b8bec4d99999999983333333192cccc94a5316),(85,0xdccccd18c49999e2fb13666666666607330399918c6318c6318c6218c6218c6318b259999294a51832306cccc8c63122)]) (by decide +kernel)
def c_d7_24 : List (List Nat) := c_states 16 [(68,0x8e4bf444a7d16114f466b0b2f0cc8cc6758c4b1888bc722dae45fb222ae4af4668fa3f974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_24 : LevelN true corec_T 7 c_d7_24 :=
  c_step7 (c_hints [(192,0x15ab1154aa544e8bd488bbbbbb8b89c572e90bcb88b52cc646a646a6924956a4455224e45c82120666622622222620319117377771711faf2ee2be5c4518cb31959af252692493333111111212221c863222eeee18ca5f15fdc52978bd1e8862eba351ef3e3e7f9bce7e62195ebab3cf976767777744310f7f7bbbfa93526e0fb8e3),(192,0x899998888a24120944a24122f179999888890b10e4090908177770c652cc6c52b11148a544919488b8bc52f17178ae5ca1795a452911148a2120c4a2118ca55264cabc8d4924a632b333113111113104a445cdc52f1715faf2e12be569333311111144a331914888bc5e18ca552654abc8d4924a63296636),(192,0x106431d6aa07da9d7ca7b156a44a8b9422f757cb06456a914999854f58caccc91b714b167cd76db1b9a9ecfebd950e617b5acccc5666a962160c5a212cc63194aa4d49b34a2ec6a592c598c636a954999b94f175c6366628db863e733fabb658df54f6095da50fa17b5eb14632cc62cfecd6a6d6a6964b3330c6cd5aa0a2ec11900c6f7b94a4444c44c44444dccccc445c4585a872e2c2c2),(192,0x734afdddcc7beeeeee2222495fbbbbb8ab9e39a9f5eeeeee2eeee2eeeeab3af54faf77777177771777705efd9e3c96f447e78ec452ebebae44445dd55dc4444444445cdbd5482c888888888bbbba577aad03e4444444445dddd20b12dc88f90591313311112baf52a222eeee6ee62ee22895cba4af97116a598da4162a7b154a45fd2fe8d5f2),(192,0x2eb0d3fff72395e817ca277eed3defb7e96ffc7d0f781ae4449a791131616111111777711171085e5c44585a872e22c22206dc32780bfa47c8af5797a9e445120944825dddd0bbf3ac02fbfee4532bc9d4f2224204840bbbb93b752ddf8fc1ef222375edd766666eeaf7749ecccc592bb18aecccc45a96416cccc4cccc45e2c82e977d6a607d9998999988277ee53de41652c82fb20e507eeeeee3de),(192,0x445c4585c5844494a5249222289048251289049294a511111091111110822222044444e444442222d3c898909088801dddc445c45841ebcb8b0b088949c64ea4ec8f911144825120977770c606304401100858872009080ee1dc0630318035c882f9706efb84f2b15f842fe286dfece34f323e526bf02f9156fdc687d177),(21,0x889b4f226204747222444eeee)]) (by decide +kernel)
def c_d7_25 : List (List Nat) := c_states 16 [(70,0x269f0a03f09c7c2faf8533e12fbe14fbe1047e1237c2dde10ebf0b91fc21e154e74452be88febf974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_25 : LevelN true corec_T 7 c_d7_25 :=
  c_step7 (c_hints [(192,0x21814010c10c10c10c1116e9e44c445f47222ccccccccccc2ccccccc2cccccccc6edfa9b5d3dc8f9111448251209666662efaeb9d3c00f22224204840b33333b732dc04fe1ef2221d3c89882412228c63dddc445c4585c5844518c6318946318c63120c6318c4318c631e8a5294924888908121024a5298c631),(192,0x19999507d09c02501c05018301f41f4356657cf5ca2eecc3d5fefb902fa953d54fee345a53aeaddf5739ab2b88fd27cf79797a3da263fab993819f58ce1c351a0fe1f9adf88d7d7f9f4787faab7eed83ea6ebfd3ea933bc5250f7de73bf242f57e7d3befe49dfb8cf72edc9b7c09f23ded4954a2ad43cf53f3eaa00a96edf4fae616f825eb2a38fa93e89b9c6f5be7d351f54c9ec9d6364c351a0be1fb2754387ec9e86f64ed0fd410c210c04a),(192,0x7bba8d7d505f5dd9998d6eb233d9385250eeec85e882faeecccc6ede9b7a09f63decccccccdccd8cc4d8d8c4ccdcccccd8da876e66c626eeeeee66668b0582d168b058bc5e2f17999991b01760c8c8c1bbbbbbbbabb72968f7b577079f4dd5dd817d7003333133313333333332a69b12758f06a341eeaae),(192,0x8c631886318f06318c6318f46318c5294a51229282529a4d25294a5318c6316a803d63cfa6ad3feea457eaa00a86cfc67d738b7962f5958a7d14fe26ff9beb0afd751f13538c63148862910c6318c6318c6314986c252112025009028048484c44621a8bbfb4ccd5ddc17d33666609ef33333333333333333331ad37467b478351a),(192,0x32948f9cdf2f54927f9294a6290d468294d525294a52c3688888888111382222222722222222222068abfda0b355699a318b26cf267b6096ff45eb2a94f929f02de7cbd5449f1a3e3fd8c6318c4318c4318c6318c6318c59296448a4a094a693494a5294c6318c5a91e7aa79f4d5e35eba8fcff4631e8d9fab9c1aca0913ede5ea824ff4489c631),(192,0x5569991118b67b33db2d37043d65491f94fbc6efcbd5531eb47b252d1486a3414a6a9294a529e1b4444440888111111111111111000ccda67b323132313336ed999b1a8176c666b8deb59a3d9d36cccd160b05a2d160b16a59c3e51cde5383d9c36c033008d887601918018c540c60630318286ac79eb9e7d3544d7aeabf3fc8899cd9f35cc8a),(192,0x1831830888ccca17d98313151d899ab676666c6bf9db199a0b7d6bb47b33259a2c168b059294a5294a51191111111822222044444444444446aa79ea5e7d3564d7aea7f3fc00eeddf57392b293d4ff7f2f54cc7f57d3664eb13261a8d0588ff31afaabc3fc64fb9d0fd72271d17e46393804ac9fde077015c064638646323028abfda666),(80,0x128abfda466aad33001bb672b3db1d37b83d653a9fb53ff1bdbafaae63ce8f60cd9c6d138c351a0e21e71f1afaa843d70f9c661b9c7e87d82361eafe0c260c04a0306050183183)]) (by decide +kernel)
def c_d7_26 : List (List Nat) := c_states 16 [(63,0x16ee4777204eb0cc6758c4b5978513e1117786630f688b2fc7c24f7c33187b44597fb3974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_26 : LevelN true corec_T 7 c_d7_26 :=
  c_step7 (c_hints [(192,0x252151eaaa80f5aa50bed5554552aaeaa193faaa34fd0b1e9aa35341d57f6a69fd2902581fa15a9115160f9753933393132cfeb0d880f61b5151673dddd5ececeee4f24d4edb0ed626810446ec3eeecf66aa0f5aaeb3eb555aaa520c0989947aaaeaaaaaf1165656009f5c545c9a4d51a9d1a9db5444ebab54a408bfbe81115167b23),(192,0x2d49a936c3cdb96276d341eb54117cb555aac6a21c0c7221a0d7555556d22cacac413ead2a2b6b6c6a2188682445456a69355bfbe8dc8eab369932276c631666b0becc16260b1334eed999b1b60ed8ccc85beb5ba3e3168c6318c63160c6318c4318c6318c6316664b3234c1d832323064a5294a5294c6318c48929050),(192,0x316a5ecccc66775b039eccc8c19183756bd99983db94a27bdbaecf6c93de666666630c1fecf6e7d5e117fb3331b7e77b3db9657f59fd9999ddbb36fc13fc7bc8a3510d063510d0685e7ad5585f6aaaa229555b54567faa9b4fd511e3510c4341ad488a8bfa9aa37075471ff5076bf636c732d8e47c2fdb6b281ed6a2a2b7adb6db4b6e5b96f5b10c42c4edb6db6de),(192,0x324fc8ef55cef6f7c3bdbd763ef6dc8ed2269bd4da9a6d4ef6d4eb5ae6b94c8d020fef7a2b5c8f2327def72332791e51777f6b32ecf66aeea6e666a6d3daeeec2fe6ce4a7594647993f8057aa963f993378e7b44eb70d4683c47faab9ab7ee0c3edeeb473d936778a4a15fbfaabb277eeb3de7b7e6dec47c9efccc66e6873d9999899a8ec4d9927b6ccccccccc6cccccccccccc668cdb545f6668b05a2c1),(192,0xb2b129d5656351eaab3ceb550e7b51ed551710a1eab2b2b06cfd757888a8badaa22775bd20eabfb5fdc8eab3f3bd60ea8ff7d77efecbded22796e4636c638317edb5a7e7ef9edb6a2fb5b0ebdb455d6969ae6a7db11e5b96eb9db6db6dbec7db6db6db5b636c4310da1adb6db91e6dca6d49a99fded36d3276913ce7323c44c8d133a2fe477ac3f3b7cf7b7a0e7b5eedaf91d1576464a6bea9f7a7dcc8f323c),(192,0xc45d0117405d01740e0ba3306605d0ba3929f671767177777776717677777777777774783d1e0f54b36497ebdddddddc9c39387576cf12fd7bbbbbbb9fb78b6fe23d4f78012a554a9568d7ad6bcfad72b55bd29f212fa19fad5f67ddd825fd13ea09bd6af47c6a118dc74986b51c9f337a4ca8fd749d6a087e939cdfa4e30fa540428c0a805180518a828c1460a305182),(56,0x8b5e53797079ec97cb8937f7525fee4ccc4cccccccccc775f99991d8c3d1b8ec611a3fb1d66f63f23fdfabf63eccc)]) (by decide +kernel)
def c_d7_27 : List (List Nat) := c_states 16 [(56,0x1e78c664667b2359198c3df59198c3da5932b922c85ee46ae49d793a7224e47da3974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_27 : LevelN true corec_T 7 c_d7_27 :=
  c_step7 (c_hints [(192,0x1294a5294a5294a5294c63188012d7295e4f1e7ba5f22941e79fdda5fdf3e5c2ee6cf27c34be467cb99b967676f3c9cf2c26e3cbf51c18f48862910c6318c6318c6318c631448089012024048484a427ef71111199866bb41ae45fd9a3f91c82f9119af06b914d1ffcf9166666666666666660af9999991c6dc251b8ea5f0cd1f46dcb2754be147c80d7ed9e5999888bbc599a4a5f0c0792ee1eb14bf0079042e367966667f6f96de247e9ef),(192,0x25294a5294a5294a510222044444444444444444a22246316284bfbfd09148bfa458568dac4f9d467cbc5dd9fb8a5dc5188631886318c6318c7fb18c6318c63fd8a2425121294a52949252494a5318c6318c72d7296e4e9e7fa5f22b1ae55fdf79f4e7970a16278c4c252fecebb3b133d3e578e79778fc4fc6218c6218c6318c6318c6318c628909448),(192,0x2c3cbd4893ef40f77bbbd7d3eba7ef7dd79baf70bef518f89861425c4c30ca1e61ce4f593987547e28f98706bcc3dc3e61dedea61f4b0c04b0c0b0c0b0c0b0c5862c31618b0edb78dabf6184446435c17f568e4486b912d1c8b39797bcbce093d8cff1ecfd227977145214c5214a5294a52494925294a2044408888888830ba222222203ee8888888856baa6f2ce79f92cd3e937bdcece7cf9fcc8ce6748f9c81ce7bbcde9f113f3aebf30c7c5214c521),(192,0x1e07c33360db075ae0f1f738f06961a0c0989b47bdb0ef577392c3dedece9eb6bf587c9875f3d9b2c3cb0f0a4fb0ef5af6c4f6bd215ef536a69b53b6c3b58990af215e961a04283ef433365b2b0bd8761de98761801b0d742fedd1d0b0d722ba39167452d2979c667eccff75ecfdca27977144e30904f138c2a879c6d939c6947c90d79c6471f7661f4c1809830306060c02985c7d5fc18a9df06391f718318300034df56b9152cbcf173cab4fe4dec9bfee71f3e32faf9fcbd4),(192,0x22510d063510ff427fb48ffbfd66475d074543a7a0c98ff6c2a7daa8bb564fe41f549e82beb1f141c4310ff42ccdfd6fed6a83fea4d49b8341e0ce341ff636c43818e443686d7edac4d9d7b6d5d3c1d7b6de66cb72dc693edb5ad6b6857b636c4310da1666b5ad6276db6a4d49b61e6dcdac4d090504a43a3dd1f07bfb28f07766cc76be0e8a9b4fc1936fedb94fbd945ded59fec1f249e59baf9f02bab1e9b534da9a0f0783fea60d02381f),(192,0x1feb7f7fac5545fdeefea60c5250183daecf06c554583eebc3e0ffb83fee16253aecacfa3831fbbbbf76cdcebf5156e9fc4dcdd9d9d9367d6cff33373770afdddd6b13b589a0fbbfabe3af8f61e6c3ce0fb920f65dd7cf2226235f0bfa0c7c2235c8818e459c94f5179c647d93fa0f6fbbefd3fba7c9857ef0bf8a24db873171f73c38c7fbb7ae4fd93bd1da8fe51f2c35e7679176fee2c3e98bbc262d1dcf1807c177d2ee7673e7965f403ca2179b3c8a77ee73dd7b7b2dc84f99ef),(81,0x55501eab553b5eaaaaaab5d55767f4b7d5359fac93e83aafea6a8e3ac1a525041fac1911335351131167253aca323d79b7eef98850f54c4728ff4351a)]) (by decide +kernel)
def c_d7_28 : List (List Nat) := c_states 16 [(93,0x8ab92bca08e5c37c16d7285b5c95e511daeea2398ba88e437d4471a3ea238b6a2bd942bd92b4228af42dde887a2ebc612bd9a3974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_28 : LevelN true corec_T 7 c_d7_28 :=
  c_step7 (c_hints [(192,0x22237705ed8273e66666663766d82f6ee55f057fb3331b3d6857db801702bfd9999bdbab6f923cf77cc3afcfd073d953d54f3dc3d9e989e7a36bcf448e3dbdb37017f51f5add557fe5f023fd5b9e9ed61f85de9eb00bf00f59de20bbf9e1fbf4779e9eedef01dee5bd09fb3de94eab3ceab5dcebd51ed555755765656d9faeae9edf483aafed7f6daad43c577d60ea8a0fd641f65df5590d50bcf55aaa3af5555545a32df5d55f67e9ecfdb54727d5b1f5fd8d46bfb5fde5df583aa483f471a6a8d),(192,0x2318c6318c631484848484a425ef788888cccccc6292be59998c39b30bdb333084d7a85e4c5ebd0bdb33308a1790bc8fb7d6dea47deeedccccc4444c44445c44c45a87e2222266662f1788888893172335e5357c84af911333377771111116a2e488b9035f2e2be445fe394bfe3d9ae4c57cb33333331294a49292cccccc444444444444c44),(192,0x188b92492445dddc16b9755f2ed39faaaf977146318c6318c6318a42410484a427ef7888886003955f66539f2afb526f22ba55f8abf18c6318c6318c62891b44444444444444446e0abed9999999918c6318c6318c62c94b25294e66646318f9afce57fb33333332318c6318c6318c521212123306608888735fff7657d18ed8737332bf117926e22bd45ea57e31),(192,0xe2222a95cb881af97111333314632f8af222222cc5c9cd7924924445e2f37345ed99999998c94b25294e666222222222222222246318b10d5f28c6316b73e68c6312ee264a5a318c492924a5296666222262222226220cc644444dccccdc52f1117111114ae5c5357cb888999994994aa4c888888d172),(38,0x199988889888888988b10e887222226e6666eeee222)]) (by decide +kernel)
def c_d7_29 : List (List Nat) := c_states 1 [(7,0x1157394)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l7_29 : LevelN true corec_T 7 c_d7_29 :=
  c_step7 (c_hints [(40,0x444462babe48888ce7be644442ee264a59111092924a529)]) (by decide +kernel)
def c_d7 : List (List Nat) := (c_d7_0 ++ (c_d7_1 ++ (c_d7_2 ++ (c_d7_3 ++ (c_d7_4 ++ (c_d7_5 ++ (c_d7_6 ++ (c_d7_7 ++ (c_d7_8 ++ (c_d7_9 ++ (c_d7_10 ++ (c_d7_11 ++ (c_d7_12 ++ (c_d7_13 ++ (c_d7_14 ++ (c_d7_15 ++ (c_d7_16 ++ (c_d7_17 ++ (c_d7_18 ++ (c_d7_19 ++ (c_d7_20 ++ (c_d7_21 ++ (c_d7_22 ++ (c_d7_23 ++ (c_d7_24 ++ (c_d7_25 ++ (c_d7_26 ++ (c_d7_27 ++ (c_d7_28 ++ c_d7_29)))))))))))))))))))))))))))))
theorem c_l7 : LevelN true corec_T 7 c_d7 := (LevelN_append c_l7_0 (LevelN_append c_l7_1 (LevelN_append c_l7_2 (LevelN_append c_l7_3 (LevelN_append c_l7_4 (LevelN_append c_l7_5 (LevelN_append c_l7_6 (LevelN_append c_l7_7 (LevelN_append c_l7_8 (LevelN_append c_l7_9 (LevelN_append c_l7_10 (LevelN_append c_l7_11 (LevelN_append c_l7_12 (LevelN_append c_l7_13 (LevelN_append c_l7_14 (LevelN_append c_l7_15 (LevelN_append c_l7_16 (LevelN_append c_l7_17 (LevelN_append c_l7_18 (LevelN_append c_l7_19 (LevelN_append c_l7_20 (LevelN_append c_l7_21 (LevelN_append c_l7_22 (LevelN_append c_l7_23 (LevelN_append c_l7_24 (LevelN_append c_l7_25 (LevelN_append c_l7_26 (LevelN_append c_l7_27 (LevelN_append c_l7_28 c_l7_29)))))))))))))))))))))))))))))
def c_x7 : FindBank := (.branch 240 (.branch 112 (.branch 48 (.branch 16 (.leaf c_d7_0) (.branch 16 (.leaf c_d7_1) (.leaf c_d7_2))) (.branch 32 (.branch 16 (.leaf c_d7_3) (.leaf c_d7_4)) (.branch 16 (.leaf c_d7_5) (.leaf c_d7_6)))) (.branch 64 (.branch 32 (.branch 16 (.leaf c_d7_7) (.leaf c_d7_8)) (.branch 16 (.leaf c_d7_9) (.leaf c_d7_10))) (.branch 32 (.branch 16 (.leaf c_d7_11) (.leaf c_d7_12)) (.branch 16 (.leaf c_d7_13) (.leaf c_d7_14))))) (.branch 112 (.branch 48 (.branch 16 (.leaf c_d7_15) (.branch 16 (.leaf c_d7_16) (.leaf c_d7_17))) (.branch 32 (.branch 16 (.leaf c_d7_18) (.leaf c_d7_19)) (.branch 16 (.leaf c_d7_20) (.leaf c_d7_21)))) (.branch 64 (.branch 32 (.branch 16 (.leaf c_d7_22) (.leaf c_d7_23)) (.branch 16 (.leaf c_d7_24) (.leaf c_d7_25))) (.branch 32 (.branch 16 (.leaf c_d7_26) (.leaf c_d7_27)) (.branch 16 (.leaf c_d7_28) (.leaf c_d7_29))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq7 : c_x7.entries = c_d7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n7 : 465 = c_d7.length := by decide +kernel
theorem c_step8 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 7 202 202 465 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x7 xs hs = true) : LevelN true corec_T 8 xs :=
  levelStep_fast (nl := 465) (nx := c_x7) (next := c_x7) hs corec_cfg (c_eq7.symm ▸ c_l7) (c_eq7.symm ▸ c_n7) rfl h
def c_d8_0 : List (List Nat) := c_states 16 [(128,0x11cbbb9c11cbacee08e5da1c11cbb65c11cbbbcf0472e8170472ea6c11cbb15c11cba4382397625e08e5d41c11cba1b0472eae70472ee0e08e5d01c11cbad9c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l8_0 : LevelN true corec_T 8 c_d8_0 :=
  c_step8 (c_hints [(192,0x14cfd3714b27b3ec2ce78590523894682709706cc9684964b9d32409fe1608bbc5962eb1788bcccccc5a62f111708bfc5e462f916fd3c5bf5916fd9c5bf691798fd945f82f71668b4a70138e2f51628bcc545bf491618b7ee66564e593f62db16da75a755b6cdbe2c4cde1770bc4de62d31617ec6c171f4585fa21bb45a769a3a2c74dc17ba610b585e199e9f82e61650b485ae98c2d0cd211a4234846908d211a4237d344440330910b1c6683216813f4c25e9863340888d9391996985c9fa173a63527a85e0c6858e980860cc23886adc7616908c0d8198),(192,0x7f2cccf3331f97d66711e0ae23e88c057ddcbcc88e796ba682b3e5f7d2dccf87975cbccde5af2e236e5df2e231cdf369e82c4b7d9cb4e5e665c4efcbe0f476971e0c477ebe4e09d3ae9674b065c12d5974cb109e027965932f4cfe96ccb465a7c9a7c9a7c9a7c9a7c9a7c9a442c6b2d0484e88890cb08102041793e84e5a630a7165bd2c222124f8cbc18a13dd2c07c9c445211deb8658225a12f096d4b5338a5977c2c117d26614b2209fbbc965c4b48ea96919246c139312fb923925842ca97a4b2825a52c8497dca4b48e896e4b48f2b6d4b),(192,0x18a5bcccb89f33330391c8e0733d78989998a2bea55f66666572f333133f34cfcd33f34f66662040810622226040825379824b7983d27cc1d9bcc088810e644794f1cc08b75e0225a12f0968ab2b3995b3204e0ab6315e8acb970ab395b4ad963f95b38ad63d95ac6166b1e59ac6dba6f2b6f15832d65712b8b3515a5984ad63b15d4ad63f4dccadb2b68ab2b3c49fa578d832bce5b05638b44a5616df5a4ad193256f4b62e5904fd42b215f6222e116c2bc),(192,0x1084210a5e984a040812811f5602888811d13c6234b7188689e31139b8c4544f188c8c42220421bbacdb1179999999998c2a6bab6e1531d5f666631e9ceadb8427ed5f66660a9d6adb562a789bccf8dbc6f33334a7dc9f333333021cc8e054f1cc0e47aeecf31336b69999862bd15926add5659998667999998aaba271aba26544c35659999aab485b599aacb4cfd565999944e5576aba2629bcc),(192,0x8c63918c4310a629148c62e2b293597322f84d65dc41084210862108621084214a52924a49294a42108423718c4cb718c4210e44f18c7231886214c522918c42cd897c6b635e522f28d79dcbc2358421884310842108421884214a5294a5294e624210c42148dc631229e318c46e318ae6e31884210c4298a452318d8ae89786b1b3ad5922d0d606b955b72e0d7fab0843108421),(192,0x4a222484e8888888888d6b4444430da22596d113bd6885eb089d1110ca7c44440a22451111122cc496b67367828bc4b5e0f2f22d694a5294a529cc4a642d111111102d69888888889444470da22514e88961b4443c9d112dd68814448a222223712ecd6cdc8b335b2aaeccf4d6a6b0843108421084210842c94b25294a5294842188421084a278c63b9b8c63e1b),(100,0x1a497f6b66945bdadb5573cbbb59dad92964a5294a5297d3444444444444444444c0da21fad111f274444f5a2262220428889d5b8a22222278ac86d65c94fbad65dc494a5249492529)]) (by decide +kernel)
def c_d8_1 : List (List Nat) := c_states 16 [(86,0x6643d93ac896b0b2f0bc7c2fd9d112bd11f47f444a3f211cdb42382d08ef35d0472ed170472ec3b823975cc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l8_1 : LevelN true corec_T 8 c_d8_1 :=
  c_step8 (c_hints [(192,0x811116d736b7a583cdc06ebd60ad796bc18913f3ac0634e222908a33033112b29f5976a2f9bd65dc490d348699069a493c90d340811219617d68816b4082eb081043ac1d73a638a71f5d7ac22255afb06733ac043e6b0d3881adc6227484732e1960256a4bf75ebaf15178aebcde5af2f6cf25d69d0d3a1a7434e869ccd0d3f4c1d9a06b5a04175844c18888fab01eb414eb2758e98629ddd7ceb18eb475dd2c7e4e6eb67584440e87111484660),(192,0x8c5e2c6f31f97d71bccbd59eade16515b049e636599902b7e5f29aefbf13df4afa713911af32fb120df63b13848ed6866f13806c919671b28b5e64bad0ac27155a6c6d9d657dfd5946efb52b7258c6da36dab0c5f46ea376abbe5ac4e51b44385a224c4e8891cb444189d113111323691084210842188431084210a05118cd1111111111103d6888888881446d25d06d98d1641b63559f2d03601b68d34b2634d31a698d34c69a2019860da2204081020),(192,0x1086210c421084214a5294a52948c62914c73330210852cfbecf910096888193a22184e888a9b4cccccccc4c44a5294a5298a222205333311111111111111131111111a4cc29749b84db66662d316c9bcccfe5e2c6f330b579abce5b214f293cc6d971798b4c5b746a93b09afa3149fa3a35e6747160f471e49c2cc50b24db75ac99689b6f5a5af315d68dcab655a324fceb6e8c0d751be8da57e4b2449e1272c),(192,0x595a52ff3669b4e65a76ac716f9b44de22222524e9eab733bcd9c6d294a6288888144a5294a5294e33444444444445f5a2222222224cada296559bccda66ee5732b6ca5c52c98b1758be84db3aacb8b37c58422bf33e15f394f653e74c6c9a638cdb14c6e9b28904396198d6b735b8da6c24c6bee98db0cc336c54cb34d9217b2dd976cb365dd6ceb69993d7aca6cfbb5d7318d9b46e63cb3e4c9fa31c09e318ea6e318c8ae318c64f1cccccccc0842108421),(192,0x111111110ecd11288899934b5a5e666116e0a7cc8559cafb8b659bec815e67e2f33333333332e3799a6b226c5b226e13e470391c0e073889c16fb3332ed630ba2da06f6d78999899febc7f5e7332ef37d9999b67844e0d6b139138c469718c40b71d95b04f85b74d84211d5ce2d0b6293e46318c413710d580ae0b67138421884310862108421084210a5294a463148a6294a5294a521086210a2752d1100a74),(192,0x18c2bcccc8e072381c335b13f2db13e62685becccc4ccc4c90de3dae616e5b20df4b2df37d9998c4d0d7d1b626108715718c6311c9e3f2baa5856e337918c631b49e2bab3c5f96d5278d5e0ad8b7f13c4218842108421086210c4210842918c52298a5294a5294a5294862108429466956688889d93a3caca96253866f111110d2749d5ee2dcb649b6b3415d16de278a2222051294a5294a5294a51111111836889acb),(100,0xd4bca5a99a2aee565668ab2b36a5a99d66f33699bcdd5b69982f14a7e4dba4fd6778b4add26d35742b215f16d127849e2e6b0ff6255b0ff6cd7fd0adff64d7fdc2dff78d7fd4c9ffa9e13969a82d24a750de86fed6b0b129e83636b565fe6e7d6b674abfb3f75ff70d631bfee2e2f095799999393e02af92b7d9999998c9bcc)]) (by decide +kernel)
def c_d8 : List (List Nat) := (c_d8_0 ++ c_d8_1)
theorem c_l8 : LevelN true corec_T 8 c_d8 := (LevelN_append c_l8_0 c_l8_1)
def c_x8 : FindBank := (.branch 16 (.leaf c_d8_0) (.leaf c_d8_1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_eq8 : c_x8.entries = c_d8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_n8 : 32 = c_d8.length := by decide +kernel
theorem c_step9 {xs} (hs : List Nat)
    (h : levelLoop true corec_T 8 202 202 32 0xffffff 0x1000000 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff corec_PM corec_QM corec_C16 corec_K16 corec_t.perms c_x8 xs hs = true) : LevelN true corec_T 9 xs :=
  levelStep_fast (nl := 32) (nx := c_x8) (next := c_x8) hs corec_cfg (c_eq8.symm ▸ c_l8) (c_eq8.symm ▸ c_n8) rfl h
def c_d9_0 : List (List Nat) := c_states 1 [(7,0x23974)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_l9_0 : LevelN true corec_T 9 c_d9_0 :=
  c_step9 (c_hints [(40,0x182eb4c616866e0b505f42ff4fb4db4da16fa610b091987c161a858674c30661dd32d3c33bd35d3d05942cf4e21760b0334858474f2161)]) (by decide +kernel)
def c_d9 : List (List Nat) := c_d9_0
theorem c_l9 : LevelN true corec_T 9 c_d9 := c_l9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem corec_L : LowN true corec_R corec_T 10 := lowSearch corec_B c_l9 (by decide +kernel)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
    let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
    let preW := fun p : Nat => pre.foldl stepW (x p)
    let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
    have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
      intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
    have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
    have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
    have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
      wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
    have l01 : (preW p0).length = (preW p1).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def rootT : Nat := 58632833253527104
def rootE : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,36,52),(5,20,52)]
theorem rootB : baseOK rootT [0,1,2,3,4,5] rootE = true := by decide +kernel

theorem frozenInput (low : LowN true corec_R corec_T 10) :
    SliceProp true [0,1,2,3,4,5] rootT (xN 5,10,[0,1,2,3,4],false) :=
  mkSlice (w := 32) rootB corec_B low (by decide +kernel)

private theorem constant_mass (l : List (Wire Row)) (x : Wire Row) (hx : x ∈ l)
    (hc : Constant x) : 1 ≤ mass l := by
  classical
  have he : cost x = 1 := by simp [cost,hc]
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst y
      omega
    · have h := ih e
      omega

theorem lowerLive (low : LowN true corec_R corec_T 10) (t : Nat)
    (h : HasCircuitSize 6 (fOf rootT) t) : 13 ≤ t := by
  obtain ⟨C,legal,small,correct⟩ := h
  have nb : baseOK (if rootT.testBit 0 then rootT ^^^ full else rootT) [0,1,2,3,4,5] rootE = true := rootB
  have h2 := nm2_two_nots (T:=rootT) (p0:=6) (p1:=7) (p2:=55) (p3:=63)
    (by decide +kernel) C legal correct
  have hb := countP_split C.gates
  obtain ⟨k,hk,hlive⟩ := physical nb true C legal (fun hd => Bool.noConfusion hd) (Or.inr rfl) correct
  have hl : Live true (W rootT) k theInputs.toFinset := hlive
  have hd : theInputs.Nodup := (baseOK_ok rootB).2.2.1
  have run := list_run hl theInputs hd rfl
  obtain ⟨⟨f,roots,dom,hs,nc,lo⟩,_⟩ := frozenInput low
  have hsup : supply true (roots.map observe) ((theInputs.map observe).map (restrictRows f)) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact hs a ha
  have floor := projected_bound f run nc Reach.start hsup lo
  have hx : W (xN 5) ∈ theInputs := by simp [theInputs,rootsW]
  have hW : restrictRows f (observe (W (xN 5))) ∈
      (theInputs.map observe).map (restrictRows f) :=
    List.mem_map.mpr ⟨observe (W (xN 5)),List.mem_map.mpr ⟨W (xN 5),hx,rfl⟩,rfl⟩
  have hc : Constant (restrictRows f (observe (W (xN 5)))) :=
    ⟨true,funext fun r => dom r⟩
  have hm := constant_mass _ _ hW hc
  change 10 + mass ((theInputs.map observe).map (restrictRows f)) ≤ 0 + k at floor
  change C.gates.length ≤ t at small
  omega

def topWitness : Circuit :=
  ⟨[⟨.and, [4,5]⟩,⟨.or, [2,3]⟩,⟨.or, [0,1]⟩,⟨.or, [8,6]⟩,
    ⟨.and, [7,9]⟩,⟨.and, [1,6]⟩,⟨.not, [11]⟩,⟨.and, [0,2]⟩,
    ⟨.and, [12,13]⟩,⟨.and, [3,6]⟩,⟨.or, [14,15]⟩,⟨.not, [16]⟩,
    ⟨.and, [10,17]⟩],18⟩

set_option maxHeartbeats 0 in
theorem upperLive : HasCircuitSize 6 (fOf rootT) 13 :=
  ⟨topWitness,by simp [topWitness,FanInTwo],by decide,by decide +kernel⟩
end PEqualNP.Outside.V_meta_127314__k13

theorem PEqualNP.Outside.V_meta_127314__k13 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58632833253527104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58632833253527104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127314__k13.upperLive,PEqualNP.Outside.V_meta_127314__k13.lowerLive PEqualNP.Outside.V_meta_127314__k13.corec_L⟩
