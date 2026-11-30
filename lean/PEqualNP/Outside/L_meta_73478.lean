import PEqualNP.Defs

/- Four indispensable input restrictions reduce this matrix to the six-vertex path. The retained-wire normalization is from mikkolaaks0, L-lib-3393. -/
namespace PEqualNP.Outside.L_meta_73478

namespace RetainedBaseAux

namespace RetainedNormalize3393

open Classical in
inductive Prog {α : Type} (start : Finset (α → Bool)) :
    Nat → Nat → Finset (α → Bool) → Prop where
  | base : Prog start 0 0 start
  | neg {b u S a} (h : Prog start b u S) (ha : a ∈ S) :
      Prog start b (u+1) (insert (fun x => !(a x)) S)
  | conj {b u S a d} (h : Prog start b u S) (ha : a ∈ S) (hd : d ∈ S) (ne : a ≠ d) :
      Prog start (b+1) u (insert (fun x => a x && d x) S)
  | disj {b u S a d} (h : Prog start b u S) (ha : a ∈ S) (hd : d ∈ S) (ne : a ≠ d) :
      Prog start (b+1) u (insert (fun x => a x || d x) S)

noncomputable def inputs (n : Nat) : Finset ((Fin n → Bool) → Bool) :=
  open Classical in Finset.univ.image (fun (i : Fin n) (x : Fin n → Bool) => x i)

end RetainedNormalize3393

namespace RetainedInputs3393

abbrev Input (n : ℕ) := Fin n → Bool

def coord {n : ℕ} (i : Fin n) (x : Input n) : Bool := x i

theorem coord_injective (n : ℕ) : Function.Injective (@coord n) := by
  intro i j h
  have q := congrFun h (fun k => decide (k = i))
  exact (show j = i by simpa [coord] using q.symm).symm

noncomputable def start (n : ℕ) : Finset (Input n → Bool) :=
  Finset.univ.map ⟨coord, coord_injective n⟩

theorem start_image (n : ℕ) [DecidableEq (Input n → Bool)] :
    start n = (Finset.univ : Finset (Fin n)).image coord := by
  exact Finset.map_eq_image ..

theorem start_val (n : ℕ) : (start n).val =
    (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Input n => x i) := rfl

theorem start_card (n : ℕ) : (start n).card = n := by
  simp [start]

theorem essential_full {n : ℕ} (f : Input n → Bool) (I : Finset (Input n → Bool))
    (sub : I ⊆ start n)
    (dep : ∀ x y, (∀ g ∈ I, g x = g y) → f x = f y)
    (essential : ∀ i : Fin n, ∃ x : Input n,
      f (Function.update x i false) ≠ f (Function.update x i true)) : I = start n := by
  classical
  refine Finset.Subset.antisymm sub ?_
  intro g hg
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
  change coord i ∈ I
  by_contra hi
  obtain ⟨x, hx⟩ := essential i
  apply hx
  apply dep
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (sub ha)
  have hji : j ≠ i := by
    intro e
    subst j
    exact hi ha
  change Function.update x i false j = Function.update x i true j
  simp [Function.update_of_ne hji]

end RetainedInputs3393

namespace RetainedNormalize3393

open PEqualNP.CircuitLowerBounds Classical

private abbrev Known {α : Type} (S : Finset (α → Bool)) (a : α → Bool) :=
  a ∈ S ∨ ∃ v : Bool, a = fun _ => v

private theorem known_const {α : Type} (S : Finset (α → Bool)) (v : Bool) :
    Known S (fun _ => v) := Or.inr ⟨v,rfl⟩

private theorem Known.mono {α : Type} {S S' : Finset (α → Bool)} {a : α → Bool}
    (h : Known S a) (ss : S ⊆ S') : Known S' a := h.imp (fun ha => ss ha) id

private abbrev Ext {α : Type} (start S : Finset (α → Bool)) (b u p q : ℕ) (a : α → Bool) :=
  ∃ b' ≤ b+p, ∃ u' ≤ u+q, ∃ S', Prog start b' u' S' ∧ S ⊆ S' ∧ Known S' a

variable {α : Type} {start S : Finset (α → Bool)} {b u : ℕ}

private theorem skip (h : Prog start b u S) {p q : ℕ} {a : α → Bool} (ha : Known S a) :
    Ext start S b u p q a :=
  ⟨b,by omega,u,by omega,S,h,Finset.Subset.rfl,ha⟩

private theorem allowNeg (h : Prog start b u S) {a : α → Bool} (ha : Known S a) :
    Ext start S b u 0 1 (fun x => !(a x)) := by
  rcases ha with ha | ⟨v,rfl⟩
  · exact ⟨b,by omega,u+1,by omega,_,h.neg ha,Finset.subset_insert ..,
      Or.inl (Finset.mem_insert_self ..)⟩
  · exact skip h (known_const _ (!v))

private def bin (o : Bool) (a d : α → Bool) : α → Bool :=
  if o then fun x => a x || d x else fun x => a x && d x

private theorem allowBin (h : Prog start b u S) (o : Bool) {a d : α → Bool}
    (ha : Known S a) (hd : Known S d) : Ext start S b u 1 0 (bin o a d) := by
  rcases ha with ha | ⟨v,rfl⟩
  · rcases hd with hd | ⟨v,rfl⟩
    · by_cases had : a = d
      · subst d
        cases o <;> simpa [bin] using (skip (p:=1) (q:=0) h (Or.inl ha : Known S a))
      · cases o
        · exact ⟨b+1,by omega,u,by omega,_,h.conj ha hd had,Finset.subset_insert ..,
            Or.inl (Finset.mem_insert_self ..)⟩
        · exact ⟨b+1,by omega,u,by omega,_,h.disj ha hd had,Finset.subset_insert ..,
            Or.inl (Finset.mem_insert_self ..)⟩
    · cases o <;> cases v <;> simp [bin] <;> apply skip h <;>
        first | exact Or.inl ha | exact known_const _ _
  · cases o <;> cases v <;> simp [bin] <;> apply skip h <;>
      first | exact hd | exact known_const _ _

private abbrev zeroFun : α → Bool := fun _ => false

private def readGate (ws : List (α → Bool)) (g : Gate) : α → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => (ws.getD i zeroFun) x)

private theorem readGate_eq (ws : List (α → Bool)) (g : Gate) :
    readGate ws g = (fun x => g.op.eval (g.inputs.map fun i => (ws.getD i zeroFun) x)) := rfl

private abbrev legalGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private theorem get_known {ws : List (α → Bool)} (well : ∀ a ∈ ws, Known S a) (i : ℕ) :
    Known S (ws.getD i zeroFun) := by
  rw [List.getD_eq_getElem?_getD]
  cases eq : ws[i]? with
  | none => exact known_const _ _
  | some a => exact well a (List.mem_of_getElem? eq)

private theorem gate_step (h : Prog start b u S) (ws : List (α → Bool))
    (well : ∀ a ∈ ws, Known S a) (g : Gate) (hg : legalGate g) :
    Ext start S b u (if g.op = .not then 0 else 1) (if g.op = .not then 1 else 0)
      (readGate ws g) := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨ops,sz⟩ := hg
  change op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) at ops
  change ins.length ≤ 2 at sz
  rcases ops with rfl | rfl | opEq
  · cases ins with
    | nil => exact skip h (known_const _ true)
    | cons i rest =>
      cases rest with
      | nil => simpa [readGate_eq,GateOp.eval] using (skip (p:=1) (q:=0) h (get_known well i))
      | cons j tail =>
        have : tail = [] := by simpa using sz
        subst tail
        simpa [bin,readGate_eq,GateOp.eval] using
          (allowBin h false (get_known well i) (get_known well j))
  · cases ins with
    | nil => exact skip h (known_const _ false)
    | cons i rest =>
      cases rest with
      | nil => simpa [readGate_eq,GateOp.eval] using (skip (p:=1) (q:=0) h (get_known well i))
      | cons j tail =>
        have : tail = [] := by simpa using sz
        subst tail
        simpa [bin,readGate_eq,GateOp.eval] using
          (allowBin h true (get_known well i) (get_known well j))
  · change op = .not at opEq
    subst op
    cases ins with
    | nil => exact skip h (known_const _ true)
    | cons i tail => simpa [readGate_eq,GateOp.eval] using (allowNeg h (get_known well i))

private def run (gs : List Gate) (ws : List (α → Bool)) :=
  gs.foldl (fun w g => w ++ [readGate w g]) ws

private theorem build (gs : List Gate) (hg : ∀ g ∈ gs, legalGate g) (ws : List (α → Bool))
    (well : ∀ a ∈ ws, Known S a) (h : Prog start b u S) :
    ∃ b' ≤ b+(gs.filter (fun g => g.op ≠ .not)).length,
    ∃ u' ≤ u+(gs.filter (fun g => g.op = .not)).length,
    ∃ S', Prog start b' u' S' ∧ ∀ a ∈ run gs ws, Known S' a := by
  induction gs generalizing b u S ws with
  | nil => exact ⟨b,by simp,u,by simp,S,h,well⟩
  | cons g gs ih =>
    obtain ⟨bc,bh,uc,uh,sc,hc,hsc,out⟩ := gate_step h ws well g (hg g (by simp))
    have extended : ∀ a ∈ ws ++ [readGate ws g], Known sc a := by
      intro a ha
      rcases List.mem_append.mp ha with hw | hw
      · exact (well a hw).mono hsc
      · obtain rfl := List.mem_singleton.mp hw
        exact out
    obtain ⟨bb,hb,uu,hu,ss,hs,hws⟩ :=
      ih (fun z hz => hg z (by simp [hz])) (ws ++ [readGate ws g]) extended hc
    refine ⟨bb,?_,uu,?_,ss,hs,hws⟩ <;> by_cases hnot : g.op = .not <;>
      simp [hnot] at * <;> omega

private theorem read_map (ws : List (α → Bool)) (x : α) (i : ℕ) :
    (ws.map (fun a => a x)).getD i false = (ws.getD i zeroFun) x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[i]? <;> rfl

private theorem run_map (gs : List Gate) (ws : List (α → Bool)) (x : α) :
    (run gs ws).map (fun a => a x) = gs.foldl (fun w (g : Gate) =>
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (ws.map (fun a => a x)) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (ws ++ [readGate ws g])).map _ = _
    rw [ih]
    simp only [List.foldl_cons,List.map_append,List.map_cons,List.map_nil,readGate,read_map]

theorem normalize {n : Nat} {f : (Fin n → Bool) → Bool}
    (C : Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (eval : ∀ x, C.eval (List.ofFn x) = f x)
    (nonconst : ¬ ∃ v : Bool, f = fun _ => v) :
    ∃ b ≤ (C.gates.filter (fun g => g.op ≠ .not)).length,
    ∃ u ≤ (C.gates.filter (fun g => g.op = .not)).length,
    ∃ S, Prog (inputs n) b u S ∧ f ∈ S := by
  let ws := List.ofFn fun (i : Fin n) (x : Fin n → Bool) => x i
  have known : ∀ a ∈ ws, Known (inputs n) a := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨b,hb,u,hu,S,hp,how⟩ := build C.gates hf ws known (.base (start:=inputs n))
  refine ⟨b,by simpa using hb,u,by simpa using hu,S,hp,?_⟩
  have eq : (run C.gates ws).getD C.output zeroFun = f := by
    funext x
    rw [← read_map,run_map,← eval x]
    simp [Circuit.eval,Circuit.wires,ws,List.map_ofFn,Function.comp_def]
  have out := get_known how C.output
  rw [eq] at out
  exact out.resolve_right nonconst

end RetainedNormalize3393

namespace RetainedSchedule3393

open RetainedNormalize3393

abbrev Fn (α : Type) := α → Bool

def keep (k : Bool) (a : β) : Multiset β := if k then {a} else 0
def cost (k : Bool) : ℕ := if k then 1 else 0

def pair (o : Bool) (a d : Fn α) : Fn α :=
  fun x => if o then a x || d x else a x && d x

inductive Run {α : Type} (I : Multiset (Fn α)) :
    ℕ → ℕ → ℕ → Multiset (Fn α) → Prop where
  | base : Run I 0 0 0 I
  | neg {i j r s a} (k : Bool) (h : Run I i j r (s+{a})) :
      Run I i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})
  | bin {i j r s a d} (k l o : Bool) (h : Run I i j r (s+{a,d})) :
      Run I (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{pair o a d})

theorem keep_card (k : Bool) (a : β) : (keep k a).card = cost k := by
  cases k <;> simp [keep, cost]

theorem count {I : Multiset (Fn α)} {i j r S} (h : Run I i j r S) :
    S.card + i = I.card + r := by
  induction h with
  | base => simp
  | neg k _ ih => simp [keep_card] at ih ⊢; omega
  | bin k l o _ ih => simp [keep_card] at ih ⊢; omega

theorem liftRun {I : Multiset (Fn α)} {b u r S} (h : Run I b u r S)
    (R : ℕ → ℕ → ℕ → Multiset (Fn α) → Prop)
    (base : R 0 0 0 I)
    (neg : ∀ i j r s a k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}))
    (bin : ∀ i j r s a d k l, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) :
    R b u r S := by
  induction h with
  | base => exact base
  | neg k _ ih => exact neg _ _ _ _ _ k ih
  | bin k l o _ ih =>
    cases o
    · exact (bin _ _ _ _ _ _ k l ih).1
    · exact (bin _ _ _ _ _ _ k l ih).2

def Agree (S : Finset (Fn α)) (x y : α) : Prop := ∀ a ∈ S, a x = a y

def Alloc (start : Finset (Fn α)) (b u : ℕ) (K : Finset (Fn α)) : Prop :=
  ∃ I ⊆ start, (∀ x y, Agree I x y → Agree K x y) ∧
  ∃ i ≤ b, ∃ j ≤ u, ∃ r, Run I.val i j r K.val

private theorem bound {start K : Finset (Fn α)} {b u b' u'}
    (h : Alloc start b u K) (hb : b ≤ b') (hu : u ≤ u') : Alloc start b' u' K := by
  obtain ⟨I,hi,ha,i,hle,j,hje,r,h⟩ := h
  exact ⟨I,hi,ha,i,hle.trans hb,j,hje.trans hu,r,h⟩

private theorem insv {X : Finset β} {a : β} [DecidableEq β] (h : a ∉ X) :
    (insert a X).val = X.val + {a} := by
  rw [Finset.insert_val_of_notMem h, add_comm, Multiset.singleton_add]

private theorem decomp (X : Finset β) (a : β) [DecidableEq β] :
    (insert a X).val = (X.erase a).val + {a} ∧
    X.val = (X.erase a).val + keep (decide (a ∈ X)) a := by
  by_cases h : a ∈ X
  · have h₁ := insv (X:=X.erase a) (a:=a) (Finset.notMem_erase a X)
    rw [Finset.insert_erase h] at h₁
    simpa [h,keep] using And.intro h₁ h₁
  · simpa [h,keep,Finset.erase_eq_of_notMem h] using
      And.intro (insv h) (Eq.refl X.val)

open Classical in
private theorem erase_sub {K S : Finset β} {t : β} (h : K ⊆ insert t S) :
    K.erase t ⊆ S := by
  intro x hx
  obtain ⟨hn,hK⟩ := Finset.mem_erase.mp hx
  exact (Finset.mem_insert.mp (h hK)).resolve_left hn

open Classical in
private theorem unary {start S : Finset (Fn α)} {b u} {a : Fn α}
    (ha : a ∈ S) (ih : ∀ Q ⊆ S, Alloc start b u Q)
    (K : Finset (Fn α)) (hK : K ⊆ insert (fun x => !(a x)) S) :
    Alloc start b (u+1) K := by
  let t : Fn α := fun x => !(a x)
  by_cases ht : t ∈ K
  · let D := K.erase t
    let Q := insert a D
    have hD : D ⊆ S := erase_sub hK
    have hQ : Q ⊆ S := Finset.insert_subset ha hD
    obtain ⟨I,hi,hdep,i,hbi,j,huj,r,hr⟩ := ih Q hQ
    have hd := decomp D a
    have he : K.val = D.val + {t} := by
      simpa [D, Finset.insert_erase ht] using insv (Finset.notMem_erase t K)
    refine ⟨I,hi,?_,i,hbi,j+1,by omega,r+cost (decide (a∈D)),?_⟩
    · intro x y hxy z hz
      have q := hdep x y hxy
      by_cases hzt : z = t
      · subst z
        exact congrArg Bool.not (q a (Finset.mem_insert_self ..))
      · exact q z (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzt,hz⟩))
    · rw [he,hd.2]
      apply Run.neg
      rw [← hd.1]
      exact hr
  · apply bound (ih K ?_) (by omega) (by omega)
    intro z hz
    exact (Finset.mem_insert.mp (hK hz)).resolve_left (fun e => ht (by simpa only [← show z = t from e] using hz))

open Classical in
private theorem binary {start S : Finset (Fn α)} {b u} {a d : Fn α}
    (ha : a ∈ S) (hd : d ∈ S) (hne : a ≠ d) (o : Bool)
    (ih : ∀ Q ⊆ S, Alloc start b u Q)
    (K : Finset (Fn α)) (hK : K ⊆ insert (pair o a d) S) :
    Alloc start (b+1) u K := by
  let t := pair o a d
  by_cases ht : t ∈ K
  · let D := K.erase t
    let Q := insert a (insert d D)
    have hD : D ⊆ S := erase_sub hK
    obtain ⟨I,hi,hdep,i,hbi,j,huj,r,hr⟩ :=
      ih Q (Finset.insert_subset ha (Finset.insert_subset hd hD))
    have he : K.val = D.val + {t} := by
      simpa [D, Finset.insert_erase ht] using insv (Finset.notMem_erase t K)
    let X := D.erase a
    let Z := X.erase d
    have ea := decomp D a
    have ed := decomp X d
    have eqa : Q.val = Z.val + {a,d} := by
      have h1 := (decomp (insert d D) a).1
      rw [Finset.erase_insert_of_ne hne.symm] at h1
      change Q.val = (X.erase d).val + {a,d}
      rw [h1, ed.1]
      simp [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_comm, add_left_comm]
    have eqd : D.val = Z.val + keep (decide (a∈D)) a + keep (decide (d∈X)) d := by
      rw [ea.2,ed.2]
      ac_rfl
    refine ⟨I,hi,?_,i+1,by omega,j,huj,r+cost (decide (a∈D))+cost (decide (d∈X)),?_⟩
    · intro x y hxy z hz
      have q := hdep x y hxy
      by_cases hzt : z = t
      · subst z
        change (if o then a x || d x else a x && d x) =
          (if o then a y || d y else a y && d y)
        rw [q a (Finset.mem_insert_self ..),q d (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))]
      · exact q z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzt,hz⟩)))
    · rw [he,eqd]
      apply Run.bin
      rw [←eqa]
      exact hr
  · apply bound (ih K ?_) (by omega) (by omega)
    intro z hz
    exact (Finset.mem_insert.mp (hK hz)).resolve_left (fun e => ht (by simpa only [← show z = t from e] using hz))

theorem schedule {start S : Finset (Fn α)} {b u} (p : Prog start b u S) :
    ∀ K ⊆ S, Alloc start b u K := by
  induction p with
  | base =>
    intro K hK
    exact ⟨K,hK,fun _ _ h => h,0,le_rfl,0,le_rfl,0,Run.base⟩
  | neg h ha ih => exact unary ha ih
  | conj h ha hd ne ih => exact binary ha hd ne false ih
  | disj h ha hd ne ih => exact binary ha hd ne true ih

end RetainedSchedule3393

namespace RetainedBuild3393

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Sig (n : ℕ) := Word n → Bool
abbrev initial (n : ℕ) : Multiset (Sig n) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Word n => x i)
abbrev keep {n} (k : Bool) (a : Sig n) : Multiset (Sig n) := if k then {a} else 0
abbrev cost (k : Bool) : ℕ := if k then 1 else 0

abbrev Reaches (n b u : ℕ) (f : Sig n) : Prop :=
  ∀ R : ℕ → ℕ → ℕ → Multiset (Sig n) → Prop, R 0 0 0 (initial n) →
    (∀ i j r s (a : Sig n) k, R i j r (s+{a}) →
      R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
    (∀ i j r s (a d : Sig n) k l, R i j r (s+{a,d}) →
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
    R b u (b+1-n) {f}

private abbrev wires (gs : List Gate) (x : List Bool) := (Circuit.mk gs 0).wires x

private theorem wire_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wires, Circuit.wires]
  | cons g gs ih =>
    change (wires gs (x ++ [g.op.eval (g.inputs.map fun t => x.getD t false)])).length = _
    rw [ih]
    simp
    omega

private abbrev Has {n : ℕ} (gs : List Gate) (a : Sig n) : Prop :=
  ∃ t, t < n+gs.length ∧ ∀ x, (wires gs (List.ofFn x)).getD t false = a x

private abbrev St (n b u _ : ℕ) (s : Multiset (Sig n)) : Prop :=
  ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧
    (gs.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
    (gs.filter (fun g => g.op = GateOp.not)).length ≤ u ∧
    ∀ a ∈ s, Has gs a

private theorem emit {n b u r : ℕ} {s : Multiset (Sig n)} {gs : List Gate}
    (fan : FanInTwo ⟨gs,0⟩)
    (hb : (gs.filter (fun g => g.op ≠ GateOp.not)).length ≤ b)
    (hu : (gs.filter (fun g => g.op = GateOp.not)).length ≤ u)
    (g : Gate) (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (old : ∀ a ∈ s, Has gs a) (res : Sig n)
    (hr : ∀ x, g.op.eval (g.inputs.map (fun t => (wires gs (List.ofFn x)).getD t false)) = res x) :
    St n (b + (if g.op = GateOp.not then 0 else 1))
      (u + (if g.op = GateOp.not then 1 else 0)) r (s+{res}) := by
  let next := gs ++ [g]
  have run (x : Word n) : wires next (List.ofFn x) = wires gs (List.ofFn x) ++ [res x] := by
    simp [next, wires, Circuit.wires, List.foldl_append] at hr ⊢
    exact hr x
  have len (x : Word n) : (wires gs (List.ofFn x)).length = n + gs.length := by simp [wire_length]
  refine ⟨next, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact fan v hv
    · exact List.mem_singleton.mp hv ▸ legal
  · by_cases h : g.op = GateOp.not <;> simp [next,List.filter_append,h] <;> omega
  · by_cases h : g.op = GateOp.not <;> simp [next,List.filter_append,h] <;> omega
  · intro a ha
    rcases Multiset.mem_add.mp ha with hs | hs
    · obtain ⟨t,ht,read⟩ := old a hs
      refine ⟨t, by simp [next]; omega, fun x => ?_⟩
      rw [run, List.getD_append _ _ _ _ ((len x).symm ▸ ht), read]
    · have eq : a = res := Multiset.mem_singleton.mp hs
      subst a
      refine ⟨n+gs.length, by simp [next], fun x => ?_⟩
      rw [run, ← len x]
      simp

theorem to_circuit {n b u : ℕ} (f : Sig n) (reach : Reaches n b u f) :
    ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
      (C.gates.filter (fun g => g.op = GateOp.not)).length ≤ u ∧
      ∀ x : Word n, C.eval (List.ofFn x) = f x := by
  have init : St n 0 0 0 (initial n) := by
    refine ⟨[], by simp [FanInTwo], by simp, by simp, ?_⟩
    intro a ha
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
    refine ⟨i.val, by simp, fun x => ?_⟩
    change (List.ofFn x).getD i.val false = x i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have neg : ∀ i j r s (a : Sig n) k, St n i j r (s+{a}) →
      St n i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)}) := by
    rintro i j r s a k ⟨gs,fan,hb,hu,known⟩
    obtain ⟨v,_,read⟩ := known a (by simp)
    have prior (t : Sig n) (ht : t ∈ s+keep k a) : Has gs t := by
      apply known
      cases k <;> simp [keep] at ht ⊢ <;> tauto
    simpa using emit (r := r+cost k) fan hb hu ⟨.not,[v]⟩ (by simp)
      prior (fun x => !(a x)) (by intro x; exact congrArg Bool.not (read x))
  have binary : ∀ i j r s (a d : Sig n) k l, St n i j r (s+{a,d}) →
      St n (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
      St n (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x}) := by
    rintro i j r s a d k l ⟨gs,fan,hb,hu,known⟩
    obtain ⟨v,_,readA⟩ := known a (by simp)
    obtain ⟨z,_,readD⟩ := known d (by simp)
    have prior (t : Sig n) (ht : t ∈ s+keep k a+keep l d) : Has gs t := by
      apply known
      cases k <;> cases l <;> simp [keep] at ht ⊢ <;> tauto
    constructor
    · simpa using emit (r := r+cost k+cost l) fan hb hu ⟨.and,[v,z]⟩ (by simp)
        prior (fun x => a x && d x) (by
          intro x
          simpa [GateOp.eval, List.getD_eq_getElem?_getD] using congrArg₂ Bool.and (readA x) (readD x))
    · simpa using emit (r := r+cost k+cost l) fan hb hu ⟨.or,[v,z]⟩ (by simp)
        prior (fun x => a x || d x) (by
          intro x
          simpa [GateOp.eval, List.getD_eq_getElem?_getD] using congrArg₂ Bool.or (readA x) (readD x))
  obtain ⟨gs,fan,hb,hu,known⟩ := reach (St n) init neg binary
  obtain ⟨idx,_,read⟩ := known f (by simp)
  exact ⟨⟨gs,idx⟩, fan, hb, hu, read⟩

theorem to_circuit_posted {n b u : ℕ} (f : (Fin n → Bool) → Bool) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let W := Fin n → Bool
    let T := W → Bool
    let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
    let keepP := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
    let costP := fun (k : Bool) => if k then (1 : Nat) else 0
    let reaches := fun (v w : Nat) (t : T) =>
      ∀ R : Nat → Nat → Nat → Multiset T → Prop, R 0 0 0 start →
        (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
          R i (j+1) (r+costP k) (s+keepP k a+{fun x => !(a x)})) →
        (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
          R (i+1) j (r+costP k+costP l) (s+keepP k a+keepP l d+{fun x => a x && d x}) ∧
          R (i+1) j (r+costP k+costP l) (s+keepP k a+keepP l d+{fun x => a x || d x})) →
        R v w (v+1-n) {t}
    reaches b u f → ∃ C : Circuit, FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ GateOp.not)).length ≤ b ∧
      (C.gates.filter (fun g => g.op = GateOp.not)).length ≤ u ∧ ∀ x : W, C.eval (List.ofFn x) = f x := by
  dsimp only
  intro posted
  have h : Reaches n b u f := by
    intro R init neg bin
    apply posted R init
    · intro i j r s a k prev
      have step := neg i j r s a k prev
      cases k <;> simpa [keep,cost] using step
    · intro i j r s a d k l prev
      have step := bin i j r s a d k l prev
      cases k <;> cases l <;> simpa [keep,cost] using step
  obtain ⟨C,fan,cb,cu,he⟩ := to_circuit f h
  refine ⟨C,fan,?_,?_,he⟩
  · convert! cb using 1
    congr!
  · exact cu

end RetainedBuild3393

namespace RetainedBridge3393

theorem main : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Bool
  let T := W → Bool
  let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
  let keep := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
  let cost := fun (k : Bool) => if k then (1 : Nat) else 0
  let reaches := fun (b u : Nat) (f : T) =>
    ∀ R : Nat → Nat → Nat → Multiset T → Prop,
      R 0 0 0 start →
      (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
        R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
      (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
      R b u (b+1-n) {f}
  ∀ (B U : Nat) (f : T),
    (∀ i : Fin n, ∃ x : W, f (Function.update x i false) ≠ f (Function.update x i true)) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ B ∧
      (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ U ∧
      ∀ x : W, C.eval (List.ofFn x) = f x) ↔
      ∃ b ≤ B, ∃ u ≤ U, reaches b u f) := by
  classical
  intro n hn
  dsimp only
  intro B U f essential
  constructor
  · rintro ⟨C, legal, hb, hu, eval⟩
    have nonconst : ¬ ∃ v : Bool, f = fun _ => v := by
      rintro ⟨v, hv⟩
      obtain ⟨x, hx⟩ := essential ⟨0, hn⟩
      exact hx (by rw [hv])
    obtain ⟨b, hb', u, hu', S, prog, hf⟩ :=
      RetainedNormalize3393.normalize C legal eval nonconst
    have inputsEq : RetainedNormalize3393.inputs n = RetainedInputs3393.start n :=
      (RetainedInputs3393.start_image n).symm
    rw [inputsEq] at prog
    obtain ⟨I, hI, dep, i, hi, j, hj, r, run⟩ :=
      RetainedSchedule3393.schedule prog {f} (Finset.singleton_subset_iff.mpr hf)
    have essential' : ∀ i : Fin n, ∃ x : Fin n → Bool,
        f (Function.update x i false) ≠ f (Function.update x i true) := by
      intro i
      obtain ⟨x, hx⟩ := essential i
      refine ⟨x, ?_⟩
      convert hx using 1 <;> congr!
    have initial := RetainedInputs3393.essential_full f I hI
      (fun x y hxy => dep x y hxy f (Finset.mem_singleton_self f)) essential'
    rw [initial] at run
    have ledger := RetainedSchedule3393.count run
    simp only [Finset.card_val, Finset.card_singleton, RetainedInputs3393.start_card] at ledger
    have used : r = i+1-n := by omega
    subst r
    refine ⟨i, hi.trans (hb'.trans ?_), j, hj.trans (hu'.trans ?_), ?_⟩
    · convert hb using 1
      congr!
    · exact hu
    intro R base neg binary
    apply RetainedSchedule3393.liftRun run R base
    · intro ii jj rr s a k prior
      specialize neg ii jj rr s a k prior
      cases k <;> simpa [RetainedSchedule3393.cost, RetainedSchedule3393.keep] using neg
    · intro ii jj rr s a d k l prior
      specialize binary ii jj rr s a d k l prior
      cases k <;> cases l <;> simpa [RetainedSchedule3393.cost, RetainedSchedule3393.keep] using binary
  · rintro ⟨b, hb, u, hu, run⟩
    obtain ⟨C, fan, cb, cu, he⟩ := RetainedBuild3393.to_circuit_posted (n:=n) (b:=b) (u:=u) f run
    exact ⟨C, fan, cb.trans hb, cu.trans hu, he⟩

end RetainedBridge3393

end RetainedBaseAux

theorem retainedBase : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Bool
  let T := W → Bool
  let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
  let keep := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
  let cost := fun (k : Bool) => if k then (1 : Nat) else 0
  let reaches := fun (b u : Nat) (f : T) =>
    ∀ R : Nat → Nat → Nat → Multiset T → Prop,
      R 0 0 0 start →
      (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
        R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
      (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
      R b u (b+1-n) {f}
  ∀ (B U : Nat) (f : T),
    (∀ i : Fin n, ∃ x : W, f (Function.update x i false) ≠ f (Function.update x i true)) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ B ∧
      (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ U ∧
      ∀ x : W, C.eval (List.ofFn x) = f x) ↔
      ∃ b ≤ B, ∃ u ≤ U, reaches b u f) :=
  RetainedBaseAux.RetainedBridge3393.main

/-! Projection of monotone one-hot circuits to a submatrix, with an explicit gate saving per indispensable deleted input. -/

namespace TrueTwin59415
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (initial : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) initial

theorem run_append (a b : List Gate) (w : List Bool) :
    run (a ++ b) w = run b (run a w) := by simp [run,List.foldl_append]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]; simp; omega

end TrueTwin59415

namespace DropInput59415
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TrueTwin59415

inductive Ref where
  | const (b : Bool)
  | wire (i : Nat)
  deriving DecidableEq, Inhabited

def read (w : List Bool) : Ref → Bool
  | .const b => b
  | .wire i => w.getD i false

inductive Step where
  | reuse (r : Ref)
  | emit (g : Gate)

def test (w : List Bool) : Step → Bool
  | .reuse r => read w r
  | .emit g => g.op.eval (g.inputs.map fun i => w.getD i false)

def smartJoin (d : Bool) : Ref → Ref → Step
  | .const b, y => .reuse (if b=d then y else .const b)
  | x, .const b => .reuse (if b=d then x else .const b)
  | .wire u, .wire v => .emit ⟨if d then .and else .or,[u,v]⟩

theorem test_join (w) (d) (a b) : test w (smartJoin d a b) =
    (if d then read w a && read w b else read w a || read w b) := by
  cases d <;> cases a with
  | const c => cases c <;> simp [test,smartJoin,read]
  | wire i => cases b with
    | const c => cases c <;> simp [test,smartJoin,read]
    | wire j => simp [test,smartJoin,read,GateOp.eval]

def smartNeg : Ref → Step
  | .const b => .reuse (.const (!b))
  | .wire i => .emit ⟨.not,[i]⟩

@[simp] theorem test_neg (w) (a) : test w (smartNeg a) = !read w a := by
  cases a <;> simp [test,smartNeg,read,GateOp.eval]

def act (op : GateOp) (xs : List Ref) : Step :=
  match op,xs with
  | .not, rs => smartNeg (rs.headD (.const false))
  | .and, [] => .reuse (.const true)
  | .or, [] => .reuse (.const false)
  | .and, [a] | .or, [a] => .reuse a
  | .and, a::b::_ => smartJoin true a b
  | .or, a::b::_ => smartJoin false a b
  | _,_ => .reuse (.const false)

theorem test_act (w) (op : GateOp) (xs : List Ref)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hl : xs.length ≤ 2) :
    test w (act op xs) = op.eval (xs.map (read w)) := by
  rcases hop with rfl | rfl | rfl
  all_goals cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => first | exact test_neg w a | simp [act,test,GateOp.eval]
    | cons b xs =>
      cases xs with
      | nil => simp [act,test_join,GateOp.eval]
      | cons c xs => simp at hl

def charge : Step → Nat
  | .reuse _ => 0
  | .emit _ => 1

/-- A fixed wire at an effective input of a binary gate, or at the first
    operand of a NOT, eliminates the gate. -/
def effective {α} (op : GateOp) (is : List α) : List α :=
  match op with
  | .not => is.take 1
  | _ => is

theorem savings (op : GateOp) (rs : List Ref) (c : Bool)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hl : rs.length ≤ 2)
    (hc : Ref.const c ∈ effective op rs) :
    charge (act op rs) = 0 := by
  rcases hop with rfl | rfl | rfl
  all_goals cases rs with
  | nil => simp [effective] at hc
  | cons a xs =>
    cases xs with
    | nil =>
      simp [effective] at hc
      subst a
      cases c <;> rfl
    | cons b xs =>
      cases xs with
      | nil =>
        simp [effective] at hc
        first
        | subst a; cases c <;> rfl
        | rcases hc with ha|hb
          · subst a; cases c <;> rfl
          · subst b; cases a <;> cases c <;> rfl
      | cons u xs => simp at hl

def extra : Step → List Gate
  | .reuse _ => []
  | .emit g => [g]

def dest (k : Nat) : Step → Ref
  | .reuse r => r
  | .emit _ => .wire k

def Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def notTag : GateOp → Bool
  | .not => true
  | _ => false

def goodStep (op : GateOp) (s : Step) : Prop :=
  ∀ g ∈ extra s, Legal g ∧ notTag g.op ≤ notTag op

theorem act_basis (op) (rs : List Ref)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hl : rs.length ≤ 2) :
    goodStep op (act op rs) := by
  rcases hop with rfl | rfl | rfl
  all_goals cases rs with
  | nil => simp [goodStep,act,smartNeg,extra]
  | cons a rs =>
    cases rs with
    | nil => cases a <;> simp [goodStep,act,smartNeg,extra,Legal,notTag]
    | cons b rs =>
      cases rs with
      | nil => cases a <;> cases b <;> simp [goodStep,act,smartJoin,smartNeg,extra,Legal,notTag]
      | cons c rs => simp at hl

def Valid (k : Nat) : Ref → Prop
  | .const _ => True
  | .wire i => i < k

theorem dest_valid (k op) (rs : List Ref) (hr : ∀ r ∈ rs, Valid k r)
    (hop : op = .and ∨ op = .or ∨ op = .not) (hl : rs.length ≤ 2) :
    Valid (k+(extra (act op rs)).length) (dest k (act op rs)) := by
  rcases hop with rfl | rfl | rfl
  all_goals cases rs with
  | nil => simp [act,smartNeg,dest,Valid]
  | cons a rs =>
    have va := hr a (by simp)
    cases rs with
    | nil => cases a <;> simp_all [act,smartNeg,extra,dest,Valid]
    | cons b rs =>
      have vb := hr b (by simp)
      cases rs with
      | nil =>
        cases a with
        | const c => cases c <;> cases b <;> simp_all [act,smartNeg,smartJoin,extra,dest,Valid]
        | wire i => cases b with
          | const c => cases c <;> simp_all [act,smartNeg,smartJoin,extra,dest,Valid]
          | wire j => simp_all [act,smartNeg,smartJoin,extra,dest,Valid]
      | cons c rs => simp at hl

theorem extra_length (s : Step) : (extra s).length = charge s := by cases s <;> rfl

theorem read_keep (w : List Bool) (s : Step) (r : Ref) (h : Valid w.length r) :
    read (run (extra s) w) r = read w r := by
  cases s with
  | reuse t => rfl
  | emit g =>
    cases r with
    | const b => rfl
    | wire i => exact List.getD_append _ _ _ _ h

theorem read_fresh (w : List Bool) (s : Step) :
    read (run (extra s) w) (dest w.length s) = test w s := by
  cases s with
  | reuse r => rfl
  | emit g => simp [extra,dest,read,run,test,List.getD_eq_getElem?_getD]

structure State where
  refs : List Ref
  built : List Gate

def refAt (st : State) (i : Nat) : Ref := st.refs.getD i (.const false)
def next (st : State) (g : Gate) : Step := act g.op (g.inputs.map (refAt st))

def advance (n : Nat) (st : State) (g : Gate) : State :=
  let s := next st g
  ⟨st.refs ++ [dest (n+st.built.length) s], st.built ++ extra s⟩

def Ready (n : Nat) (st : State) : Prop :=
  ∀ r ∈ st.refs, Valid (n+st.built.length) r

theorem refAt_valid {n st} (rd : Ready n st) (i : Nat) :
    Valid (n+st.built.length) (refAt st i) := by
  unfold refAt
  rw [List.getD_eq_getElem?_getD]
  cases e : st.refs[i]? with
  | none => trivial
  | some r => exact rd _ (List.mem_of_getElem? e)

theorem ready_advance {n st g} (rd : Ready n st) (hg : Legal g) : Ready n (advance n st g) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · have small := rd r h
    cases r with
    | const b => trivial
    | wire i =>
      change i < n + (st.built ++ _).length
      simp only [List.length_append]
      change i < n + st.built.length at small
      omega
  · obtain rfl : r = dest (n+st.built.length) (next st g) := List.mem_singleton.mp h
    have v := dest_valid (n+st.built.length) g.op (g.inputs.map (refAt st))
      (fun _ hm => by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
        exact refAt_valid rd i) hg.1 (by simpa using hg.2)
    simpa only [advance,next,List.length_append,Nat.add_assoc] using v

theorem decode_ref (w : List Bool) (st : State) (i : Nat) :
    read w (refAt st i) = (st.refs.map (read w)).getD i false := by
  simp only [refAt,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases st.refs[i]? <;> rfl

theorem advance_correct {n st g} (rd : Ready n st) (hg : Legal g) (base : List Bool)
    (bl : base.length=n) :
    let w := run st.built base
    let s := advance n st g
    s.refs.map (read (run s.built base)) =
      (st.refs.map (read w)) ++ [g.op.eval (g.inputs.map fun i => (st.refs.map (read w)).getD i false)] := by
  let w := run st.built base
  have wl : w.length = n + st.built.length := by simp [w,run_length,bl]
  let a := next st g
  change (st.refs ++ [dest (n+st.built.length) a]).map (read (run (st.built ++ extra a) base)) = _
  rw [run_append]
  change (st.refs ++ [dest (n+st.built.length) a]).map (read (run (extra a) w)) = _
  simp only [List.map_append,List.map_cons,List.map_nil]
  have old : st.refs.map (read (run (extra a) w)) = st.refs.map (read w) := by
    apply List.map_congr_left
    intro r hr
    exact read_keep w a r (wl ▸ rd r hr)
  have new : read (run (extra a) w) (dest (n+st.built.length) a) = test w a := wl ▸ read_fresh w a
  rw [old,new]
  have eq := test_act w g.op (g.inputs.map (refAt st)) hg.1 (by simpa using hg.2)
  simp only [List.map_map,Function.comp_def,decode_ref] at eq
  rw [show test w a = _ from eq]

end DropInput59415

namespace DropInput59415
open PEqualNP.CircuitLowerBounds

/-- Each gate counts once even if both operands are the fixed input. -/
def touches (i : ℕ) (g : Gate) : Bool := decide (i ∈ effective g.op g.inputs)

abbrev notCount (gs : List Gate) := gs.countP (fun g => notTag g.op)

theorem effective_map {α β : Type} (op : GateOp) (f : α → β) (xs : List α) :
    effective op (xs.map f) = (effective op xs).map f := by
  cases op <;> simp [effective,List.map_take]

theorem slot_kept (n : ℕ) (st : State) (g : Gate) (i : ℕ) (hi : i < st.refs.length) :
    refAt (advance n st g) i = refAt st i := by
  exact List.getD_append _ _ _ _ hi

theorem cost_next (st : State) (g : Gate) (i : ℕ)
    (fixed : refAt st i = .const false) (hg : Legal g) :
    (extra (next st g)).length + (if touches i g then 1 else 0) ≤ 1 := by
  rw [extra_length]
  by_cases h : i ∈ effective g.op g.inputs
  · have mem : Ref.const false ∈ effective g.op (g.inputs.map (refAt st)) := by
      rw [effective_map, ←fixed]
      exact List.mem_map_of_mem h
    have saved := savings g.op (g.inputs.map (refAt st)) false hg.1 (by simpa using hg.2) mem
    simp [next,touches,h,saved]
  · simp only [touches,decide_eq_true_eq,h,ite_false,Nat.add_zero]
    cases next st g <;> simp [charge]

theorem next_legal (st : State) (g : Gate) (hg : Legal g) :
    ∀ h ∈ extra (next st g), Legal h ∧ notTag h.op ≤ notTag g.op :=
  act_basis g.op (g.inputs.map (refAt st)) hg.1 (by simpa using hg.2)

theorem next_nots (st : State) (g : Gate) (hg : Legal g) :
    notCount (extra (next st g)) ≤ if notTag g.op then 1 else 0 := by
  have basis := next_legal st g hg
  cases eq : next st g with
  | reuse r => simp [extra]
  | emit h =>
    rw [eq] at basis
    have rel := (basis h (by simp [extra])).2
    cases a : notTag h.op <;> cases b : notTag g.op <;> simp_all [extra,notCount,Bool.le_iff_imp]

/-- Fixing an input eliminates each gate that directly queries it at an
    effective operand, while preserving the basis and the NOT budget. -/
theorem fold_budget (n : ℕ) (st : State) (gs : List Gate) (i : ℕ)
    (hi : i < st.refs.length) (fixed : refAt st i = .const false)
    (baseOK : ∀ g ∈ st.built, Legal g) (gatesOK : ∀ g ∈ gs, Legal g) :
    let fin := gs.foldl (advance n) st
    fin.built.length + gs.countP (touches i) ≤ st.built.length + gs.length ∧
    notCount fin.built ≤ notCount st.built + notCount gs ∧
    ∀ g ∈ fin.built, Legal g := by
  induction gs generalizing st with
  | nil => simpa [notCount] using baseOK
  | cons g gs ih =>
    let s := advance n st g
    have hg := gatesOK g (by simp)
    have hi' : i < s.refs.length := by simp [s,advance]; omega
    have fixed' : refAt s i = .const false := (slot_kept n st g i hi).trans fixed
    have basis : ∀ h ∈ s.built, Legal h := by
      intro h hh
      rcases List.mem_append.1 hh with old | fresh
      · exact baseOK _ old
      · exact (next_legal st g hg h fresh).1
    obtain ⟨cost,nots,keep⟩ := ih s hi' fixed' basis (fun h hh => gatesOK h (by simp [hh]))
    refine ⟨?_,?_,keep⟩
    · have hs := cost_next st g i fixed hg
      simp only [List.foldl_cons,List.length_cons, List.countP_cons]
      change (List.foldl (advance n) s gs).built.length + _ ≤ _
      simp only [s,advance,List.length_append] at cost
      change (List.foldl (advance n) s gs).built.length + gs.countP (touches i) ≤ _ at cost
      cases hq : touches i g <;> simp only [hq,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at hs ⊢ <;> omega
    · have hs := next_nots st g hg
      simp only [List.foldl_cons]
      change notCount (List.foldl (advance n) s gs).built ≤ _
      change notCount (List.foldl (advance n) s gs).built ≤
        notCount (st.built ++ extra (next st g)) + notCount gs at nots
      simp only [notCount,List.countP_append,List.countP_cons] at *
      cases hq : notTag g.op <;> simp only [hq,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at hs ⊢ <;> omega

end DropInput59415

namespace DropInput59415
open PEqualNP.CircuitLowerBounds TrueTwin59415

theorem fold_correct (n : Nat) (gs : List Gate) (st : State) (base : List Bool)
    (bl : base.length=n) (rd : Ready n st) (leg : ∀ g ∈ gs, Legal g) :
    let t := gs.foldl (advance n) st
    t.refs.map (read (run t.built base)) =
      run gs (st.refs.map (read (run st.built base))) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    have hg := leg g (by simp)
    have h := ih (advance n st g) (ready_advance rd hg)
      (fun a ha => leg a (List.mem_cons_of_mem g ha))
    change _ = run gs (_ ++ [_])
    simp only [List.foldl_cons]
    rw [h,advance_correct rd hg base bl]

end DropInput59415

namespace InverterSim59415
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity TrueTwin59415 DropInput59415

def Pos (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def value (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem append_rel {s t : List Bool} {a b : Bool}
    (R : Nat → Bool → Bool → Prop) (eq : s.length = t.length)
    (old : ∀ i, R i (s.getD i false) (t.getD i false)) (new : R s.length a b)
    (i : Nat) : R i ((s++[a]).getD i false) ((t++[b]).getD i false) := by
  by_cases h : i < s.length
  · rw [List.getD_append _ _ _ _ h,List.getD_append _ _ _ _ (eq ▸ h)]
    exact old i
  by_cases h' : i = s.length
  · subst i
    have last (xs : List Bool) (d : Bool) : (xs++[d]).getD xs.length false = d := by
      simp [List.getD_eq_getElem?_getD]
    rw [last,eq,last,←eq]
    exact new
  · have hs : (s++[a]).length ≤ i := by simp; omega
    have ht : (t++[b]).length ≤ i := by simp; omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none hs,List.getElem?_eq_none ht,Option.getD_none]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : s.length ≤ i),
      List.getElem?_eq_none (by omega : t.length ≤ i),Option.getD_none] using old i

theorem run_old (gs : List Gate) (s : List Bool) (i : Nat) (hi : i < s.length) :
    (run gs s).getD i false = s.getD i false := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (s++[value s g])).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

private theorem mem_touch {i : Nat} {g : Gate} (hp : Pos g) :
    touches i g = true ↔ i ∈ g.inputs := by
  rcases hp.1 with a|a <;> simp [touches,effective,a]

private theorem pos_order (g : Gate) (hg : Pos g) (w z : List Bool)
    (hi : ∀ i ∈ g.inputs, w.getD i false ≤ z.getD i false) : value w g ≤ value z g := by
  obtain ⟨op,ins⟩ := g
  rcases hg with ⟨ho,len⟩
  change op = _ ∨ op = _ at ho
  change ins.length ≤ 2 at len
  rcases ho with rfl|rfl <;>
    cases ins with
    | nil => rfl
    | cons a tail =>
      have av := hi a (by simp)
      cases tail with
      | nil => simpa [value,GateOp.eval] using av
      | cons b tail =>
        have bv := hi b (by simp)
        cases tail with
        | nil =>
          cases hwa : w.getD a false <;> cases hza : z.getD a false <;>
            cases hwb : w.getD b false <;> cases hzb : z.getD b false <;>
            simp_all [value,GateOp.eval]
        | cons c tail => simp at len

theorem suffix_antitone (u : Nat) (gs : List Gate) (pos : ∀ g ∈ gs, Pos g)
    (avoid : ∀ g ∈ gs, touches u g = false)
    (w z : List Bool) (eq : w.length=z.length)
    (old : ∀ i, i≠u → w.getD i false ≤ z.getD i false) :
    ∀ i, i≠u → (run gs w).getD i false ≤ (run gs z).getD i false := by
  induction gs generalizing w z with
  | nil => exact old
  | cons g gs ih =>
    have hp := pos g (by simp)
    have ha := avoid g (by simp)
    have nm : u ∉ g.inputs := fun a => by have := (mem_touch hp).2 a; simp_all
    have next := pos_order g hp w z (fun i hi => old i (fun e => nm (e ▸ hi)))
    exact ih (fun t ht => pos t (by simp [ht])) (fun t ht => avoid t (by simp [ht]))
      (w++[value w g]) (z++[value z g]) (by simp [eq])
      (append_rel (fun i a b => i≠u → a≤b) eq old (fun _ => next))

end InverterSim59415

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open DropInput59415 TrueTwin59415 InverterSim59415

namespace SideMinor72532

theorem witnesses_force (C : Circuit) (hm : Monotone2 C) (i : ℕ)
    (x y z : List Bool) (len : x.length = y.length)
    (order : ∀ j : Fin x.length, j.val ≠ i → x.getD j false ≤ y.getD j false)
    (ex : C.eval x = true) (ey : C.eval y = false)
    (ez : C.eval z = true) (zbit : z.getD i false = false) (iz : i < z.length) :
    0 < C.gates.countP (touches i) := by
  by_contra! zero
  have null : C.gates.countP (touches i) = 0 := by omega
  have avoid (g) (hg : g ∈ C.gates) : touches i g = false := by
    exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp null g hg)
  have notout : C.output ≠ i := by
    intro e
    change (run C.gates z).getD C.output false = true at ez
    rw [e, run_old _ _ _ iz, zbit] at ez
    contradiction
  have all (j : ℕ) (h : j ≠ i) : x.getD j false ≤ y.getD j false := by
    by_cases lt : j < x.length
    · exact order ⟨j,lt⟩ h
    · rw [List.getD_eq_default _ _ (by omega : x.length ≤ j),
          List.getD_eq_default _ _ (by omega : y.length ≤ j)]
  have bad := suffix_antitone i C.gates (fun g hg => hm g hg) avoid
    x y len all C.output notout
  change C.eval x ≤ C.eval y at bad
  rw [ex,ey] at bad
  exact (by decide : ¬true ≤ false) bad

/-- A change of variable names and substitution of false constants. If an
    effectively read primary is fixed, at least one gate disappears. -/
theorem restrict (C : Circuit) (hm : Monotone2 C) (refs : List Ref) (n i : ℕ)
    (small : ∀ r ∈ refs, Valid n r)
    (index : i < refs.length) (fixed : refs.getD i (.const false) = .const false)
    (mandatory : 0 < C.gates.countP (touches i))
    (a b : List Bool) (la : a.length = n) (lb : b.length = n)
    (diff : C.eval (refs.map (read a)) ≠ C.eval (refs.map (read b))) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧
      ∀ x : List Bool, x.length = n → D.eval x = C.eval (refs.map (read x)) := by
  let st : State := ⟨refs,[]⟩
  let fin := C.gates.foldl (advance n) st
  have rd : Ready n st := by simpa [Ready,st] using small
  have leg (g) (hg : g ∈ C.gates) : Legal g := by
    have h := hm g hg
    exact ⟨h.1.elim Or.inl (fun e => Or.inr (Or.inl e)),h.2⟩
  have sem (x : List Bool) (hx : x.length=n) :
      read (run fin.built x) (refAt fin C.output) = C.eval (refs.map (read x)) := by
    rw [decode_ref]
    have h := fold_correct n C.gates st x hx rd leg
    change fin.refs.map (read (run fin.built x)) = run C.gates (refs.map (read x)) at h
    rw [h]
    rfl
  obtain ⟨cost,nots,leg'⟩ := fold_budget n st C.gates i index fixed (by simp [st]) leg
  have no : notCount C.gates = 0 := by
    apply List.countP_eq_zero.mpr
    intro g hg
    have h : g.op = .and ∨ g.op = .or := (hm g hg).1
    rcases h with h|h <;> simp [notTag,h]
  have no' : notCount fin.built = 0 := by
    change notCount fin.built ≤ 0 + notCount C.gates at nots
    omega
  cases eq : refAt fin C.output with
  | const t =>
    have p := sem a la
    have q := sem b lb
    simp only [eq,DropInput59415.read] at p q
    exact (diff (p.symm.trans q)).elim
  | wire o =>
    refine ⟨⟨fin.built,o⟩,?_,?_,?_⟩
    · intro g hg
      have ho := leg' g hg
      have nn := List.countP_eq_zero.mp no' g hg
      refine ⟨?_,ho.2⟩
      rcases ho.1 with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · simp [h,notTag] at nn
    · change fin.built.length + 1 ≤ C.gates.length
      change fin.built.length + C.gates.countP (touches i) ≤ 0+C.gates.length at cost
      omega
    · intro x hx
      change (run fin.built x).getD o false = _
      simpa only [eq,DropInput59415.read] using sem x hx

abbrev full (i j : Fin 5) := (20495393 : ℕ).testBit (5*i.val+j.val)
abbrev mid (i : Fin 3) (j : Fin 4) := (2439 : ℕ).testBit (4*i.val+j.val)
abbrev core (i j : Fin 3) := (355 : ℕ).testBit (3*i.val+j.val)

def refA : List Ref :=
  [.const false,.const false,.wire 0,.wire 1,.wire 2,
   .const false,.wire 3,.wire 4,.wire 5,.wire 6]
def refB : List Ref :=
  [.wire 0,.wire 1,.wire 2,.wire 3,.wire 4,.const false,.wire 5]

/-- Discard any number of unselected rows and columns. The bound credits one
    column with positive and negative witnesses for indispensable gate use. -/
theorem submatrix {n m a b : ℕ} (A : Fin n → Fin m → Bool) (B : Fin a → Fin b → Bool)
    (row : Fin a → Fin n) (col : Fin b → Fin m) (refs : List Ref) (i : ℕ)
    (small : ∀ r ∈ refs, Valid (a+b) r)
    (index : i < refs.length) (fixed : refs.getD i (.const false) = .const false)
    (mapped : ∀ u v, refs.map (DropInput59415.read (oneEach u v)) = oneEach (row u) (col v))
    (sub : ∀ u v, A (row u) (col v) = B u v)
    (p q : Fin a × Fin b) (hp : B p.1 p.2 = true) (hq : B q.1 q.2 = false)
    (C : Circuit) (hm : Monotone2 C) (rep : Represents A C)
    (must : 0 < C.gates.countP (touches i)) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + 1 ≤ C.size ∧ Represents B D := by
  have sz (u : Fin a) (v : Fin b) : (oneEach u v).length=a+b := by simp [oneEach]
  have val (u : Fin a) (v : Fin b) :
      C.eval (refs.map (DropInput59415.read (oneEach u v))) = B u v := by
    rw [mapped,rep,sub]
  obtain ⟨D,md,bd,ev⟩ := restrict C hm refs (a+b) i small index fixed must
    (oneEach p.1 p.2) (oneEach q.1 q.2) (sz ..) (sz ..) (by rw [val,val,hp,hq]; decide)
  exact ⟨D,md,bd,fun u v => (ev _ (sz u v)).trans (val u v)⟩


end SideMinor72532

namespace SideCore72532
abbrev Sig := BitVec 9
def cost (k : Bool) : Nat := if k then 1 else 0
def keep (k : Bool) (a : Sig) : Multiset Sig := if k then {a} else 0
def op (o : Bool) (a d : Sig) : Sig := if o then a ||| d else a &&& d

inductive Live (initial : Multiset Sig) : Nat → Nat → Multiset Sig → Prop where
  | base : Live initial 0 0 initial
  | bin {i r s a d} (k l o : Bool) (h : Live initial i r (s+{a,d})) :
    Live initial (i+1) (r+cost k+cost l) (s+keep k a+keep l d+{op o a d})

private def pos : List Nat := [0,1,5,6,8]
private def neg : List Nat := [2,3,4,7]
private def viable (xs : List Sig) : Bool :=
  pos.all fun i => neg.all fun j => xs.any fun w => w.getLsbD i && !w.getLsbD j

private def ordered (S : Multiset Sig) (i j : Nat) : Prop :=
  ∀ w ∈ S, w.getLsbD i = true → w.getLsbD j = true

private theorem viable_iff (xs : List Sig) :
    viable xs = true ↔ ∀ i ∈ pos, ∀ j ∈ neg, ¬ ordered (↑xs) i j := by
  unfold viable ordered
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Multiset.mem_coe]
  push Not
  simp

private theorem ordered_step {s : Multiset Sig} {a d : Sig} {i j : Nat}
    (k l o : Bool) (before : ordered (s+{a,d}) i j) :
    ordered (s+keep k a+keep l d+{op o a d}) i j := by
  have aa := before a (by simp)
  have dd := before d (by simp)
  intro w hw on
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hw
  rcases hw with ((base|left)|right)|rfl
  · exact before w (by simp [base]) on
  · cases k <;> simp_all [keep]
  · cases l <;> simp_all [keep]
  · cases o <;> simp_all [op]
    tauto

private def saved (k : Bool) (a : Sig) : List Sig := if k then [a] else []
private def updated (xs : List Sig) (a d : Sig) (k l o : Bool) :=
  op o a d :: (saved k a ++ saved l d ++ (xs.erase a).erase d)

private def search : Nat → Nat → List Sig → Bool
  | 0, _, xs => viable xs && (xs == [355])
  | n+1, b, xs =>
    viable xs && ((xs == [355]) || xs.any fun a => (xs.erase a).any fun d =>
      [false,true].any fun k => [false,true].any fun l =>
        (decide (cost k + cost l ≤ b) && [false,true].any fun o =>
          search n (b - (cost k + cost l)) (updated xs a d k l o)))

private theorem viable_of_search {n b xs} (h : search n b xs = true) : viable xs = true := by
  cases n <;> simp only [search,Bool.and_eq_true] at h <;> exact h.1

private theorem event {xs : List Sig} {s : Multiset Sig} {a d : Sig}
    (h : (↑xs : Multiset Sig) = s+{a,d}) (k l o : Bool) :
    a ∈ xs ∧ d ∈ xs.erase a ∧
    (↑(updated xs a d k l o) : Multiset Sig) = s+keep k a+keep l d+{op o a d} := by
  have mem : a ∈ (↑xs : Multiset Sig) := h ▸ (by simp)
  have erase : (↑(xs.erase a) : Multiset Sig) = s+{d} := by
    rw [←Multiset.coe_erase,h]
    simp [Multiset.insert_eq_cons]
  have memD : d ∈ (↑(xs.erase a) : Multiset Sig) := erase ▸ (by simp)
  have erase2 : (↑((xs.erase a).erase d) : Multiset Sig) = s := by
    rw [←Multiset.coe_erase,erase]
    rw [add_comm,Multiset.singleton_add, Multiset.erase_cons_head]
  refine ⟨mem,memD,?_⟩
  cases k <;> cases l <;>
    simp only [updated,saved,keep,Bool.false_eq_true,ite_false,ite_true,List.nil_append,
      List.cons_append,←Multiset.cons_coe,←Multiset.singleton_add,erase2,add_zero] <;> ac_rfl

private theorem back_step {s : Multiset Sig} {a d : Sig} (k l o : Bool) (n b : Nat)
    (post : ∀ ys : List Sig, (↑ys : Multiset Sig) = s+keep k a+keep l d+{op o a d} →
      search n b ys = true) (xs : List Sig) (hx : (↑xs : Multiset Sig) = s+{a,d}) :
    search (n+1) (b+cost k+cost l) xs = true := by
  obtain ⟨am,dm,eq⟩ := event hx k l o
  have yes := post _ eq
  have viableX : viable xs = true := by
    apply (viable_iff xs).2
    intro i hi j hj ord
    have bad := (viable_iff _).1 (viable_of_search yes) i hi j hj
    rw [eq] at bad
    rw [hx] at ord
    exact bad (ordered_step k l o ord)
  simp only [search, viableX, Bool.true_and, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  right
  refine ⟨a,am,d,dm,k,by cases k <;> simp,l,by cases l <;> simp,by omega,o,
    by cases o <;> simp,?_⟩
  simpa only [show b+cost k+cost l-(cost k+cost l)=b by omega] using yes

private theorem rewind {I : Multiset Sig} {i r S} (run : Live I i r S) (n b : Nat)
    (post : ∀ xs : List Sig, (↑xs : Multiset Sig) = S → search n b xs = true) :
    ∀ xs : List Sig, (↑xs : Multiset Sig) = I → search (n+i) (b+r) xs = true := by
  induction run generalizing n b with
  | base => exact post
  | bin k l o h ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (n+1) (b+cost k+cost l) (back_step k l o n b post)

private abbrev State := Nat × List Sig
private def children (b : Nat) (xs : List Sig) : List State :=
  xs.flatMap fun a => (xs.erase a).flatMap fun d => [false,true].flatMap fun k =>
    [false,true].flatMap fun l => [false,true].flatMap fun o =>
      let next := updated xs a d k l o
      if cost k + cost l ≤ b ∧ viable next = true then [(b-(cost k+cost l),next)] else []

private def Every {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

private theorem every_mem {α} {P : α → Prop} {x : α} {xs : List α}
    (h : Every P xs) (mem : x ∈ xs) : P x := by
  induction xs with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact h.1
    · exact ih h.2 m

private theorem checkedNode (n b : Nat) (xs : List Sig) (allowed : List State)
    (miss : xs ≠ [355])
    (bounds : (children b xs).all (fun v => allowed.contains v) = true)
    (proofs : Every (fun v : State => search n v.1 v.2 = false) allowed) :
    search (n+1) b xs = false := by
  by_contra! yes
  have hit : search (n+1) b xs = true := by simpa using yes
  simp only [search,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,beq_iff_eq] at hit
  rcases hit.2 with bad|⟨a,am,d,dm,k,km,l,lm,lim,o,om,suc⟩
  · exact miss bad
  let child : State := (b-(cost k+cost l),updated xs a d k l o)
  have mem : child ∈ children b xs := by
    simp only [children,List.mem_flatMap]
    refine ⟨a,am,d,dm,k,km,l,lm,o,om,?_⟩
    simp [child,lim,viable_of_search suc]
  have target := every_mem proofs (List.contains_iff_mem.mp (List.all_eq_true.mp bounds child mem))
  exact Bool.noConfusion (target.symm.trans suc)

-- GENERATED-CERTIFICATE
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s4 : search 2 0 [295,123,448] = false := 
  checkedNode 1 0 [295,123,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s3 : search 3 0 [123,7,448,292] = false := 
  checkedNode 2 0 [123,7,448,292] [(0,[295,123,448])] (by decide +kernel) (by decide +kernel) ⟨s4,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s6 : search 2 0 [123,295,448] = false := 
  checkedNode 1 0 [123,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s5 : search 3 0 [295,58,448,73] = false := 
  checkedNode 2 0 [295,58,448,73] [(0,[123,295,448])] (by decide +kernel) (by decide +kernel) ⟨s6,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s2 : search 4 0 [58,7,448,73,292] = false := 
  checkedNode 3 0 [58,7,448,73,292] [(0,[123,7,448,292]),(0,[295,58,448,73])] (by decide +kernel) (by decide +kernel) ⟨s3,s5,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s9 : search 2 0 [121,295,450] = false := 
  checkedNode 1 0 [121,295,450] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s8 : search 3 0 [295,450,56,73] = false := 
  checkedNode 2 0 [295,450,56,73] [(0,[121,295,450])] (by decide +kernel) (by decide +kernel) ⟨s9,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s11 : search 2 0 [295,121,450] = false := 
  checkedNode 1 0 [295,121,450] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s10 : search 3 0 [121,450,7,292] = false := 
  checkedNode 2 0 [121,450,7,292] [(0,[295,121,450])] (by decide +kernel) (by decide +kernel) ⟨s11,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s7 : search 4 0 [450,7,56,73,292] = false := 
  checkedNode 3 0 [450,7,56,73,292] [(0,[295,450,56,73]),(0,[121,450,7,292])] (by decide +kernel) (by decide +kernel) ⟨s8,s10,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s13 : search 3 0 [295,75,56,448] = false := 
  checkedNode 2 0 [295,75,56,448] [(0,[123,295,448])] (by decide +kernel) (by decide +kernel) ⟨s6,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s12 : search 4 0 [75,7,56,448,292] = false := 
  checkedNode 3 0 [75,7,56,448,292] [(0,[123,7,448,292]),(0,[295,75,56,448])] (by decide +kernel) (by decide +kernel) ⟨s3,s13,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s15 : search 3 0 [58,295,448,73] = false := 
  checkedNode 2 0 [58,295,448,73] [(0,[123,295,448])] (by decide +kernel) (by decide +kernel) ⟨s6,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s17 : search 2 0 [121,450,295] = false := 
  checkedNode 1 0 [121,450,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s16 : search 3 0 [450,295,56,73] = false := 
  checkedNode 2 0 [450,295,56,73] [(0,[121,450,295])] (by decide +kernel) (by decide +kernel) ⟨s17,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s18 : search 3 0 [75,295,56,448] = false := 
  checkedNode 2 0 [75,295,56,448] [(0,[123,295,448])] (by decide +kernel) (by decide +kernel) ⟨s6,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s20 : search 2 0 [450,121,295] = false := 
  checkedNode 1 0 [450,121,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s19 : search 3 0 [121,295,2,448] = false := 
  checkedNode 2 0 [121,295,2,448] [(0,[123,295,448]),(0,[450,121,295])] (by decide +kernel) (by decide +kernel) ⟨s6,s20,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s14 : search 4 0 [295,2,56,448,73] = false := 
  checkedNode 3 0 [295,2,56,448,73] [(0,[58,295,448,73]),(0,[450,295,56,73]),(0,[75,295,56,448]),(0,[121,295,2,448])] (by decide +kernel) (by decide +kernel) ⟨s15,s16,s18,s19,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s23 : search 2 0 [295,450,121] = false := 
  checkedNode 1 0 [295,450,121] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s22 : search 3 0 [450,121,7,292] = false := 
  checkedNode 2 0 [450,121,7,292] [(0,[295,450,121])] (by decide +kernel) (by decide +kernel) ⟨s23,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s25 : search 2 0 [450,295,121] = false := 
  checkedNode 1 0 [450,295,121] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s24 : search 3 0 [295,121,2,448] = false := 
  checkedNode 2 0 [295,121,2,448] [(0,[123,295,448]),(0,[450,295,121])] (by decide +kernel) (by decide +kernel) ⟨s6,s25,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s21 : search 4 0 [121,2,7,448,292] = false := 
  checkedNode 3 0 [121,2,7,448,292] [(0,[123,7,448,292]),(0,[450,121,7,292]),(0,[295,121,2,448])] (by decide +kernel) (by decide +kernel) ⟨s3,s22,s24,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s1 : search 5 0 [2,7,56,448,73,292] = false := 
  checkedNode 4 0 [2,7,56,448,73,292] [(0,[58,7,448,73,292]),(0,[450,7,56,73,292]),(0,[75,7,56,448,292]),(0,[295,2,56,448,73]),(0,[121,2,7,448,292])] (by decide +kernel) (by decide +kernel) ⟨s2,s7,s12,s14,s21,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s29 : search 2 0 [498,295,73] = false := 
  checkedNode 1 0 [498,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s28 : search 3 0 [480,295,73,146] = false := 
  checkedNode 2 0 [480,295,73,146] [(0,[498,295,73])] (by decide +kernel) (by decide +kernel) ⟨s29,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s31 : search 2 0 [466,105,295] = false := 
  checkedNode 1 0 [466,105,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s30 : search 3 0 [105,295,448,146] = false := 
  checkedNode 2 0 [105,295,448,146] [(0,[466,105,295])] (by decide +kernel) (by decide +kernel) ⟨s31,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s32 : search 3 0 [178,295,448,73] = false := 
  checkedNode 2 0 [178,295,448,73] [(0,[498,295,73])] (by decide +kernel) (by decide +kernel) ⟨s29,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s34 : search 2 0 [105,466,295] = false := 
  checkedNode 1 0 [105,466,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s33 : search 3 0 [466,32,295,73] = false := 
  checkedNode 2 0 [466,32,295,73] [(0,[498,295,73]),(0,[105,466,295])] (by decide +kernel) (by decide +kernel) ⟨s29,s34,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s27 : search 4 0 [32,295,448,73,146] = false := 
  checkedNode 3 0 [32,295,448,73,146] [(0,[480,295,73,146]),(0,[105,295,448,146]),(0,[178,295,448,73]),(0,[466,32,295,73])] (by decide +kernel) (by decide +kernel) ⟨s28,s30,s32,s33,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s36 : search 3 0 [121,2,295,448] = false := 
  checkedNode 2 0 [121,2,295,448] [(0,[123,295,448]),(0,[450,121,295])] (by decide +kernel) (by decide +kernel) ⟨s6,s20,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s35 : search 4 0 [2,295,56,448,73] = false := 
  checkedNode 3 0 [2,295,56,448,73] [(0,[58,295,448,73]),(0,[450,295,56,73]),(0,[75,295,56,448]),(0,[121,2,295,448])] (by decide +kernel) (by decide +kernel) ⟨s15,s16,s18,s36,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s38 : search 3 0 [506,448,295,73] = false := 
  checkedNode 2 0 [506,448,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s39 : search 3 0 [466,504,295,73] = false := 
  checkedNode 2 0 [466,504,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s37 : search 4 0 [504,448,295,73,146] = false := 
  checkedNode 3 0 [504,448,295,73,146] [(0,[506,448,295,73]),(0,[466,504,295,73])] (by decide +kernel) (by decide +kernel) ⟨s38,s39,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s41 : search 3 0 [251,121,295,448] = false := 
  checkedNode 2 0 [251,121,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s42 : search 3 0 [2,295,121,448] = false := 
  checkedNode 2 0 [2,295,121,448] [(0,[123,295,448]),(0,[450,295,121])] (by decide +kernel) (by decide +kernel) ⟨s6,s25,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s43 : search 3 0 [466,448,121,295] = false := 
  checkedNode 2 0 [466,448,121,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s40 : search 4 1 [121,295,448,146] = false := 
  checkedNode 3 1 [121,295,448,146] [(0,[251,121,295,448]),(0,[2,295,121,448]),(0,[466,448,121,295])] (by decide +kernel) (by decide +kernel) ⟨s41,s42,s43,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s45 : search 3 0 [121,295,448,146] = false := 
  checkedNode 2 0 [121,295,448,146] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s46 : search 3 0 [251,73,295,448] = false := 
  checkedNode 2 0 [251,73,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s47 : search 3 0 [219,121,295,448] = false := 
  checkedNode 2 0 [219,121,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s48 : search 3 0 [466,121,73,295] = false := 
  checkedNode 2 0 [466,121,73,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s44 : search 4 0 [121,73,295,448,146] = false := 
  checkedNode 3 0 [121,73,295,448,146] [(0,[121,295,448,146]),(0,[251,73,295,448]),(0,[219,121,295,448]),(0,[466,121,73,295])] (by decide +kernel) (by decide +kernel) ⟨s45,s46,s47,s48,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s50 : search 3 0 [186,121,295,448] = false := 
  checkedNode 2 0 [186,121,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s49 : search 4 0 [121,56,295,448,146] = false := 
  checkedNode 3 0 [121,56,295,448,146] [(0,[121,295,448,146]),(0,[186,121,295,448])] (by decide +kernel) (by decide +kernel) ⟨s45,s50,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s53 : search 2 0 [482,295,73] = false := 
  checkedNode 1 0 [482,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s54 : search 2 0 [107,295,448] = false := 
  checkedNode 1 0 [107,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s52 : search 3 0 [34,295,448,73] = false := 
  checkedNode 2 0 [34,295,448,73] [(0,[482,295,73]),(0,[107,295,448])] (by decide +kernel) (by decide +kernel) ⟨s53,s54,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s51 : search 4 1 [186,295,448,73] = false := 
  checkedNode 3 1 [186,295,448,73] [(0,[34,295,448,73]),(0,[506,448,295,73]),(0,[251,73,295,448])] (by decide +kernel) (by decide +kernel) ⟨s52,s38,s46,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s56 : search 3 0 [186,295,448,73] = false := 
  checkedNode 2 0 [186,295,448,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s57 : search 3 0 [466,186,295,73] = false := 
  checkedNode 2 0 [466,186,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s55 : search 4 0 [186,146,295,448,73] = false := 
  checkedNode 3 0 [186,146,295,448,73] [(0,[186,295,448,73]),(0,[466,186,295,73])] (by decide +kernel) (by decide +kernel) ⟨s56,s57,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s59 : search 3 0 [121,186,295,448] = false := 
  checkedNode 2 0 [121,186,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s58 : search 4 0 [186,56,295,448,73] = false := 
  checkedNode 3 0 [186,56,295,448,73] [(0,[186,295,448,73]),(0,[121,186,295,448])] (by decide +kernel) (by decide +kernel) ⟨s56,s59,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s61 : search 3 0 [506,466,295,73] = false := 
  checkedNode 2 0 [506,466,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s63 : search 2 0 [105,295,466] = false := 
  checkedNode 1 0 [105,295,466] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s62 : search 3 0 [32,295,466,73] = false := 
  checkedNode 2 0 [32,295,466,73] [(0,[498,295,73]),(0,[105,295,466])] (by decide +kernel) (by decide +kernel) ⟨s29,s63,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s64 : search 3 0 [121,73,466,295] = false := 
  checkedNode 2 0 [121,73,466,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s60 : search 4 1 [466,295,56,73] = false := 
  checkedNode 3 1 [466,295,56,73] [(0,[506,466,295,73]),(0,[32,295,466,73]),(0,[121,73,466,295])] (by decide +kernel) (by decide +kernel) ⟨s61,s62,s64,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s66 : search 3 0 [466,295,56,73] = false := 
  checkedNode 2 0 [466,295,56,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s67 : search 3 0 [186,466,295,73] = false := 
  checkedNode 2 0 [186,466,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s65 : search 4 0 [466,146,295,56,73] = false := 
  checkedNode 3 0 [466,146,295,56,73] [(0,[466,295,56,73]),(0,[186,466,295,73])] (by decide +kernel) (by decide +kernel) ⟨s66,s67,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s69 : search 3 0 [504,466,295,73] = false := 
  checkedNode 2 0 [504,466,295,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s70 : search 3 0 [121,466,448,295] = false := 
  checkedNode 2 0 [121,466,448,295] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s68 : search 4 0 [466,448,295,56,73] = false := 
  checkedNode 3 0 [466,448,295,56,73] [(0,[466,295,56,73]),(0,[506,448,295,73]),(0,[504,466,295,73]),(0,[121,466,448,295])] (by decide +kernel) (by decide +kernel) ⟨s66,s38,s69,s70,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s72 : search 3 0 [121,219,295,448] = false := 
  checkedNode 2 0 [121,219,295,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s71 : search 4 0 [219,73,295,56,448] = false := 
  checkedNode 3 0 [219,73,295,56,448] [(0,[251,73,295,448]),(0,[121,219,295,448])] (by decide +kernel) (by decide +kernel) ⟨s46,s72,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s26 : search 5 1 [295,56,448,73,146] = false := 
  checkedNode 4 1 [295,56,448,73,146] [(0,[32,295,448,73,146]),(0,[2,295,56,448,73]),(0,[504,448,295,73,146]),(1,[121,295,448,146]),(0,[121,73,295,448,146]),(0,[121,56,295,448,146]),(1,[186,295,448,73]),(0,[186,146,295,448,73]),(0,[186,56,295,448,73]),(1,[466,295,56,73]),(0,[466,146,295,56,73]),(0,[466,448,295,56,73]),(0,[219,73,295,56,448])] (by decide +kernel) (by decide +kernel) ⟨s27,s35,s37,s40,s44,s49,s51,s55,s58,s60,s65,s68,s71,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s74 : search 4 0 [295,56,448,73,146] = false := 
  checkedNode 3 0 [295,56,448,73,146] [(0,[121,295,448,146]),(0,[186,295,448,73]),(0,[466,295,56,73])] (by decide +kernel) (by decide +kernel) ⟨s45,s56,s66,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s76 : search 3 0 [295,121,448,146] = false := 
  checkedNode 2 0 [295,121,448,146] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s75 : search 4 0 [121,295,292,448,146] = false := 
  checkedNode 3 0 [121,295,292,448,146] [(0,[295,121,448,146])] (by decide +kernel) (by decide +kernel) ⟨s76,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s78 : search 3 0 [295,186,448,73] = false := 
  checkedNode 2 0 [295,186,448,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s77 : search 4 0 [186,295,292,448,73] = false := 
  checkedNode 3 0 [186,295,292,448,73] [(0,[295,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s78,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s80 : search 3 0 [295,466,56,73] = false := 
  checkedNode 2 0 [295,466,56,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s81 : search 3 0 [32,466,295,73] = false := 
  checkedNode 2 0 [32,466,295,73] [(0,[498,295,73]),(0,[105,466,295])] (by decide +kernel) (by decide +kernel) ⟨s29,s34,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s79 : search 4 0 [466,295,292,56,73] = false := 
  checkedNode 3 0 [466,295,292,56,73] [(0,[295,466,56,73]),(0,[32,466,295,73])] (by decide +kernel) (by decide +kernel) ⟨s80,s81,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s73 : search 5 0 [295,292,56,448,73,146] = false := 
  checkedNode 4 0 [295,292,56,448,73,146] [(0,[295,56,448,73,146]),(0,[32,295,448,73,146]),(0,[121,295,292,448,146]),(0,[186,295,292,448,73]),(0,[466,295,292,56,73])] (by decide +kernel) (by decide +kernel) ⟨s74,s27,s75,s77,s79,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s84 : search 3 0 [2,121,295,448] = false := 
  checkedNode 2 0 [2,121,295,448] [(0,[123,295,448]),(0,[450,121,295])] (by decide +kernel) (by decide +kernel) ⟨s6,s20,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s83 : search 4 0 [121,295,7,448,146] = false := 
  checkedNode 3 0 [121,295,7,448,146] [(0,[295,121,448,146]),(0,[2,121,295,448])] (by decide +kernel) (by decide +kernel) ⟨s76,s84,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s85 : search 4 0 [186,295,7,448,73] = false := 
  checkedNode 3 0 [186,295,7,448,73] [(0,[295,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s78,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s86 : search 4 0 [466,295,7,56,73] = false := 
  checkedNode 3 0 [466,295,7,56,73] [(0,[295,466,56,73])] (by decide +kernel) (by decide +kernel) ⟨s80,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s82 : search 5 0 [295,7,56,448,73,146] = false := 
  checkedNode 4 0 [295,7,56,448,73,146] [(0,[295,56,448,73,146]),(0,[2,295,56,448,73]),(0,[121,295,7,448,146]),(0,[186,295,7,448,73]),(0,[466,295,7,56,73])] (by decide +kernel) (by decide +kernel) ⟨s74,s35,s83,s85,s86,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s89 : search 3 0 [295,506,448,73] = false := 
  checkedNode 2 0 [295,506,448,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s88 : search 4 0 [506,448,7,73,292] = false := 
  checkedNode 3 0 [506,448,7,73,292] [(0,[295,506,448,73])] (by decide +kernel) (by decide +kernel) ⟨s89,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s91 : search 3 0 [466,288,7,73] = false := 
  checkedNode 2 0 [466,288,7,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s90 : search 4 0 [288,448,7,73,146] = false := 
  checkedNode 3 0 [288,448,7,73,146] [(0,[466,288,7,73])] (by decide +kernel) (by decide +kernel) ⟨s91,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s93 : search 3 0 [288,466,7,73] = false := 
  checkedNode 2 0 [288,466,7,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s94 : search 3 0 [295,466,504,73] = false := 
  checkedNode 2 0 [295,466,504,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s92 : search 4 0 [466,504,7,73,292] = false := 
  checkedNode 3 0 [466,504,7,73,292] [(0,[288,466,7,73]),(0,[295,466,504,73])] (by decide +kernel) (by decide +kernel) ⟨s93,s94,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s96 : search 3 0 [506,295,448,73] = false := 
  checkedNode 2 0 [506,295,448,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s97 : search 3 0 [466,295,504,73] = false := 
  checkedNode 2 0 [466,295,504,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s95 : search 4 0 [295,504,448,73,146] = false := 
  checkedNode 3 0 [295,504,448,73,146] [(0,[506,295,448,73]),(0,[466,295,504,73])] (by decide +kernel) (by decide +kernel) ⟨s96,s97,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s87 : search 5 0 [504,448,7,73,146,292] = false := 
  checkedNode 4 0 [504,448,7,73,146,292] [(0,[506,448,7,73,292]),(0,[288,448,7,73,146]),(0,[466,504,7,73,292]),(0,[295,504,448,73,146])] (by decide +kernel) (by decide +kernel) ⟨s88,s90,s92,s95,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s100 : search 3 0 [3,121,448,292] = false := 
  checkedNode 2 0 [3,121,448,292] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s101 : search 3 0 [295,251,121,448] = false := 
  checkedNode 2 0 [295,251,121,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s99 : search 4 0 [251,121,7,448,292] = false := 
  checkedNode 3 0 [251,121,7,448,292] [(0,[3,121,448,292]),(0,[295,251,121,448])] (by decide +kernel) (by decide +kernel) ⟨s100,s101,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s103 : search 3 0 [450,7,121,292] = false := 
  checkedNode 2 0 [450,7,121,292] [(0,[295,450,121])] (by decide +kernel) (by decide +kernel) ⟨s23,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s104 : search 3 0 [295,2,121,448] = false := 
  checkedNode 2 0 [295,2,121,448] [(0,[123,295,448]),(0,[450,295,121])] (by decide +kernel) (by decide +kernel) ⟨s6,s25,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s102 : search 4 0 [2,7,121,448,292] = false := 
  checkedNode 3 0 [2,7,121,448,292] [(0,[123,7,448,292]),(0,[450,7,121,292]),(0,[295,2,121,448])] (by decide +kernel) (by decide +kernel) ⟨s3,s103,s104,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s106 : search 3 0 [466,448,295,121] = false := 
  checkedNode 2 0 [466,448,295,121] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s105 : search 4 1 [295,121,448,146] = false := 
  checkedNode 3 1 [295,121,448,146] [(0,[2,295,121,448]),(0,[251,121,295,448]),(0,[466,448,295,121])] (by decide +kernel) (by decide +kernel) ⟨s42,s41,s106,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s107 : search 4 0 [295,292,121,448,146] = false := 
  checkedNode 3 0 [295,292,121,448,146] [(0,[295,121,448,146])] (by decide +kernel) (by decide +kernel) ⟨s76,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s108 : search 4 0 [295,7,121,448,146] = false := 
  checkedNode 3 0 [295,7,121,448,146] [(0,[295,121,448,146]),(0,[2,295,121,448])] (by decide +kernel) (by decide +kernel) ⟨s76,s42,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s110 : search 3 0 [295,466,448,121] = false := 
  checkedNode 2 0 [295,466,448,121] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s109 : search 4 0 [466,448,121,7,292] = false := 
  checkedNode 3 0 [466,448,121,7,292] [(0,[295,466,448,121])] (by decide +kernel) (by decide +kernel) ⟨s110,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s98 : search 5 1 [121,7,448,146,292] = false := 
  checkedNode 4 1 [121,7,448,146,292] [(0,[251,121,7,448,292]),(0,[2,7,121,448,292]),(1,[295,121,448,146]),(0,[295,292,121,448,146]),(0,[295,7,121,448,146]),(0,[466,448,121,7,292])] (by decide +kernel) (by decide +kernel) ⟨s99,s102,s105,s107,s108,s109,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s112 : search 4 0 [121,7,448,146,292] = false := 
  checkedNode 3 0 [121,7,448,146,292] [(0,[295,121,448,146])] (by decide +kernel) (by decide +kernel) ⟨s76,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s114 : search 3 0 [295,251,73,448] = false := 
  checkedNode 2 0 [295,251,73,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s113 : search 4 0 [251,73,7,448,292] = false := 
  checkedNode 3 0 [251,73,7,448,292] [(0,[295,251,73,448])] (by decide +kernel) (by decide +kernel) ⟨s114,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s116 : search 3 0 [295,219,121,448] = false := 
  checkedNode 2 0 [295,219,121,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s115 : search 4 0 [219,121,7,448,292] = false := 
  checkedNode 3 0 [219,121,7,448,292] [(0,[3,121,448,292]),(0,[295,219,121,448])] (by decide +kernel) (by decide +kernel) ⟨s100,s116,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s118 : search 3 0 [251,295,73,448] = false := 
  checkedNode 2 0 [251,295,73,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s119 : search 3 0 [219,295,121,448] = false := 
  checkedNode 2 0 [219,295,121,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s120 : search 3 0 [466,295,121,73] = false := 
  checkedNode 2 0 [466,295,121,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s117 : search 4 0 [295,121,73,448,146] = false := 
  checkedNode 3 0 [295,121,73,448,146] [(0,[121,295,448,146]),(0,[251,295,73,448]),(0,[219,295,121,448]),(0,[466,295,121,73])] (by decide +kernel) (by decide +kernel) ⟨s45,s118,s119,s120,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s122 : search 3 0 [295,466,121,73] = false := 
  checkedNode 2 0 [295,466,121,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s121 : search 4 0 [466,121,73,7,292] = false := 
  checkedNode 3 0 [466,121,73,7,292] [(0,[295,466,121,73])] (by decide +kernel) (by decide +kernel) ⟨s122,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s111 : search 5 0 [121,73,7,448,146,292] = false := 
  checkedNode 4 0 [121,73,7,448,146,292] [(0,[121,7,448,146,292]),(0,[251,73,7,448,292]),(0,[219,121,7,448,292]),(0,[295,121,73,448,146]),(0,[466,121,73,7,292])] (by decide +kernel) (by decide +kernel) ⟨s112,s113,s115,s117,s121,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s125 : search 3 0 [295,186,121,448] = false := 
  checkedNode 2 0 [295,186,121,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s124 : search 4 0 [186,121,7,448,292] = false := 
  checkedNode 3 0 [186,121,7,448,292] [(0,[295,186,121,448])] (by decide +kernel) (by decide +kernel) ⟨s125,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s127 : search 3 0 [186,295,121,448] = false := 
  checkedNode 2 0 [186,295,121,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s126 : search 4 0 [295,121,56,448,146] = false := 
  checkedNode 3 0 [295,121,56,448,146] [(0,[121,295,448,146]),(0,[186,295,121,448])] (by decide +kernel) (by decide +kernel) ⟨s45,s127,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s123 : search 5 0 [121,56,7,448,146,292] = false := 
  checkedNode 4 0 [121,56,7,448,146,292] [(0,[121,7,448,146,292]),(0,[186,121,7,448,292]),(0,[295,121,56,448,146])] (by decide +kernel) (by decide +kernel) ⟨s112,s124,s126,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s129 : search 4 1 [295,186,448,73] = false := 
  checkedNode 3 1 [295,186,448,73] [(0,[34,295,448,73]),(0,[506,448,295,73]),(0,[251,73,295,448])] (by decide +kernel) (by decide +kernel) ⟨s52,s38,s46,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s130 : search 4 0 [295,292,186,448,73] = false := 
  checkedNode 3 0 [295,292,186,448,73] [(0,[295,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s78,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s131 : search 4 0 [295,7,186,448,73] = false := 
  checkedNode 3 0 [295,7,186,448,73] [(0,[295,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s78,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s128 : search 5 1 [186,7,448,73,292] = false := 
  checkedNode 4 1 [186,7,448,73,292] [(0,[506,448,7,73,292]),(0,[251,73,7,448,292]),(1,[295,186,448,73]),(0,[295,292,186,448,73]),(0,[295,7,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s88,s113,s129,s130,s131,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s133 : search 4 0 [186,7,448,73,292] = false := 
  checkedNode 3 0 [186,7,448,73,292] [(0,[295,186,448,73])] (by decide +kernel) (by decide +kernel) ⟨s78,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s135 : search 3 0 [295,466,186,73] = false := 
  checkedNode 2 0 [295,466,186,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s134 : search 4 0 [466,186,7,73,292] = false := 
  checkedNode 3 0 [466,186,7,73,292] [(0,[295,466,186,73])] (by decide +kernel) (by decide +kernel) ⟨s135,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s137 : search 3 0 [466,295,186,73] = false := 
  checkedNode 2 0 [466,295,186,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s136 : search 4 0 [295,186,146,448,73] = false := 
  checkedNode 3 0 [295,186,146,448,73] [(0,[186,295,448,73]),(0,[466,295,186,73])] (by decide +kernel) (by decide +kernel) ⟨s56,s137,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s132 : search 5 0 [186,146,7,448,73,292] = false := 
  checkedNode 4 0 [186,146,7,448,73,292] [(0,[186,7,448,73,292]),(0,[466,186,7,73,292]),(0,[295,186,146,448,73])] (by decide +kernel) (by decide +kernel) ⟨s133,s134,s136,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s140 : search 3 0 [295,121,186,448] = false := 
  checkedNode 2 0 [295,121,186,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s139 : search 4 0 [121,186,7,448,292] = false := 
  checkedNode 3 0 [121,186,7,448,292] [(0,[295,121,186,448])] (by decide +kernel) (by decide +kernel) ⟨s140,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s142 : search 3 0 [121,295,186,448] = false := 
  checkedNode 2 0 [121,295,186,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s141 : search 4 0 [295,186,56,448,73] = false := 
  checkedNode 3 0 [295,186,56,448,73] [(0,[186,295,448,73]),(0,[121,295,186,448])] (by decide +kernel) (by decide +kernel) ⟨s56,s142,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s138 : search 5 0 [186,56,7,448,73,292] = false := 
  checkedNode 4 0 [186,56,7,448,73,292] [(0,[186,7,448,73,292]),(0,[121,186,7,448,292]),(0,[295,186,56,448,73])] (by decide +kernel) (by decide +kernel) ⟨s133,s139,s141,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s146 : search 2 0 [295,498,73] = false := 
  checkedNode 1 0 [295,498,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s145 : search 3 0 [498,292,7,73] = false := 
  checkedNode 2 0 [498,292,7,73] [(0,[295,498,73])] (by decide +kernel) (by decide +kernel) ⟨s146,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s147 : search 3 0 [295,480,73,146] = false := 
  checkedNode 2 0 [295,480,73,146] [(0,[498,295,73])] (by decide +kernel) (by decide +kernel) ⟨s29,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s144 : search 4 0 [480,292,7,73,146] = false := 
  checkedNode 3 0 [480,292,7,73,146] [(0,[498,292,7,73]),(0,[295,480,73,146])] (by decide +kernel) (by decide +kernel) ⟨s145,s147,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s150 : search 2 0 [466,295,105] = false := 
  checkedNode 1 0 [466,295,105] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s149 : search 3 0 [295,105,448,146] = false := 
  checkedNode 2 0 [295,105,448,146] [(0,[466,295,105])] (by decide +kernel) (by decide +kernel) ⟨s150,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s152 : search 2 0 [295,466,105] = false := 
  checkedNode 1 0 [295,466,105] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s151 : search 3 0 [466,105,292,7] = false := 
  checkedNode 2 0 [466,105,292,7] [(0,[295,466,105])] (by decide +kernel) (by decide +kernel) ⟨s152,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s148 : search 4 0 [105,292,7,448,146] = false := 
  checkedNode 3 0 [105,292,7,448,146] [(0,[295,105,448,146]),(0,[466,105,292,7])] (by decide +kernel) (by decide +kernel) ⟨s149,s151,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s154 : search 3 0 [295,178,448,73] = false := 
  checkedNode 2 0 [295,178,448,73] [(0,[498,295,73])] (by decide +kernel) (by decide +kernel) ⟨s29,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s153 : search 4 0 [178,292,7,448,73] = false := 
  checkedNode 3 0 [178,292,7,448,73] [(0,[498,292,7,73]),(0,[295,178,448,73])] (by decide +kernel) (by decide +kernel) ⟨s145,s154,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s156 : search 3 0 [466,295,32,73] = false := 
  checkedNode 2 0 [466,295,32,73] [(0,[498,295,73]),(0,[105,466,295])] (by decide +kernel) (by decide +kernel) ⟨s29,s34,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s155 : search 4 0 [295,32,448,73,146] = false := 
  checkedNode 3 0 [295,32,448,73,146] [(0,[480,295,73,146]),(0,[105,295,448,146]),(0,[178,295,448,73]),(0,[466,295,32,73])] (by decide +kernel) (by decide +kernel) ⟨s28,s30,s32,s156,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s159 : search 2 0 [295,105,466] = false := 
  checkedNode 1 0 [295,105,466] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s158 : search 3 0 [105,466,292,7] = false := 
  checkedNode 2 0 [105,466,292,7] [(0,[295,105,466])] (by decide +kernel) (by decide +kernel) ⟨s159,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s160 : search 3 0 [295,466,32,73] = false := 
  checkedNode 2 0 [295,466,32,73] [(0,[498,295,73]),(0,[105,295,466])] (by decide +kernel) (by decide +kernel) ⟨s29,s63,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s157 : search 4 0 [466,32,292,7,73] = false := 
  checkedNode 3 0 [466,32,292,7,73] [(0,[498,292,7,73]),(0,[105,466,292,7]),(0,[295,466,32,73])] (by decide +kernel) (by decide +kernel) ⟨s145,s158,s160,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s143 : search 5 0 [32,292,7,448,73,146] = false := 
  checkedNode 4 0 [32,292,7,448,73,146] [(0,[480,292,7,73,146]),(0,[105,292,7,448,146]),(0,[178,292,7,448,73]),(0,[295,32,448,73,146]),(0,[466,32,292,7,73])] (by decide +kernel) (by decide +kernel) ⟨s144,s148,s153,s155,s157,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s163 : search 3 0 [295,506,466,73] = false := 
  checkedNode 2 0 [295,506,466,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s162 : search 4 0 [506,466,7,73,292] = false := 
  checkedNode 3 0 [506,466,7,73,292] [(0,[288,466,7,73]),(0,[295,506,466,73])] (by decide +kernel) (by decide +kernel) ⟨s93,s163,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s165 : search 3 0 [121,73,295,466] = false := 
  checkedNode 2 0 [121,73,295,466] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s164 : search 4 1 [295,466,56,73] = false := 
  checkedNode 3 1 [295,466,56,73] [(0,[32,295,466,73]),(0,[506,466,295,73]),(0,[121,73,295,466])] (by decide +kernel) (by decide +kernel) ⟨s62,s61,s165,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s166 : search 4 0 [295,292,466,56,73] = false := 
  checkedNode 3 0 [295,292,466,56,73] [(0,[295,466,56,73]),(0,[32,295,466,73])] (by decide +kernel) (by decide +kernel) ⟨s80,s62,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s167 : search 4 0 [295,7,466,56,73] = false := 
  checkedNode 3 0 [295,7,466,56,73] [(0,[295,466,56,73])] (by decide +kernel) (by decide +kernel) ⟨s80,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s169 : search 3 0 [295,121,73,466] = false := 
  checkedNode 2 0 [295,121,73,466] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s168 : search 4 0 [121,73,466,7,292] = false := 
  checkedNode 3 0 [121,73,466,7,292] [(0,[295,121,73,466])] (by decide +kernel) (by decide +kernel) ⟨s169,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s171 : search 3 0 [105,292,466,7] = false := 
  checkedNode 2 0 [105,292,466,7] [(0,[295,105,466])] (by decide +kernel) (by decide +kernel) ⟨s159,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s172 : search 3 0 [295,32,466,73] = false := 
  checkedNode 2 0 [295,32,466,73] [(0,[498,295,73]),(0,[105,295,466])] (by decide +kernel) (by decide +kernel) ⟨s29,s63,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s170 : search 4 0 [32,292,466,7,73] = false := 
  checkedNode 3 0 [32,292,466,7,73] [(0,[498,292,7,73]),(0,[105,292,466,7]),(0,[295,32,466,73])] (by decide +kernel) (by decide +kernel) ⟨s145,s171,s172,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s161 : search 5 1 [466,7,56,73,292] = false := 
  checkedNode 4 1 [466,7,56,73,292] [(0,[506,466,7,73,292]),(1,[295,466,56,73]),(0,[295,292,466,56,73]),(0,[295,7,466,56,73]),(0,[121,73,466,7,292]),(0,[32,292,466,7,73])] (by decide +kernel) (by decide +kernel) ⟨s162,s164,s166,s167,s168,s170,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s174 : search 4 0 [466,7,56,73,292] = false := 
  checkedNode 3 0 [466,7,56,73,292] [(0,[295,466,56,73])] (by decide +kernel) (by decide +kernel) ⟨s80,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s176 : search 3 0 [295,186,466,73] = false := 
  checkedNode 2 0 [295,186,466,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s175 : search 4 0 [186,466,7,73,292] = false := 
  checkedNode 3 0 [186,466,7,73,292] [(0,[295,186,466,73])] (by decide +kernel) (by decide +kernel) ⟨s176,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s178 : search 3 0 [186,295,466,73] = false := 
  checkedNode 2 0 [186,295,466,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s177 : search 4 0 [295,466,146,56,73] = false := 
  checkedNode 3 0 [295,466,146,56,73] [(0,[466,295,56,73]),(0,[186,295,466,73])] (by decide +kernel) (by decide +kernel) ⟨s66,s178,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s173 : search 5 0 [466,146,7,56,73,292] = false := 
  checkedNode 4 0 [466,146,7,56,73,292] [(0,[466,7,56,73,292]),(0,[186,466,7,73,292]),(0,[295,466,146,56,73])] (by decide +kernel) (by decide +kernel) ⟨s174,s175,s177,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s181 : search 3 0 [295,504,466,73] = false := 
  checkedNode 2 0 [295,504,466,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s180 : search 4 0 [504,466,7,73,292] = false := 
  checkedNode 3 0 [504,466,7,73,292] [(0,[288,466,7,73]),(0,[295,504,466,73])] (by decide +kernel) (by decide +kernel) ⟨s93,s181,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s183 : search 3 0 [504,295,466,73] = false := 
  checkedNode 2 0 [504,295,466,73] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s184 : search 3 0 [121,295,466,448] = false := 
  checkedNode 2 0 [121,295,466,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s182 : search 4 0 [295,466,448,56,73] = false := 
  checkedNode 3 0 [295,466,448,56,73] [(0,[466,295,56,73]),(0,[506,295,448,73]),(0,[504,295,466,73]),(0,[121,295,466,448])] (by decide +kernel) (by decide +kernel) ⟨s66,s96,s183,s184,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s186 : search 3 0 [295,121,466,448] = false := 
  checkedNode 2 0 [295,121,466,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s185 : search 4 0 [121,466,448,7,292] = false := 
  checkedNode 3 0 [121,466,448,7,292] [(0,[295,121,466,448])] (by decide +kernel) (by decide +kernel) ⟨s186,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s179 : search 5 0 [466,448,7,56,73,292] = false := 
  checkedNode 4 0 [466,448,7,56,73,292] [(0,[466,7,56,73,292]),(0,[506,448,7,73,292]),(0,[504,466,7,73,292]),(0,[295,466,448,56,73]),(0,[121,466,448,7,292])] (by decide +kernel) (by decide +kernel) ⟨s174,s88,s180,s182,s185,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s189 : search 3 0 [121,3,448,292] = false := 
  checkedNode 2 0 [121,3,448,292] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s188 : search 4 0 [3,73,56,448,292] = false := 
  checkedNode 3 0 [3,73,56,448,292] [(0,[121,3,448,292])] (by decide +kernel) (by decide +kernel) ⟨s189,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s191 : search 3 0 [295,121,219,448] = false := 
  checkedNode 2 0 [295,121,219,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s190 : search 4 0 [121,219,7,448,292] = false := 
  checkedNode 3 0 [121,219,7,448,292] [(0,[3,121,448,292]),(0,[295,121,219,448])] (by decide +kernel) (by decide +kernel) ⟨s100,s191,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s193 : search 3 0 [121,295,219,448] = false := 
  checkedNode 2 0 [121,295,219,448] [] (by decide +kernel) (by decide +kernel) True.intro
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s192 : search 4 0 [295,219,73,56,448] = false := 
  checkedNode 3 0 [295,219,73,56,448] [(0,[251,295,73,448]),(0,[121,295,219,448])] (by decide +kernel) (by decide +kernel) ⟨s118,s193,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s187 : search 5 0 [219,73,7,56,448,292] = false := 
  checkedNode 4 0 [219,73,7,56,448,292] [(0,[3,73,56,448,292]),(0,[251,73,7,448,292]),(0,[121,219,7,448,292]),(0,[295,219,73,56,448])] (by decide +kernel) (by decide +kernel) ⟨s188,s113,s190,s192,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem s0 : search 6 1 [7,56,448,73,146,292] = false := 
  checkedNode 5 1 [7,56,448,73,146,292] [(0,[2,7,56,448,73,292]),(1,[295,56,448,73,146]),(0,[295,292,56,448,73,146]),(0,[295,7,56,448,73,146]),(0,[504,448,7,73,146,292]),(1,[121,7,448,146,292]),(0,[121,73,7,448,146,292]),(0,[121,56,7,448,146,292]),(1,[186,7,448,73,292]),(0,[186,146,7,448,73,292]),(0,[186,56,7,448,73,292]),(0,[32,292,7,448,73,146]),(1,[466,7,56,73,292]),(0,[466,146,7,56,73,292]),(0,[466,448,7,56,73,292]),(0,[219,73,7,56,448,292])] (by decide +kernel) (by decide +kernel) ⟨s1,s26,s73,s82,s87,s98,s111,s123,s128,s132,s138,s143,s161,s173,s179,s187,True.intro⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem checked : search 6 1 [7,56,448,73,146,292] = false := s0
-- END-CERTIFICATE

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem no_live {i r : Nat} (hi : i ≤ 6) (hr : r ≤ 1) :
    ¬Live (([7,56,448,73,146,292] : List Sig) : Multiset Sig) i r {355} := by
  intro run
  have accept (n b : Nat) (xs : List Sig) (h : (↑xs : Multiset Sig) = {355}) :
      search n b xs = true := by
    have eq : xs = [355] := Multiset.coe_eq_singleton.mp h
    subst xs
    have vi : viable [355] = true := by decide +kernel
    cases n <;> simp [search] <;> exact vi
  have yes := rewind run (6-i) (1-r) (accept (6-i) (1-r)) _ rfl
  rw [Nat.sub_add_cancel hi,Nat.sub_add_cancel hr,checked] at yes
  contradiction

end SideCore72532

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace SideCore72532Physical
open SideCore72532

abbrev V := Fin 6 → Bool
abbrev W := V → Bool
abbrev target (r c : Fin 3) := (355 : Nat).testBit (3*r.val+c.val)
def input (r c : Fin 3) : V := fun i => decide (i.val = r.val ∨ i.val = 3+c.val)
theorem input_eq : ∀ r c, List.ofFn (input r c) = oneEach r c := by decide +kernel

def row (p : Fin 9) := (⟨p.val/3, by have := p.isLt; omega⟩ : Fin 3)
def col (p : Fin 9) := (⟨p.val % 3, by omega⟩ : Fin 3)
def bits (f : Fin 9 → Bool) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)
def observe (f : W) : Sig := bits fun p => f (input (row p) (col p))
theorem bit_at (f : Fin 9 → Bool) (p : Fin 9) : (bits f).getLsbD p.val = f p := by
  simp only [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left p.isLt,Option.getD_some]

theorem obs_bin (a d : W) (o : Bool) :
    observe (fun x => if o then a x || d x else a x && d x) = op o (observe a) (observe d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let p : Fin 9 := ⟨j,hj⟩
  cases o <;> simp only [op,ite_true,ite_false,Bool.false_eq_true,BitVec.getLsbD_or,
    BitVec.getLsbD_and,observe,show j=p.val from rfl,bit_at]

theorem obs_goal (C : Circuit) (rep : Represents target C) :
    observe (fun x => C.eval (List.ofFn x)) = 355 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let p : Fin 9 := ⟨j,hj⟩
  change (bits _).getLsbD p.val = _
  rw [bit_at]
  change C.eval (List.ofFn (input (row p) (col p))) = _
  rw [input_eq,rep]
  exact (by decide +kernel : ∀ p : Fin 9, target (row p) (col p) = (355 : Sig).getLsbD p.val) p

abbrev initial : Multiset Sig := (([7,56,448,73,146,292] : List Sig) : Multiset Sig)

theorem obs_initial : ((Finset.univ : Finset (Fin 6)).val.map (fun i => fun x : V => x i)).map observe =
    initial := by
  rw [Multiset.map_map]
  decide +kernel

private theorem monoGate (g : Gate) (hg : g.op = .and ∨ g.op = .or)
    (s t : ℕ → Bool) (h : ∀ i, s i = true → t i = true) :
    g.op.eval (g.inputs.map s) = true → g.op.eval (g.inputs.map t) = true := by
  rcases hg with eq|eq <;> rw [eq]
  · simp only [GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id]
    intro hh i hi
    exact h i (hh i hi)
  · simp only [GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id]
    rintro ⟨i,hi,one⟩
    exact ⟨i,hi,h i one⟩

private theorem actMono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (s t : List Bool) (hl : s.length = t.length)
    (ordered : ∀ i, s.getD i false = true → t.getD i false = true) :
    ∀ i, (Circuit.wires ⟨gs,0⟩ s).getD i false = true →
      (Circuit.wires ⟨gs,0⟩ t).getD i false = true := by
  induction gs generalizing s t with
  | nil => exact ordered
  | cons g gs ih =>
    let ev (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
    have evalGuard := monoGate g (hgs g (by simp)) _ _ ordered
    apply ih (fun z hz => hgs z (by simp [hz])) (s++[ev s]) (t++[ev t]) (by simp [hl])
    intro i
    by_cases now : i < s.length
    · rw [List.getD_append _ _ _ _ now, List.getD_append _ _ _ _ (hl ▸ now)]
      exact ordered i
    by_cases last : i = s.length
    · subst i
      simpa [List.getD_eq_getElem?_getD,hl,ev] using evalGuard
    · rw [List.getD_eq_default _ _ (by simp; omega : (s++[ev s]).length ≤ i)]
      simp

private theorem ess (C : Circuit) (hm : Monotone2 C) (rep : Represents target C) (i : Fin 6) :
    ∃ x : V, C.eval (List.ofFn (Function.update x i false)) ≠
      C.eval (List.ofFn (Function.update x i true)) := by
  have wit : ∀ i : Fin 6, ∃ (r c u v : Fin 3),
      target r c = true ∧ target u v = false ∧ input r c i = true ∧
      ∀ j, Function.update (input r c) i false j = true → input u v j = true := by decide +kernel
  obtain ⟨r,c,u,v,pos,neg,on,off⟩ := wit i
  let x := input r c
  have H : Function.update x i true = x := by rw [←show x i = true from on, Function.update_eq_self]
  refine ⟨x,?_⟩
  rw [H,show List.ofFn x = _ from input_eq r c,rep,pos]
  intro yes
  have ord (j : ℕ) : (List.ofFn (Function.update x i false)).getD j false = true →
      (List.ofFn (input u v)).getD j false = true := by
    by_cases lt : j < 6
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left lt,Option.getD_some,x] using off ⟨j,lt⟩
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_right lt,Option.getD_none,
        Bool.false_eq_true,imp_self]
  have hh := actMono C.gates (fun g hg => (hm g hg).1) _ _ (by simp) ord C.output yes
  change C.eval (List.ofFn (input u v)) = true at hh
  rw [input_eq,rep,neg] at hh
  contradiction

theorem toLive (C : Circuit) (hm : Monotone2 C) (rep : Represents target C) (hsize : C.size ≤ 6) :
    ∃ i ≤ 6, ∃ r ≤ 1, Live initial i r {355} := by
  classical
  let f : W := fun x => C.eval (List.ofFn x)
  have basis (g) (m : g ∈ C.gates) := hm g m
  have splitG (g) (m : g ∈ C.gates) : g.op = .and ∨ g.op = .or := (basis g m).1
  have no (g) (m : g ∈ C.gates) : g.op ≠ .not := by rcases splitG g m with h|h <;> simp [h]
  have inv : (C.gates.filter (fun g => decide (g.op = .not))).length ≤ 0 := by
    rw [List.filter_eq_nil_iff.mpr]
    · decide
    · simpa using no
  obtain ⟨b,hb,z,hz,reach⟩ := (retainedBase 6 (by decide) 6 0 f (by
    intro i
    obtain ⟨x,h⟩ := ess C hm rep i
    refine ⟨x,?_⟩
    convert h using 1 <;> congr!)).mp
    ⟨C,(fun g m => ⟨(splitG g m).elim Or.inl (fun h => Or.inr (Or.inl h)),(basis g m).2⟩),
      List.length_filter_le .. |>.trans hsize,inv,fun _ => rfl⟩
  have z0 : z=0 := by omega
  subst z
  let R := fun (i u r : ℕ) (s : Multiset W) => u = 0 → Live initial i r (s.map observe)
  have hh := reach R (by intro _; rw [obs_initial]; exact Live.base)
    (by intro i u r s a k prior absurd; omega)
    (by
      intro i j r s a d k l prior
      constructor <;> intro z
      all_goals
        have pre := prior z
        simp only [Multiset.map_add,Multiset.map_cons,Multiset.map_singleton,Multiset.insert_eq_cons] at pre ⊢
      · have step := Live.bin k l false pre
        have aeq : observe (fun x => a x && d x) = op false (observe a) (observe d) := obs_bin a d false
        rw [aeq]
        cases k <;> cases l <;> simpa [cost,keep] using step
      · have step := Live.bin k l true pre
        have aeq : observe (fun x => a x || d x) = op true (observe a) (observe d) := obs_bin a d true
        rw [aeq]
        cases k <;> cases l <;> simpa [cost,keep] using step)
  refine ⟨b,hb,b+1-6,by omega,?_⟩
  have fin := hh rfl
  change Live initial b (b+1-6) (({f} : Multiset W).map observe) at fin
  rw [Multiset.map_singleton,show observe f = 355 from obs_goal C rep] at fin
  exact fin

end SideCore72532Physical

namespace SideMatrix72532
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
theorem core_lower (C : Circuit) (hm : Monotone2 C)
    (rep : Represents SideMinor72532.core C) : 7 ≤ C.size := by
  by_contra! low
  obtain ⟨i,hi,r,hr,run⟩ := SideCore72532Physical.toLive C hm rep (by omega)
  exact SideCore72532.no_live hi hr run
end SideMatrix72532

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open DropInput59415 SideMinor72532
private abbrev M0 (i : Fin 5) (j : Fin 5) := (24618281 : Nat).testBit (5 * i.val + j.val)
private abbrev M1 (i : Fin 4) (j : Fin 5) := (769321 : Nat).testBit (5 * i.val + j.val)
private abbrev M2 (i : Fin 3) (j : Fin 5) := (24041 : Nat).testBit (5 * i.val + j.val)
private abbrev M3 (i : Fin 3) (j : Fin 4) := (2932 : Nat).testBit (4 * i.val + j.val)

theorem lower (C : Circuit) (hm : Monotone2 C) (rep : Represents M0 C) : 11 ≤ C.size := by
  have used0 := witnesses_force C hm 0
    (oneEach (0 : Fin 5) (3 : Fin 5)) (oneEach (4 : Fin 5) (3 : Fin 5)) (oneEach (1 : Fin 5) (0 : Fin 5))
    (by decide) (by decide +kernel)
    (rep 0 3) (rep 4 3) (rep 1 0) (by decide) (by decide)
  let refs0 : List Ref := [.const false, .wire 0, .wire 1, .wire 2, .wire 3, .wire 4, .wire 5, .wire 6, .wire 7, .wire 8]
  let rows0 : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  let cols0 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
  obtain ⟨C1,hm1,size1,rep1⟩ := submatrix M0 M1 rows0 cols0 refs0 0
    (by simp [refs0, Valid]) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (0, 0) (0, 1) (by decide) (by decide) C hm rep used0
  have used1 := witnesses_force C1 hm1 0
    (oneEach (0 : Fin 4) (3 : Fin 5)) (oneEach (3 : Fin 4) (3 : Fin 5)) (oneEach (1 : Fin 4) (0 : Fin 5))
    (by decide) (by decide +kernel)
    (rep1 0 3) (rep1 3 3) (rep1 1 0) (by decide) (by decide)
  let refs1 : List Ref := [.const false, .wire 0, .wire 1, .wire 2, .wire 3, .wire 4, .wire 5, .wire 6, .wire 7]
  let rows1 : Fin 3 → Fin 4 := ![1, 2, 3]
  let cols1 : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
  obtain ⟨C2,hm2,size2,rep2⟩ := submatrix M1 M2 rows1 cols1 refs1 0
    (by simp [refs1, Valid]) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (0, 0) (0, 1) (by decide) (by decide) C1 hm1 rep1 used1
  have used2 := witnesses_force C2 hm2 3
    (oneEach (0 : Fin 3) (0 : Fin 5)) (oneEach (0 : Fin 3) (1 : Fin 5)) (oneEach (0 : Fin 3) (3 : Fin 5))
    (by decide) (by decide +kernel)
    (rep2 0 0) (rep2 0 1) (rep2 0 3) (by decide) (by decide)
  let refs2 : List Ref := [.wire 0, .wire 1, .wire 2, .const false, .wire 3, .wire 4, .wire 5, .wire 6]
  let rows2 : Fin 3 → Fin 3 := ![0, 1, 2]
  let cols2 : Fin 4 → Fin 5 := ![1, 2, 3, 4]
  obtain ⟨C3,hm3,size3,rep3⟩ := submatrix M2 M3 rows2 cols2 refs2 3
    (by simp [refs2, Valid]) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (0, 2) (0, 0) (by decide) (by decide) C2 hm2 rep2 used2
  have used3 := witnesses_force C3 hm3 3
    (oneEach (1 : Fin 3) (0 : Fin 4)) (oneEach (1 : Fin 3) (3 : Fin 4)) (oneEach (0 : Fin 3) (2 : Fin 4))
    (by decide) (by decide +kernel)
    (rep3 1 0) (rep3 1 3) (rep3 0 2) (by decide) (by decide)
  let refs3 : List Ref := [.wire 1, .wire 2, .wire 0, .const false, .wire 3, .wire 5, .wire 4]
  let rows3 : Fin 3 → Fin 3 := ![2, 0, 1]
  let cols3 : Fin 3 → Fin 4 := ![1, 3, 2]
  obtain ⟨C4,hm4,size4,rep4⟩ := submatrix M3 SideMinor72532.core rows3 cols3 refs3 3
    (by simp [refs3, Valid]) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (0, 0) (0, 2) (by decide) (by decide) C3 hm3 rep3 used3
  have h := SideMatrix72532.core_lower C4 hm4 rep4
  omega

theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧
    C.size = 11 ∧ Represents M0 C := by
  let C : Circuit := ⟨[⟨.and, [4, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [5, 19]⟩], 20⟩
  refine ⟨C, ?_, ?_, by decide +kernel, ?_⟩
  · simp [Monotone2, C]
  · intro j hj i hi
    change j < 11 at hj
    interval_cases j <;> simp [NestedCover.gateAt, C] at hi ⊢ <;> omega
  · unfold Represents
    decide +kernel

end PEqualNP.Outside.L_meta_73478

theorem PEqualNP.Outside.L_meta_73478 :
¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618281 (5 * i.val + j.val)) C) := by
  rintro ⟨C,hm,_,bound,rep⟩
  have lo := PEqualNP.Outside.L_meta_73478.lower C hm rep
  omega
