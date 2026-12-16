import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max

set_option maxHeartbeats 4500000

private abbrev Vec9 := Fin 9 → ℚ
private abbrev Symb9 := Option (Fin 3) × Bool
private abbrev Lin9 := Vec9 →ₗ[ℚ] Vec9

private theorem noTen (v : Fin 10 → Vec9) (F : Fin 10 → Vec9 →ₗ[ℚ] ℚ)
    (diag : ∀ i, F i (v i) ≠ 0)
    (lower : ∀ i j, i < j → F j (v i) = 0) : False := by
  have li : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g he i hi
    by_contra hn
    let a := s.filter (fun t => g t ≠ 0)
    have hne : a.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    let j := a.max' hne
    obtain ⟨hj, hjg⟩ := Finset.mem_filter.mp (a.max'_mem hne)
    have e := congrArg (F j) he
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj] at e
    · rw [map_smul, smul_eq_mul] at e
      exact mul_ne_zero hjg (diag j) e
    · intro k hk hkj
      rw [map_smul]
      by_cases hg : g k = 0
      · rw [hg, zero_smul]
      · have hk' : k ∈ a := Finset.mem_filter.mpr ⟨hk, hg⟩
        have hlt : k < j := lt_of_le_of_ne (a.le_max' k hk') hkj
        rw [lower k j hlt, smul_zero]
  have hdim := li.fintype_card_le_finrank
  simp [Vec9] at hdim

private def walk9 (T : Bool → Symb9 → Lin9) (w : List Symb9) (b : Bool) : Lin9 :=
  match w with
  | [] => LinearMap.id
  | e :: tail => (walk9 T tail (!b)).comp (T b e)

private theorem walk_eq (T : Bool → Symb9 → Lin9) (w : List Symb9) (b : Bool) (x : Vec9) :
    (w.foldl (fun (z : Bool × Vec9) e => (!z.1, T z.1 e z.2)) (b,x)).2 =
      walk9 T w b x := by
  induction w generalizing b x with
  | nil => rfl
  | cons e t ih => exact ih (!b) (T b e x)

private theorem walk_phase (T : Bool → Symb9 → Lin9) (w : List Symb9) (b : Bool) (x : Vec9) :
    (w.foldl (fun (z : Bool × Vec9) e => (!z.1, T z.1 e z.2)) (b,x)).1 =
      if w.length % 2 = 0 then b else !b := by
  induction w generalizing b x with
  | nil => rfl
  | cons e t ih =>
    change (t.foldl _ (!b, T b e x)).1 = _
    rw [ih, List.length_cons]
    split <;> split <;> first | rfl | exact Bool.not_not b | omega

private theorem splice9 {α : Type} (w : List α) {i j : ℕ} (h : i ≤ j) :
    List.Sublist (w.take i ++ w.drop j) w := by
  have e := (List.take_sublist_take_left (l := w) h).append_right (w.drop j)
  rwa [List.take_append_drop] at e

private abbrev Sub9 := Submodule ℚ Vec9
private abbrev Test9 := Vec9 →ₗ[ℚ] ℚ

private theorem cut9 (A : Sub9) (x : Vec9) (f : Test9)
    (hx : x ∈ A) (hn : f x ≠ 0) :
    Module.finrank ℚ (A ⊓ LinearMap.ker f : Sub9) < Module.finrank ℚ A := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left (fun le => hn (LinearMap.mem_ker.mp (le hx).2))

private theorem ladder9 (n : ℕ) (u : ℕ → Vec9) (g : ℕ → Test9) (A : Sub9)
    (mem : ∀ i < n, u i ∈ A)
    (diag : ∀ i < n, g i (u i) ≠ 0)
    (lower : ∀ i < n, ∀ j < i, g i (u j) = 0) :
    n ≤ Module.finrank ℚ A ∧
    ∀ z ∈ A, z ≠ 0 → (∀ i < n, g i z = 0) → n < Module.finrank ℚ A := by
  induction n generalizing A with
  | zero =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro z hz hn _
    have lt : (⊥ : Sub9) < A :=
      lt_of_le_not_ge bot_le (fun h => hn (by simpa using h hz))
    simpa using Submodule.finrank_lt_finrank_of_lt lt
  | succ n ih =>
    let B : Sub9 := A ⊓ LinearMap.ker (g n)
    have lt : Module.finrank ℚ B < Module.finrank ℚ A :=
      cut9 A (u n) (g n) (mem n (by omega)) (diag n (by omega))
    have step := ih B (fun i hi => ⟨mem i (by omega),
        LinearMap.mem_ker.mpr (lower n (by omega) i hi)⟩)
      (fun i hi => diag i (by omega)) (fun i hi => lower i (by omega))
    refine ⟨lt_of_le_of_lt step.1 lt, ?_⟩
    intro z hz hn he
    have e := step.2 z ⟨hz, LinearMap.mem_ker.mpr (he n (by omega))⟩ hn
      (fun i hi => he i (by omega))
    omega

private theorem limit9 (C : Fin 3 → Test9) (a : Option (Fin 3)) (A : Sub9)
    (kill : ∀ i, a ≠ some i → A ≤ LinearMap.ker (C i))
    (pure : ∀ i, ∃ y, ∀ j, C j y ≠ 0 ↔ j = i) :
    Module.finrank ℚ A ≤ 7 ∧ (a = none → Module.finrank ℚ A ≤ 6) := by
  have choose : ∀ v : Option (Fin 3), ∃ i j k : Fin 3, v ≠ some i ∧ v ≠ some j ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨i,j,k,hi,hj,hij,hik,hjk⟩ := choose a
  obtain ⟨x,hx⟩ := pure i
  obtain ⟨y,hy⟩ := pure j
  obtain ⟨z,hz⟩ := pure k
  let B : Sub9 := ⊤ ⊓ LinearMap.ker (C i)
  let D : Sub9 := B ⊓ LinearMap.ker (C j)
  have fB : Module.finrank ℚ B < 9 := by
    have e := cut9 ⊤ x (C i) Submodule.mem_top ((hx i).mpr rfl)
    simpa [Vec9] using e
  have fD : Module.finrank ℚ D < Module.finrank ℚ B :=
    cut9 B y (C j) ⟨Submodule.mem_top, LinearMap.mem_ker.mpr
      (not_ne_iff.mp (fun h => hij ((hy i).mp h)))⟩ ((hy j).mpr rfl)
  have sub : A ≤ D := le_inf (le_inf le_top (kill i hi)) (kill j hj)
  have fA := Submodule.finrank_mono sub
  refine ⟨by omega, ?_⟩
  intro ha
  have hzD : z ∈ D := ⟨⟨Submodule.mem_top, LinearMap.mem_ker.mpr
    (not_ne_iff.mp (fun h => hik ((hz i).mp h)))⟩,
    LinearMap.mem_ker.mpr (not_ne_iff.mp (fun h => hjk ((hz j).mp h)))⟩
  have lt := cut9 D z (C k) hzD ((hz k).mpr rfl)
  have le := Submodule.finrank_mono (le_inf sub (kill k (by rw [ha]; simp)))
  omega

theorem OG.S66329464250cd9f29e461ce1d514d120 : let I := Fin 3
let L := Option I × Bool
let W := List L
let V := Fin 9 → ℚ
let F := V →ₗ[ℚ] ℚ
let R := Bool → L → V →ₗ[ℚ] V
let S := Bool → I → F
let phase := fun (w : W) ↦ decide (w.length % 2 = 1)
let go := fun (T : R) (b : Bool) (u : V) (w : W) ↦ w.foldl (fun z e ↦ (!z.1, T z.1 e z.2)) (b,u)
let st := fun (T : R) (x : V) (w : W) ↦ (go T false x w).2
let legal := fun (w : W) ↦ (w.filter fun a ↦ a.1.isNone).length ≤ 1 ∧ (w.length ≤ 3 ∨ (w.filter fun a ↦ !a.2).length ≤ 2)
let clean := fun (d : I) (w : W) ↦ ∀ e ∈ w, e.2 = true ∨ e.1 = some d
let passN := fun (T : R) (x : V) (C : S) (n : ℕ) ↦ ∀ w : W, legal w → w.length ≤ n → ∀ d, (C (phase w) d (st T x w) ≠ 0 ↔ clean d w)
let mark := fun (p : W) (a : L) (q : W) ↦ p ++ (a :: q)
let least := fun (T : R) (x : V) (f : F) (p : W) (a : L) (q : W) ↦
  let w := mark p a q
  legal w ∧ f (st T x w) ≠ 0 ∧ ∀ v : W, legal v → a ∈ v → phase v = phase w → v.length + 1 ≤ w.length → f (st T x v) = 0
let bad := fun (d : I) (a : L) ↦ a.2 = false ∧ a.1 ≠ some d
let hit := fun (T : R) (x : V) (f : F) (d : I) (w : W) ↦ legal w ∧ ¬ clean d w ∧ f (st T x w) ≠ 0
let best := fun (T : R) (x : V) (f : F) (d : I) (w : W) ↦ hit T x f d w ∧ ∀ v : W, hit T x f d v → phase v = phase w → w.length ≤ v.length
let edge := fun (d : I) (w : W) ↦ ∃ (p : W) (a : L) (q : W), w = mark p a q ∧ p.length = 17 ∧ q.length = 11 ∧ bad d a ∧ clean d p ∧ clean d q
let test := fun (d : I) (w : W) ↦ w.length ≤ 28 ∨ edge d w;

∀ (T : R) (x : V) (C : S), passN T x C 30 → ∀ (d : I) (w : W), hit T x (C (!phase w) d) d w → ∃ v : W, phase v = phase w ∧ hit T x (C (!phase v) d) d v ∧ test d v := by
  intro I L W V F R S phase go st legal clean passN mark least bad hit best edge test T x C h d w hw
  classical
  let seg := fun (p : W) (a : L) (q : W) (i : ℕ) => mark p a (q.take (2*i))
  let H := fun (C : S) (b : Bool) (a : L) =>
    ⨅ i : {i : I // a.1 ≠ some i}, LinearMap.ker (C b i.val)
  -- A shortest marked witness of length at least 29 has an exact split.
  have tight (a : L) (del : a.2 = false) (f : F) (p q : W)
      (leastRun : least T x f p a q) (large : 29 ≤ (mark p a q).length) :
      p.length = 17 ∧ q.length = 11 := by
    have lengthRun : 29 ≤ p.length + (q.length + 1) := by
      change 29 ≤ (p ++ (a :: q)).length at large
      rwa [List.length_append, List.length_cons] at large
    have ma (z : W) : (mark p a z).length = p.length + (z.length + 1) := by
      change (p ++ (a :: z)).length = _
      rw [List.length_append, List.length_cons]
    have legalSub (u v : W) (s : List.Sublist u v) (hv : legal v) : legal u := by
      refine ⟨(s.filter _).length_le.trans hv.1, ?_⟩
      exact hv.2.imp (fun a => s.length_le.trans a) (fun a => (s.filter _).length_le.trans a)
    have parity (u v : W) (e : u.length % 2 = v.length % 2) : phase u = phase v := by
      simp only [phase, e]
    -- Ten even prefixes would give ten independent vectors in dimension nine.
    have bound : p.length ≤ 17 := by
      by_contra ht
      let u := fun k : Fin 10 => p.take (2*k.val)
      let v := fun k : Fin 10 => p.drop (2*k.val) ++ (a :: q)
      let s := fun k => st T x (u k)
      let F' := fun k => f.comp (walk9 T (v k) false)
      have len (k : Fin 10) : (u k).length = 2*k.val := by
        simp only [u, List.length_take]
        omega
      have read (k l : Fin 10) : F' l (s k) = f (st T x (u k ++ v l)) := by
        have e : (go T false x (u k)).1 = false := by
          unfold go
          rw [walk_phase, len, ite_eq_left (by omega)]
        have pair : go T false x (u k) = (false, st T x (u k)) :=
          Prod.ext e rfl
        have cat : go T false x (u k ++ v l) = go T false (st T x (u k)) (v l) := by
          change ((u k ++ v l).foldl (fun (z : Bool × V) a => (!z.1, T z.1 a z.2)) (false,x)) = _
          rw [List.foldl_append]
          change go T (go T false x (u k)).1 (go T false x (u k)).2 (v l) = _
          rw [pair]
        change f (walk9 T (v l) false (st T x (u k))) = f (go T false x (u k ++ v l)).2
        rw [cat]
        exact congrArg f (walk_eq T (v l) false (st T x (u k))).symm
      apply noTen s F'
      · intro k
        rw [read]
        have e : u k ++ v k = mark p a q := by
          simp only [u, v, mark, ← List.append_assoc, List.take_append_drop]
        rw [e]
        exact leastRun.2.1
      · intro k l hkl
        rw [read]
        have kl : k.val < l.val := hkl
        have sub : List.Sublist (u k ++ v l) (mark p a q) := by
          unfold u v mark
          rw [← List.append_assoc]
          exact (splice9 p (by omega)).append_right _
        apply leastRun.2.2 _ (legalSub _ _ sub leastRun.1)
        · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
        · apply parity
          rw [ma, List.length_append, len]
          unfold v
          rw [List.length_append, List.length_drop, List.length_cons]
          omega
        · rw [ma, List.length_append, len]
          unfold v
          rw [List.length_append, List.length_drop, List.length_cons]
          omega
    by_contra miss
    have room : 12 ≤ q.length := by omega
    let n := if p.length ≤ 1 then 8 else 7
    have tail (i : ℕ) (hi : i < n) :
        2*i ≤ q.length ∧ p.length + (2*i+1) ≤ 30 := by
      unfold n at hi
      split at hi <;> omega
    let B := phase (p ++ [a])
    let A : Sub9 := H C B a
    have pure (i : I) : ∃ y : V, ∀ j : I, C B j y ≠ 0 ↔ j = i := by
      let e : L := (some i, false)
      let w : W := if B then [e] else [e,e]
      have leg : legal w := by
        unfold w
        split <;> simp [legal, e]
      have len : w.length ≤ 30 := by unfold w; split <;> simp
      have ph : phase w = B := by
        unfold w
        cases B <;> simp [phase]
      refine ⟨st T x w, fun j => ?_⟩
      have e0 := h w leg len j
      rw [ph] at e0
      rw [e0]
      constructor
      · intro cleanW
        have ew : e ∈ w := by unfold w; split <;> exact List.mem_cons_self
        have col : some i = some j := (cleanW e ew).resolve_left Bool.false_ne_true
        exact (Option.some.inj col).symm
      · intro same v hv
        have ve : v = e := by
          unfold w at hv
          split at hv
          · exact List.mem_singleton.mp hv
          · exact (List.mem_cons.mp hv).elim id (fun r => List.mem_singleton.mp r)
        exact Or.inr (by rw [ve, same])
    have cap : Module.finrank ℚ A ≤ 7 ∧ (a.1 = none → Module.finrank ℚ A ≤ 6) := by
      apply limit9 (C B) a.1 A _ pure
      intro i hi
      exact iInf_le (fun j : {i : I // a.1 ≠ some i} => LinearMap.ker (C B j.val)) ⟨i,hi⟩
    let u := fun i : ℕ => seg p a q i
    let s := fun i => st T x (u i)
    let g := fun i : ℕ => f.comp (walk9 T (q.drop (2*i)) B)
    have mem (i : ℕ) (hi : i < n) : s i ∈ A := by
      have hu : legal (u i) :=
        legalSub _ _ (((List.take_sublist (2*i) q).cons_cons a).append_left p) leastRun.1
      have len : (u i).length ≤ 30 := by
        unfold u seg
        rw [ma, List.length_take]
        have e := tail i hi
        omega
      have ph : phase (u i) = B := by
        apply parity
        unfold u seg
        rw [ma, List.length_take, List.length_append, List.length_cons, List.length_nil]
        have e := tail i hi
        omega
      refine (Submodule.mem_iInf _).mpr ?_
      intro j
      apply LinearMap.mem_ker.mpr
      by_contra ne
      have hc := (h (u i) hu len j.val).mp (by rwa [ph])
      exact (hc a (List.mem_append_right _ List.mem_cons_self)).elim
        (fun e => Bool.false_ne_true (del.symm.trans e)) j.property
    have read (k : ℕ) (v : W) (ph : phase v = B) :
        g k (st T x v) = f (st T x (v ++ q.drop (2*k))) := by
      have e : (go T false x v).1 = B := by
        unfold go
        rw [walk_phase, ← ph]
        unfold phase
        split
        · exact (decide_eq_false (by omega)).symm
        · exact (decide_eq_true (by omega)).symm
      have cat : go T false x (v ++ q.drop (2*k)) = go T B (st T x v) (q.drop (2*k)) := by
        unfold go
        rw [List.foldl_append]
        have pair : go T false x v = (B, st T x v) := Prod.ext e rfl
        unfold go at pair
        rw [pair]
      change f (walk9 T (q.drop (2*k)) B (st T x v)) = f (go T false x (v ++ q.drop (2*k))).2
      rw [cat]
      exact congrArg f (walk_eq T (q.drop (2*k)) B (st T x v)).symm
    have ev (i k : ℕ) (hi : i < n) : g k (s i) =
        f (st T x (mark p a (q.take (2*i) ++ q.drop (2*k)))) := by
      have ph : phase (u i) = B := by
        apply parity
        unfold u seg
        rw [ma, List.length_take, List.length_append, List.length_cons, List.length_nil]
        have e := tail i hi
        omega
      have r := read k (u i) ph
      unfold u seg mark at r
      rw [List.append_assoc, List.cons_append] at r
      exact r
    have diag (i : ℕ) (hi : i < n) : g i (s i) ≠ 0 := by
      rw [ev i i hi, List.take_append_drop]
      exact leastRun.2.1
    have lower (j : ℕ) (hj : j < n) (i : ℕ) (hij : i < j) : g j (s i) = 0 := by
      have tj := tail j hj
      rw [ev i j (by omega)]
      apply leastRun.2.2
      · apply legalSub _ _ _ leastRun.1
        exact ((splice9 q (by omega)).cons_cons _).append_left p
      · exact List.mem_append_right _ List.mem_cons_self
      · apply parity
        rw [ma, ma, List.length_append, List.length_take, List.length_drop]
        omega
      · rw [ma, ma, List.length_append, List.length_take, List.length_drop]
        omega
    obtain ⟨size,extend⟩ := ladder9 n s g A mem diag lower
    have minN : 7 ≤ n := by unfold n; split <;> decide
    have longP : 2 ≤ p.length := by
      have upper := cap.1
      unfold n at size
      split at size <;> omega
    have hasColor : a.1 ≠ none := fun h0 => by have he := cap.2 h0; omega
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hasColor
    -- Replace p by the empty word or one skipped nonblank symbol.
    let z : W := if p.length % 2 = 0 then [] else [((some c,true) : L)]
    have lz : z.length = p.length % 2 := by
      unfold z
      split
      · rw [List.length_nil]
        omega
      · rw [List.length_cons, List.length_nil]
        omega
    let echo := z ++ [a]
    have pe : phase echo = B := by
      apply parity
      unfold echo
      rw [List.length_append, List.length_append, lz]
      omega
    have le : echo.length ≤ 30 := by
      unfold echo
      rw [List.length_append, List.length_cons, List.length_nil, lz]
      omega
    have front (t : W) (sub : List.Sublist t q) : legal (z ++ a :: t) := by
      have tailSub : List.Sublist (a :: t) (mark p a q) :=
        (sub.cons_cons a).trans (List.sublist_append_right p (a :: q))
      have empty1 : z.filter (fun e => e.1.isNone) = [] := by
        unfold z
        split <;> rfl
      have empty2 : z.filter (fun e => !e.2) = [] := by
        unfold z
        split <;> rfl
      constructor
      · rw [List.filter_append, empty1, List.nil_append]
        exact (tailSub.filter _).length_le.trans leastRun.1.1
      · right
        rw [List.filter_append, empty2, List.nil_append]
        exact (tailSub.filter _).length_le.trans (leastRun.1.2.resolve_left (by omega))
    have leg : legal echo := front [] (List.nil_sublist _)
    have member : st T x echo ∈ A := by
      refine (Submodule.mem_iInf _).mpr ?_
      intro j
      apply LinearMap.mem_ker.mpr
      by_contra ne
      have good := (h echo leg le j.val).mp (by rwa [pe])
      exact (good a (List.mem_append_right _ List.mem_cons_self)).elim
        (fun e => Bool.false_ne_true (del.symm.trans e)) j.property
    have echoNZ : st T x echo ≠ 0 := by
      have good : clean c echo := by
        intro e he
        rcases List.mem_append.mp he with hz | ha
        · left
          unfold z at hz
          split at hz
          · cases hz
          · rw [List.mem_singleton.mp hz]
        · exact Or.inr ((congrArg Prod.fst (List.mem_singleton.mp ha)).trans hc)
      have val := (h echo leg le c).mpr good
      exact fun he => val (by rw [he, map_zero])
    have zero (i : ℕ) (hi : i < n) : g i (st T x echo) = 0 := by
      have qi := tail i hi
      rw [read i echo pe]
      unfold echo
      rw [List.append_assoc, List.cons_append, List.nil_append]
      apply leastRun.2.2 _ (front _ (List.drop_sublist _ _))
      · exact List.mem_append_right _ List.mem_cons_self
      · apply parity
        rw [ma, List.length_append, List.length_cons, List.length_drop, lz]
        omega
      · rw [ma, List.length_append, List.length_cons, List.length_drop, lz]
        omega
    have lt := extend _ member echoNZ zero
    have upper := cap.1
    omega
  let f := C (!phase w) d
  let possible := fun n : ℕ => ∃ v : W, v.length = n ∧ phase v = phase w ∧ hit T x f d v
  have ex : ∃ n, possible n := ⟨w.length, w, rfl, rfl, hw⟩
  obtain ⟨v,len,ph,hv⟩ := Nat.find_spec ex
  refine ⟨v,ph,by rw [ph]; exact hv,?_⟩
  by_cases small : v.length ≤ 28
  · exact Or.inl small
  right
  -- Apply the same extremal bound at every offending occurrence.
  have locate (p : W) (a : L) (q : W) (ba : bad d a) (eq : v = mark p a q) :
      p.length = 17 ∧ q.length = 11 := by
    apply tight a ba.1 f
    · have good : hit T x f d (mark p a q) := eq ▸ hv
      refine ⟨good.1, good.2.2, ?_⟩
      intro t lt mt pt shorter
      by_contra nz
      have nc : ¬ clean d t := by
        intro c
        exact (c a mt).elim (fun e => Bool.false_ne_true (ba.1.symm.trans e)) ba.2
      have lo := Nat.find_min' ex (m := t.length)
        ⟨t,rfl,pt.trans ((congrArg phase eq.symm).trans ph),lt,nc,nz⟩
      rw [← eq] at shorter
      omega
    · rw [← eq]
      omega
  have flaw : ∃ a ∈ v, bad d a := by
    by_contra noneBad
    apply hv.2.1
    intro a ha
    by_cases ok : a.1 = some d
    · exact Or.inr ok
    · left
      exact Bool.eq_true_of_not_eq_false fun e => noneBad ⟨a,ha,e,ok⟩
  obtain ⟨a, ha, ba⟩ := flaw
  obtain ⟨p,q,eq⟩ := List.append_of_mem ha
  obtain ⟨lp,lq⟩ := locate p a q ba eq
  refine ⟨p,a,q,eq,lp,lq,ba,?_,?_⟩
  · intro e he
    by_cases ok : e.1 = some d
    · exact Or.inr ok
    left
    apply Bool.eq_true_of_not_eq_false
    intro del
    obtain ⟨u,t,split⟩ := List.append_of_mem he
    have other := locate u e (t ++ (a :: q)) ⟨del,ok⟩ (by
      unfold mark
      rw [eq, split, List.append_assoc, List.cons_append])
    rw [split, List.length_append, List.length_cons] at lp
    omega
  · intro e he
    by_cases ok : e.1 = some d
    · exact Or.inr ok
    left
    apply Bool.eq_true_of_not_eq_false
    intro del
    obtain ⟨u,t,split⟩ := List.append_of_mem he
    have other := locate (p ++ (a :: u)) e t ⟨del,ok⟩ (by
      unfold mark
      rw [eq, split, List.append_assoc, List.cons_append])
    rw [split, List.length_append, List.length_cons] at lq
    omega
