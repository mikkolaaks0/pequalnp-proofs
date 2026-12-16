import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max

set_option maxHeartbeats 1500000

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

theorem OG.Sf2f2950c1a230f961438efaec2a53d44 : let I := Fin 3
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
let pad := fun (p : W) ↦ List.replicate (p.length % 2) ((some (0 : I),true) : L)
let seg := fun (p : W) (a : L) (q : W) (i : ℕ) ↦ mark p a (q.take (2*i))
let H := fun (C : S) (b : Bool) (a : L) ↦ ⨅ i : {i : I // a.1 ≠ some i}, LinearMap.ker (C b i.val)
let E := I → ℚ
let U := E →ₗ[ℚ] E
let J := V →ₗ[ℚ] V
let idx : (I × I) ≃ Fin 9 := finProdFinEquiv
let outer := fun (x y : E) (i : Fin 9) ↦ x (idx.symm i).1 * y (idx.symm i).2
let prodV := fun (b : Bool) (x y : E) ↦ if b then outer y x else outer x y
let tens := fun (b : Bool) (K : J) (A B : U) ↦ ∀ x y : E, K (prodV b x y) = prodV b (A x) (B y)
let r := fun A : U ↦ Module.finrank ℚ (LinearMap.range A)
let r9 := fun K : J ↦ Module.finrank ℚ (LinearMap.range K)
let dim := fun H : Submodule ℚ V ↦ Module.finrank ℚ H
let tri := fun (m : ℕ) (s : Fin m → V) (f : Fin m → F) ↦ ∀ j, f j (s j) ≠ 0 ∧ ∀ i : Fin m, i.val + 1 ≤ j.val → f j (s i) = 0
let nullAt := fun (H : Submodule ℚ V) (m : ℕ) (f : Fin m → F) ↦ H ⊓ ⨅ i, LinearMap.ker (f i)
let pairSys := fun (T : R) (x : V) ↦ (∃ u v, x = outer u v) ∧ ∀ b e, ∃ A B, tens false (T b e) A B
let cnt := fun (p : W) ↦ if p.length ≤ 1 then (8 : ℕ) else if p.length ≤ 13 then 7 else if p.length ≤ 15 then 6 else 5
let pre := fun (p : W) (i : ℕ) ↦ p.take (p.length % 2 + 2*i)
let key := fun (d : I) ↦ ((some d,false) : L)
let longRun := fun (T : R) (x : V) (C : S) (f : F) (p : W) (d : I) (q : W) ↦ pairSys T x ∧ passN T x C 26 ∧ least T x f p (key d) q ∧ 26 ≤ (mark p (key d) q).length
let obs := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : ℕ) ↦ st T x (seg p (key d) q i)
let echo := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : ℕ) ↦ st T x (seg (pad p) (key d) q i)
let house := fun (C : S) (p : W) (d : I) ↦ H C (phase (p ++ [key d])) (key d)
let tailTest := fun (T : R) (x : V) (f : F) (p : W) (d : I) (q : W) (g : Fin (cnt p) → F) ↦ ∀ (i : Fin (cnt p)) (u : W), phase u = phase (p ++ [key d]) → g i (st T x u) = f (st T x (u ++ q.drop (2*i.val)))
let gateMap := fun (T : R) (p : W) (d : I) ↦ T (phase p) (key d)
let samples := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : Fin (cnt p)) ↦ obs T x p d q i.val
let copies := fun (T : R) (x : V) (p : W) (d : I) (q : W) (i : Fin (cnt p)) ↦ echo T x p d q i.val;

∀ (T : R) (x : V) (C : S) (f : F) (p : W) (d : I) (q : W), longRun T x C f p d q → ∀ g : Fin (cnt p) → F, tailTest T x f p d q g → tri (cnt p) (samples T x p d q) g := by
  intro I L W V F R S phase go st legal clean passN mark least pad seg H E U J idx outer prodV tens r r9 dim tri nullAt pairSys cnt pre key longRun obs echo house tailTest gateMap samples copies T x C f p d q h g hg j
  have leastRun : least T x f p (key d) q := h.2.2.1
  have ma (z : W) : (mark p (key d) z).length = p.length + (z.length + 1) := by
    change (p ++ (key d :: z)).length = _
    rw [List.length_append, List.length_cons]
  have lengthRun : 26 ≤ p.length + (q.length + 1) := by
    rw [← ma]
    exact h.2.2.2
  have legalSub (u v : W) (s : List.Sublist u v) (hv : legal v) : legal u := by
    refine ⟨(s.filter _).length_le.trans hv.1, ?_⟩
    exact hv.2.imp (fun a => s.length_le.trans a) (fun a => (s.filter _).length_le.trans a)
  have parity (u v : W) (e : u.length % 2 = v.length % 2) : phase u = phase v := by
    simp only [phase, e]
  -- Ten even prefixes would give ten independent vectors in dimension nine.
  have bound : p.length ≤ 17 := by
    by_contra ht
    let u := fun k : Fin 10 => p.take (2*k.val)
    let v := fun k : Fin 10 => p.drop (2*k.val) ++ (key d :: q)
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
      have e : u k ++ v k = mark p (key d) q := by
        simp only [u, v, mark, ← List.append_assoc, List.take_append_drop]
      rw [e]
      exact leastRun.2.1
    · intro k l hkl
      rw [read]
      have kl : k.val < l.val := hkl
      have sub : List.Sublist (u k ++ v l) (mark p (key d) q) := by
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
  have enough (i : Fin (cnt p)) : 2*i.val ≤ q.length := by
    have hi := i.isLt
    unfold cnt at hi
    split at hi
    · omega
    · split at hi
      · omega
      · split at hi <;> omega
  have eval (i k : Fin (cnt p)) :
      g k (samples T x p d q i) =
      f (st T x (mark p (key d) (q.take (2*i.val) ++ q.drop (2*k.val)))) := by
    have e : phase (seg p (key d) q i.val) = phase (p ++ [key d]) := by
      apply parity
      have hi := enough i
      unfold seg
      rw [ma, List.length_take, List.length_append, List.length_cons, List.length_nil]
      omega
    have a := hg k (seg p (key d) q i.val) e
    unfold seg mark at a
    rw [List.append_assoc, List.cons_append] at a
    exact a
  constructor
  · rw [eval, List.take_append_drop]
    exact leastRun.2.1
  · intro i hij
    rw [eval]
    have hj := enough j
    have hi := enough i
    apply leastRun.2.2
    · apply legalSub _ _ _ leastRun.1
      exact ((splice9 q (by omega)).cons_cons _).append_left p
    · exact List.mem_append_right _ List.mem_cons_self
    · apply parity
      rw [ma, ma, List.length_append, List.length_take, List.length_drop]
      omega
    · rw [ma, ma, List.length_append, List.length_take, List.length_drop]
      omega
