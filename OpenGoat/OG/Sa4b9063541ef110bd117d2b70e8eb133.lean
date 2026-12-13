import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Encode each possible local contribution by one nonnegative shift.
   Every actual sum then sets a bit. Collisions are harmless, since we
   only use the absence of a bit to rule out a proposed assignment. -/
namespace Six
open Finset
abbrev I := Fin 6
abbrev P := ℤ × ℤ
abbrev W := I → I → ℤ
def N (i : I) := univ.erase i
def row (u : W) (i : I) := ∑ j ∈ N i, u i j
def stars : List P := ([(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] : List (ℤ × ℤ))
def rim : List P := ([(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List (ℤ × ℤ))
def h (b : P) := b.1 + b.2
def k (b : P) := 4/b.1 - 32/b.2
def score (b : P) := b.1 - k b

def add (l : List ℤ) (s : ℕ) : ℕ :=
  l.foldr (fun q b => (s <<< q.toNat) ||| b) 0

def bits {α : Type} (t : α → List ℤ) (l : List α) : ℕ :=
  l.foldr (fun j s => add (t j) s) 1

lemma add_hit {a : ℤ} {s b : ℕ} (hs : s.testBit b = true)
    (l : List ℤ) (ha : a ∈ l) : (add l s).testBit (b + a.toNat) = true := by
  induction l with
  | nil => simp at ha
  | cons q l ih =>
    change ((s <<< q.toNat) ||| add l s).testBit _ = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [Nat.testBit_shiftLeft, hs]
    · simp [ih ha]

lemma reached {α : Type} (t : α → List ℤ) (f : α → ℤ) (l : List α)
    (hm : ∀ i ∈ l, f i ∈ t i)
    (hn : ∀ i ∈ l, ∀ q ∈ t i, 0 ≤ q) :
    0 ≤ (l.map f).sum ∧ (bits t l).testBit (l.map f).sum.toNat = true := by
  induction l with
  | nil => change (0 : ℤ) ≤ 0 ∧ (1 : ℕ).testBit 0 = true; decide
  | cons i l ih =>
    have mi := hm i (by simp)
    have ni := hn i (by simp) _ mi
    obtain ⟨hl, hb⟩ := ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      (fun j hj => hn j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    rw [show (f i + (l.map f).sum).toNat = (l.map f).sum.toNat + (f i).toNat by omega]
    exact add_hit hb (t i) mi

def adj (i : I) := (List.finRange 6).filter (· != i)

lemma adj_mem (i j : I) : j ∈ adj i ↔ j ∈ N i := by
  simp [adj, N]

lemma adj_sum (i : I) (f : I → ℤ) : ((adj i).map f).sum = ∑ j ∈ N i, f j := by
  have hn : (adj i).Nodup := by revert i; decide +kernel
  have he : (adj i).toFinset = N i := by ext; simp [adj_mem]
  rw [← he, List.sum_toFinset _ hn]

def fst (e : P) := e.1
def onRow (u v : W) (f : P → ℤ) := fun i j => f (u i j, v i j)

structure Config (a : I → P) (u v : W) : Prop where
  edge : ∀ i j, i ≠ j → (u i j,v i j) ∈ rim ∧ u i j = u j i ∧ v i j = v j i
  sumH : ∀ i, h (a i) + row (onRow u v h) i = 27
  sumX : (∑ i, (2*(a i).1 + row u i)) = 84
  sumK : (∑ i, (2*k (a i) + row (onRow u v k) i)) = -396
  tri : ∀ i, ∃ z w : I → ℤ,
    (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (u i j,v i j) - 12) ∧
    (∑ j ∈ N i, z j) = 2*(a i).1 + h (a i) + (∑ j, (a j).1) + row u i - 22 ∧
    (∑ j ∈ N i, (8 / z j - 16 / w j)) = 2*k (a i) + (∑ j, k (a j)) + row (onRow u v k) i + 93

structure Code where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  off : ℤ

def phi (p : Code) (a b c d : ℤ) := p.off + p.A*a + p.B*b + p.C*c + p.D*d

def zs : List ℤ := [1,-1,2,-2,4,-4,8,-8]
lemma mem_zs (z : ℤ) (hz : z ∣ 8) : z ∈ zs := by
  have t : ∀ i : Fin 17, (i.val:ℤ) - 8 ∣ 8 → (i.val:ℤ) - 8 ∈ zs := by decide +kernel
  have b : z.natAbs ≤ 8 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hz)
  let i : Fin 17 := ⟨(z+8).toNat, by omega⟩
  have e : (i.val:ℤ) - 8 = z := by dsimp [i]; omega
  simpa only [e] using t i (by rwa [e])

abbrev Filter := I → P → Bool
def anyEdge : Filter := fun _ _ => true

def options (b : ℤ) (p : Code) (g : P → ℤ) (ok : P → Bool) : List ℤ :=
  rim.flatMap fun e =>
    zs.filterMap fun z =>
      let w := b + h e - 12 - z
      if ok e ∧ w ∣ 16 then
        some (phi p (h e) (z-e.1) (8/z-16/w-k e) (g e))
      else none

lemma option_mem {b z w : ℤ} {e : P} {ok : P → Bool} (he : e ∈ rim) (ho : ok e = true)
    (hz : z ∣ 8) (hw : w ∣ 16) (eq : z+w = b + h e - 12) (p : Code) (g : P → ℤ) :
    phi p (h e) (z-e.1) (8/z-16/w-k e) (g e) ∈ options b p g ok := by
  apply List.mem_flatMap.mpr
  refine ⟨e,he,List.mem_filterMap.mpr ⟨z,mem_zs z hz,?_⟩⟩
  simp only [show b + h e - 12 - z = w by omega, ho, hw, and_self, ite_true]

def labels (a : I → P) (i : I) (p : Code) (g : P → ℤ) (ok : Filter) (j : I) :=
  options (h (a i) + h (a j)) p g (ok j)

def target (a : I → P) (i : I) (p : Code) (r : ℤ) : ℤ :=
  5*p.off + p.A*(27 - h (a i)) +
  p.B*(2*(a i).1 + h (a i) + (∑ j, (a j).1) - 22) +
  p.C*(2*k (a i) + (∑ j, k (a j)) + 93) + p.D*r

def test (a : I → P) (i : I) (p : Code) (g : P → ℤ) (ok : Filter) (r : ℤ) : Bool :=
  let t := labels a i p g ok
  let l := adj i
  (!(l.all fun j => (t j).all fun q => decide (0 ≤ q))) ||
    (bits t l).testBit (target a i p r).toNat

variable {a : I → P} {u v : W}

lemma Config.hit (c : Config a u v) (i : I) (p : Code) (g : P → ℤ)
    (ok : Filter) (ho : ∀ j ∈ N i, ok j (u i j,v i j) = true) :
    test a i p g ok (row (onRow u v g) i) = true := by
  obtain ⟨z,w,tr,sz,sw⟩ := c.tri i
  let f := fun j => phi p (onRow u v h i j) (z j - u i j)
    (8 / z j - 16 / w j - onRow u v k i j) (onRow u v g i j)
  have hm : ∀ j ∈ adj i, f j ∈ labels a i p g ok j := by
    intro j hj
    have hn := (adj_mem i j).mp hj
    obtain ⟨hz,hw,eq⟩ := tr j hn
    exact option_mem (c.edge i j (mem_erase.mp hn).1.symm).1 (ho j hn) hz hw eq p g
  have st : ((adj i).map f).sum = target a i p (row (onRow u v g) i) := by
    have sc : (N i).card = 5 := (show ∀ b : I, (N b).card = 5 by decide +kernel) i
    have sh := c.sumH i
    unfold row at sh sz sw
    rw [adj_sum]
    simp only [f, phi, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      sum_const, sc, nsmul_eq_mul, Nat.cast_ofNat, sz, sw, target, row]
    rw [show (∑ j ∈ N i, onRow u v h i j) = 27 - h (a i) by omega]
    ring
  unfold test
  dsimp only
  rw [Bool.or_eq_true]
  by_cases hn : ((adj i).all fun j => (labels a i p g ok j).all fun q => decide (0 ≤ q)) = true
  · right
    simp only [List.all_eq_true, decide_eq_true_eq] at hn
    have hb := (reached _ _ _ hm hn).2
    rwa [st] at hb
  · left; simp [hn]

lemma Config.max (c : Config a u v) (i : I) (g : P → ℤ) (b : ℤ)
    (bound : ∀ e ∈ rim, g e ≤ b) :
    row (onRow u v g) i ≤ 5*b := by
  calc
    _ ≤ ∑ _j ∈ N i, b := sum_le_sum fun j hj => bound _ (c.edge i j (mem_erase.mp hj).1.symm).1
    _ = _ := by
      have sc := (show ∀ l : I, (N l).card = 5 by decide +kernel) i
      simp [sum_const,sc]

lemma Config.cap (c : Config a u v) (i : I) : row u i ≤ 20 :=
  c.max i fst 4 (by decide +kernel)

lemma Config.exclude (c : Config a u v) (i : I) (p : Code) (ok : Filter)
    (ho : ∀ j ∈ N i, ok j (u i j,v i j) = true) (hd : p.D = 0)
    (check : test a i p fst ok 0 = false) : False := by
  have t := c.hit i p fst ok ho
  simp only [test, target, hd, zero_mul] at t check
  exact Bool.noConfusion (check.symm.trans t)

lemma Config.tx (d : Config a u v) :
    (∑ i, row u i) = 84 - 2*∑ i, (a i).1 := by
  have t := d.sumX
  rw [sum_add_distrib, ← mul_sum] at t
  omega

lemma Config.tk (d : Config a u v) :
    (∑ i, row (onRow u v k) i) = -396 - 2*∑ i, k (a i) := by
  have t := d.sumK
  rw [sum_add_distrib, ← mul_sum] at t
  omega

lemma Config.th (d : Config a u v) :
    (∑ i, row (onRow u v h) i) = 162 - ∑ i, h (a i) := by
  have t : (∑ i, (h (a i) + row (onRow u v h) i)) = ∑ _i : I, (27:ℤ) :=
    sum_congr rfl fun i _ => d.sumH i
  rw [sum_add_distrib] at t
  have : (∑ _i : I, (27:ℤ)) = 162 := by decide +kernel
  rw [this] at t
  omega

lemma expand (f : I → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ,← add_assoc]

def A0 : I → P := ![(1,2),(1,2),(1,2),(1,2),(4,8),(4,8)]
def A1 : I → P := ![(1,2),(1,2),(1,2),(4,-1),(4,8),(4,8)]
def A2 : I → P := ![(-2,-4),(1,2),(1,2),(4,8),(4,8),(4,8)]
def A3 : I → P := ![(1,2),(1,2),(4,-1),(4,-1),(4,8),(4,8)]
def A4 : I → P := ![(1,-16),(1,2),(4,8),(4,8),(4,8),(4,8)]
def A5 : I → P := ![(-2,-4),(1,2),(4,-1),(4,8),(4,8),(4,8)]
def A6 : I → P := ![(1,2),(4,-1),(4,-1),(4,-1),(4,8),(4,8)]
def A7 : I → P := ![(1,-16),(4,-1),(4,8),(4,8),(4,8),(4,8)]
def A8 : I → P := ![(-2,-4),(-2,-4),(4,8),(4,8),(4,8),(4,8)]
def A9 : I → P := ![(-2,-4),(4,-1),(4,-1),(4,8),(4,8),(4,8)]
def A10 : I → P := ![(4,-1),(4,-1),(4,-1),(4,-1),(4,8),(4,8)]
def A11 : I → P := ![(-2,-4),(-2,32),(1,2),(1,2),(1,2),(1,2)]
def A12 : I → P := ![(-2,32),(1,-16),(1,2),(1,2),(1,2),(4,8)]
def A13 : I → P := ![(-2,-4),(-2,32),(1,2),(1,2),(1,2),(4,-1)]
def A14 : I → P := ![(-2,32),(-2,32),(1,-16),(1,-16),(1,2),(1,2)]
def A15 : I → P := ![(-2,32),(1,-16),(1,2),(1,2),(4,-1),(4,8)]
def A16 : I → P := ![(-2,-4),(-2,-4),(-2,32),(1,2),(1,2),(4,8)]
def A17 : I → P := ![(-2,-4),(-2,32),(1,2),(1,2),(4,-1),(4,-1)]
def A18 : I → P := ![(-2,32),(-2,32),(1,-16),(1,-16),(1,2),(4,-1)]
def A19 : I → P := ![(-2,-4),(-2,-4),(-2,32),(-2,32),(1,-16),(1,2)]
def A20 : I → P := ![(-2,-4),(-2,32),(1,-16),(1,2),(4,8),(4,8)]
def A21 : I → P := ![(-2,32),(1,-16),(1,2),(4,-1),(4,-1),(4,8)]
def A22 : I → P := ![(-2,-4),(-2,-4),(-2,32),(1,2),(4,-1),(4,8)]
def A23 : I → P := ![(-2,-4),(-2,32),(1,2),(4,-1),(4,-1),(4,-1)]
def A24 : I → P := ![(-2,-4),(-2,32),(-2,32),(1,-16),(1,-16),(4,8)]
def A25 : I → P := ![(-2,32),(-2,32),(1,-16),(1,-16),(4,-1),(4,-1)]
def A26 : I → P := ![(-2,32),(1,-16),(1,-16),(4,8),(4,8),(4,8)]
def A27 : I → P := ![(-2,-4),(-2,-4),(-2,32),(-2,32),(1,-16),(4,-1)]
def A28 : I → P := ![(-2,-4),(-2,32),(1,-16),(4,-1),(4,8),(4,8)]
def A29 : I → P := ![(-2,32),(1,-16),(4,-1),(4,-1),(4,-1),(4,8)]
def A30 : I → P := ![(-2,-4),(-2,-4),(-2,-4),(-2,-4),(-2,32),(-2,32)]
def A31 : I → P := ![(-2,-4),(-2,-4),(-2,-4),(-2,32),(4,8),(4,8)]
def A32 : I → P := ![(-2,-4),(-2,-4),(-2,32),(4,-1),(4,-1),(4,8)]
def A33 : I → P := ![(-2,-4),(-2,32),(4,-1),(4,-1),(4,-1),(4,-1)]

def key (t : P) := 65*t.1 + t.2
def marked : I → P := ![(-2,-4),(-2,32),(1,-16),(1,2),(4,-1),(4,8)]
def tup (a : I → P) := (a 0, a 1, a 2, a 3, a 4, a 5)

lemma tup_inj {a b : I → P} (t : tup a = tup b) : a = b := by
  simp only [tup,Prod.mk.injEq] at t
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := t
  funext i
  fin_cases i <;> assumption

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 1024 in
lemma classify (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 6) :
    a = A0 ∨ a = A1 ∨ a = A2 ∨ a = A3 ∨ a = A4 ∨ a = A5 ∨ a = A6 ∨ a = A7 ∨ a = A8 ∨ a = A9 ∨ a = A10 ∨ a = A11 ∨ a = A12 ∨ a = A13 ∨ a = A14 ∨ a = A15 ∨ a = A16 ∨ a = A17 ∨ a = A18 ∨ a = A19 ∨ a = A20 ∨ a = A21 ∨ a = A22 ∨ a = A23 ∨ a = A24 ∨ a = A25 ∨ a = A26 ∨ a = A27 ∨ a = A28 ∨ a = A29 ∨ a = A30 ∨ a = A31 ∨ a = A32 ∨ a = A33 := by
  have un (i : I) : ∃ t : I, a i = marked t := by
    have nd : h (a i) % 9 = 3 := by
      have hh : univ.filter (fun j => h (a j) % 9 = 3) = (univ : Finset I) :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [hc]; decide)
      exact (mem_filter.mp (show i ∈ univ.filter (fun j => h (a j) % 9 = 3) by
        rw [hh]; exact mem_univ i)).2
    generalize he : a i = b
    have mb := mem i
    rw [he] at mb nd
    simp only [stars,List.mem_cons,List.not_mem_nil,or_false] at mb
    rcases mb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert nd <;> decide +kernel
  have table :
      ∀ i j : I, key (marked i) ≤ key (marked j) →
      ∀ l : I, key (marked j) ≤ key (marked l) →
      ∀ m : I, key (marked l) ≤ key (marked m) →
      ∀ n : I, key (marked m) ≤ key (marked n) →
      ∀ o : I, key (marked n) ≤ key (marked o) →
      h (marked i) + h (marked j) + h (marked l) +
        h (marked m) + h (marked n) + h (marked o) = 36 →
      (marked i,marked j,marked l,marked m,marked n,marked o) ∈
        [tup A0, tup A1, tup A2, tup A3, tup A4, tup A5, tup A6, tup A7, tup A8, tup A9, tup A10, tup A11, tup A12, tup A13, tup A14, tup A15, tup A16, tup A17, tup A18, tup A19, tup A20, tup A21, tup A22, tup A23, tup A24, tup A25, tup A26, tup A27, tup A28, tup A29, tup A30, tup A31, tup A32, tup A33] := by
    decide +kernel
  choose t ht using un
  have pair (i j : I) (hij : i ≤ j) : key (marked (t i)) ≤ key (marked (t j)) := by
    rw [← ht, ← ht]
    exact mono hij
  have total : h (a 0) + h (a 1) + h (a 2) + h (a 3) + h (a 4) + h (a 5) = 36 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hs
  have d := table _ _ (pair 0 1 (by decide)) _ (pair 1 2 (by decide))
    _ (pair 2 3 (by decide)) _ (pair 3 4 (by decide)) _ (pair 4 5 (by decide))
    (by simpa only [← ht] using total)
  simp only [← ht, List.mem_cons,List.not_mem_nil,or_false] at d
  change tup a = tup A0 ∨ tup a = tup A1 ∨ tup a = tup A2 ∨ tup a = tup A3 ∨ tup a = tup A4 ∨ tup a = tup A5 ∨ tup a = tup A6 ∨ tup a = tup A7 ∨ tup a = tup A8 ∨ tup a = tup A9 ∨ tup a = tup A10 ∨ tup a = tup A11 ∨ tup a = tup A12 ∨ tup a = tup A13 ∨ tup a = tup A14 ∨ tup a = tup A15 ∨ tup a = tup A16 ∨ tup a = tup A17 ∨ tup a = tup A18 ∨ tup a = tup A19 ∨ tup a = tup A20 ∨ tup a = tup A21 ∨ tup a = tup A22 ∨ tup a = tup A23 ∨ tup a = tup A24 ∨ tup a = tup A25 ∨ tup a = tup A26 ∨ tup a = tup A27 ∨ tup a = tup A28 ∨ tup a = tup A29 ∨ tup a = tup A30 ∨ tup a = tup A31 ∨ tup a = tup A32 ∨ tup a = tup A33 at d
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  rcases d with d|d
  · exact Or.inl (tup_inj d)
  right
  exact tup_inj d

/- In thirty of the thirty-four multisets, one row already fails.
   The first three entries combine its three sum constraints.
   No fourth statistic is needed for these rows. -/
lemma no3 (d : Config A3 u v) : False :=
  d.exclude 2 ⟨1,-1,2,0,112⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no5 (d : Config A5 u v) : False :=
  d.exclude 0 ⟨14,-74,25,0,1016⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no6 (d : Config A6 u v) : False :=
  d.exclude 1 ⟨3,15,5,0,285⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no7 (d : Config A7 u v) : False :=
  d.exclude 0 ⟨13,-14,-12,0,568⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no8 (d : Config A8 u v) : False :=
  d.exclude 0 ⟨16,-47,34,0,1319⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no9 (d : Config A9 u v) : False :=
  d.exclude 0 ⟨5,-2,10,0,377⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no10 (d : Config A10 u v) : False :=
  d.exclude 0 ⟨3,-5,-5,0,295⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no11 (d : Config A11 u v) : False :=
  d.exclude 1 ⟨3,-17,4,0,359⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no12 (d : Config A12 u v) : False :=
  d.exclude 0 ⟨5,9,1,0,225⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no13 (d : Config A13 u v) : False :=
  d.exclude 1 ⟨2,1,-3,0,103⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no14 (d : Config A14 u v) : False :=
  d.exclude 0 ⟨2,-1,5,0,277⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no15 (d : Config A15 u v) : False :=
  d.exclude 0 ⟨3,7,3,0,164⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no16 (d : Config A16 u v) : False :=
  d.exclude 2 ⟨4,-8,3,0,227⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no17 (d : Config A17 u v) : False :=
  d.exclude 1 ⟨2,-7,-3,0,162⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no18 (d : Config A18 u v) : False :=
  d.exclude 0 ⟨0,11,-4,0,180⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no19 (d : Config A19 u v) : False :=
  d.exclude 2 ⟨5,0,3,0,189⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no20 (d : Config A20 u v) : False :=
  d.exclude 1 ⟨3,14,5,0,265⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no21 (d : Config A21 u v) : False :=
  d.exclude 0 ⟨3,-18,4,0,297⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no22 (d : Config A22 u v) : False :=
  d.exclude 2 ⟨4,-10,5,0,337⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no23 (d : Config A23 u v) : False :=
  d.exclude 1 ⟨2,10,-5,0,195⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no24 (d : Config A24 u v) : False :=
  d.exclude 1 ⟨5,-1,-1,0,192⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no25 (d : Config A25 u v) : False :=
  d.exclude 0 ⟨1,-7,5,0,280⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no26 (d : Config A26 u v) : False :=
  d.exclude 0 ⟨5,8,-2,0,194⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no27 (d : Config A27 u v) : False :=
  d.exclude 2 ⟨0,7,-4,0,181⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no28 (d : Config A28 u v) : False :=
  d.exclude 1 ⟨5,9,4,0,252⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no29 (d : Config A29 u v) : False :=
  d.exclude 0 ⟨4,-1,3,0,175⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no30 (d : Config A30 u v) : False :=
  d.exclude 4 ⟨1,-5,1,0,99⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no31 (d : Config A31 u v) : False :=
  d.exclude 3 ⟨5,3,1,0,201⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no32 (d : Config A32 u v) : False :=
  d.exclude 2 ⟨2,-1,5,0,241⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no33 (d : Config A33 u v) : False :=
  d.exclude 1 ⟨1,-2,-4,0,154⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

def atEdge (b : I) (e : P) (wanted : Bool) : Filter :=
  fun j p => if j = b then ((p == e) == wanted) else true

lemma Config.sym (d : Config a u v) (i j : I) (ne : i ≠ j) :
    (u i j,v i j) = (u j i,v j i) := by
  obtain ⟨_,x,y⟩ := d.edge i j ne
  rw [x,y]

/- In the next case the two views of a single edge disagree. -/
lemma no4 (d : Config A4 u v) : False := by
  have e01 : (u 0 1,v 0 1) = (-1,1) := by
    by_contra hb
    refine d.exclude 0 ⟨15,92,-35,0,2064⟩ (atEdge 1 (-1,1) false) ?_ rfl (by decide +kernel)
    intro j _
    by_cases hj : j = 1
    · subst j; simp [atEdge,hb]
    · simp [atEdge,hj]
  have e10 := (d.sym 1 0 (by decide)).trans e01
  refine d.exclude 1 ⟨14,-124,31,0,2119⟩ (atEdge 0 (-1,1) true) ?_ rfl (by decide +kernel)
  intro j _
  by_cases hj : j = 0
  · subst j; simp [atEdge,e10]
  · simp [atEdge,hj]

/- The fifteen unordered edges have three fixed totals. Double
   counting transports any further weight from the six rows to this
   shorter list. -/
def pairs : List (I × I) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),
   (3,4),(3,5),
   (4,5)]

def weight (u v : W) (g : P → ℤ) :=
  (pairs.map fun e => g (u e.1 e.2, v e.1 e.2)).sum

lemma Config.twice (d : Config a u v) (g : P → ℤ) :
    (∑ i, row (onRow u v g) i) = 2 * weight u v g := by
  let x := onRow u v g
  have sym (i j : I) (ne : i ≠ j) : x i j = x j i := congrArg g (d.sym i j ne)
  have rr (i : I) : row x i + x i i =
      x i 0 + x i 1 + x i 2 + x i 3 + x i 4 + x i 5 := by
    rw [← expand (x i)]
    exact sum_erase_add _ _ (mem_univ i)
  rw [expand]
  change (row x 0 + row x 1 + row x 2 + row x 3 + row x 4 + row x 5) =
    2 * (pairs.map fun e => x e.1 e.2).sum
  simp only [pairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 := rr 0
  have h1 := rr 1
  rw [sym 1 0 (by decide)] at h1
  have h2 := rr 2
  rw [sym 2 0 (by decide), sym 2 1 (by decide)] at h2
  have h3 := rr 3
  rw [sym 3 0 (by decide), sym 3 1 (by decide), sym 3 2 (by decide)] at h3
  have h4 := rr 4
  rw [sym 4 0 (by decide), sym 4 1 (by decide), sym 4 2 (by decide), sym 4 3 (by decide)] at h4
  have h5 := rr 5
  rw [sym 5 0 (by decide), sym 5 1 (by decide), sym 5 2 (by decide), sym 5 3 (by decide), sym 5 4 (by decide)] at h5
  omega

def total (a : I → P) (p : Code) (r : ℤ) :=
  15*p.off + p.A*63 + p.B*(42 - ∑ i, (a i).1) + p.C*(-198 - ∑ i, k (a i)) + p.D*r

def allTest (a : I → P) (p : Code) (g : P → ℤ) (r : ℤ) : Bool :=
  let l := rim.map fun e => phi p (h e) e.1 (k e) (g e)
  (!(l.all fun q => decide (0 ≤ q))) ||
    (bits (fun _ => l) pairs).testBit (total a p r).toNat

lemma Config.all_hit (d : Config a u v) (hs : (∑ i, h (a i)) = 36)
    (p : Code) (g : P → ℤ) : allTest a p g (weight u v g) = true := by
  let val := fun e : I × I => (u e.1 e.2, v e.1 e.2)
  let q := fun e : P => phi p (h e) e.1 (k e) (g e)
  let l := rim.map q
  have hm : ∀ i ∈ pairs, q (val i) ∈ l := by
    intro i hi
    have ne := (show ∀ j ∈ pairs, j.1 ≠ j.2 by decide +kernel) i hi
    exact List.mem_map.mpr ⟨_,(d.edge i.1 i.2 ne).1,rfl⟩
  have sx : weight u v fst = 42 - ∑ i, (a i).1 := by
    have t : (∑ i, row u i) = 2 * weight u v fst := d.twice fst
    have z := d.tx
    omega
  have sk : weight u v k = -198 - ∑ i, k (a i) := by
    have t := d.twice k
    have z := d.tk
    omega
  have sh : weight u v h = 63 := by
    have t := d.twice h
    have z := d.th
    omega
  have lin (b : List (I × I)) :
      (b.map fun i => q (val i)).sum =
      b.length*p.off + p.A * (b.map fun e => h (val e)).sum +
      p.B * (b.map fun e => fst (val e)).sum +
      p.C * (b.map fun e => k (val e)).sum +
      p.D * (b.map fun e => g (val e)).sum := by
    induction b with
    | nil => simp
    | cons i b ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons, Nat.cast_add,Nat.cast_one,ih]
      unfold q phi fst
      ring
  have st : (pairs.map fun i => q (val i)).sum = total a p (weight u v g) := by
    rw [lin]
    unfold total
    rw [← sh, ← sx, ← sk]
    rfl
  change (!(l.all fun r => decide (0 ≤ r)) ||
      (bits (fun _ => l) pairs).testBit (total a p (weight u v g)).toNat) = true
  rw [Bool.or_eq_true]
  by_cases hn : (l.all fun r => decide (0 ≤ r)) = true
  · right
    simp only [List.all_eq_true, decide_eq_true_eq] at hn
    have hb := (reached (fun _ => l) (fun i => q (val i)) pairs hm (fun _ _ => hn)).2
    rwa [st] at hb
  · left; simp [hn]

lemma Config.global_cap (d : Config a u v) (hs : (∑ i, h (a i)) = 36)
    (g : P → ℤ) (mx : ∀ e ∈ rim, g e ≤ 1) (p : Code)
    (b : ℤ) (n : ℕ) (hn : 15 < b + n)
    (check : ∀ j : Fin n, allTest a p g (b + j.val) = false) :
    (∑ i, row (onRow u v g) i) < 2*b := by
  have cap : weight u v g ≤ 15 := by
    have t : (∑ i, row (onRow u v g) i) ≤ ∑ _i : I, (5:ℤ)*1 :=
      sum_le_sum fun i _ => d.max i g 1 mx
    rw [d.twice, show (∑ _i : I, (5:ℤ)*1) = 30 by decide +kernel] at t
    omega
  rw [d.twice]
  by_contra! h
  let j : Fin n := ⟨(weight u v g - b).toNat, by omega⟩
  have z := check j
  rw [show b + (j.val : ℤ) = weight u v g by dsimp [j]; omega] at z
  exact Bool.noConfusion (z.symm.trans (d.all_hit hs p g))

lemma Config.floor (d : Config a u v) (i : I) (g : P → ℤ)
    (b : ℤ) (bound : ∀ e ∈ rim, b ≤ g e) : 5*b ≤ row (onRow u v g) i := by
  calc
    _ = ∑ _j ∈ N i, b := by
      have sc := (show ∀ l : I, (N l).card = 5 by decide +kernel) i
      simp [sum_const,sc]
    _ ≤ _ := sum_le_sum fun j hj => bound _ (d.edge i j (mem_erase.mp hj).1.symm).1

lemma Config.lower (d : Config a u v) (i : I) (g : P → ℤ) (p : Code)
    (lo : ℤ) (bound : ∀ e ∈ rim, lo ≤ g e)
    (b : ℤ) (n : ℕ) (hn : b ≤ 5*lo+n)
    (check : ∀ j : Fin n, test a i p g anyEdge (5*lo+j.val) = false) :
    b ≤ row (onRow u v g) i := by
  by_contra! h
  have lower := d.floor i g lo bound
  let j : Fin n := ⟨(row (onRow u v g) i - 5*lo).toNat, by omega⟩
  have z := check j
  rw [show 5*lo + (j.val : ℤ) = row (onRow u v g) i by dsimp [j]; omega] at z
  exact Bool.noConfusion (z.symm.trans (d.hit i p g anyEdge (fun _ _ => rfl)))

/- In A2 three rows each require a label from the indicated set.
   The global sums allow at most one such edge. -/
def oddSet (e : P) : ℤ := if e ∈ ([(1,-4),(-1,-8),(-2,-1)] : List P) then 1 else 0

lemma no2 (d : Config A2 u v) : False := by
  have g := d.global_cap (by decide +kernel) oddSet (by decide +kernel)
    ⟨581,5632,-1774,-13183,79410⟩ 2 14 (by decide) (by decide +kernel)
  have even := d.twice oddSet
  rw [expand] at g even
  have h0 := d.floor 0 oddSet 0 (by decide +kernel)
  have h1 := d.floor 1 oddSet 0 (by decide +kernel)
  have h2 := d.floor 2 oddSet 0 (by decide +kernel)
  have h3 := d.lower 3 oddSet ⟨5,-6,0,11,156⟩ 0 (by decide +kernel) 1 1 (by decide) (by decide +kernel)
  have h4 := d.lower 4 oddSet ⟨5,-6,0,11,156⟩ 0 (by decide +kernel) 1 1 (by decide) (by decide +kernel)
  have h5 := d.lower 5 oddSet ⟨5,-6,0,11,156⟩ 0 (by decide +kernel) 1 1 (by decide) (by decide +kernel)
  omega

/- In A1, two labels count positively and one negatively. The
   three exceptional rows force at least seven, counted twice, but
   the complete graph allows at most three single copies. -/
def balance (e : P) : ℤ :=
  if e = (1,32) then -1 else if e = (-1,1) ∨ e = (-2,8) then 1 else 0

lemma no1 (d : Config A1 u v) : False := by
  have g := d.global_cap (by decide +kernel) balance (by decide +kernel)
    ⟨1960,4780,1482,12781,89680⟩ 4 12 (by decide) (by decide +kernel)
  have even := d.twice balance
  rw [expand] at g even
  have h0 := d.lower 0 balance ⟨0,-16,0,-19,179⟩ (-1) (by decide +kernel)
    0 5 (by decide) (by decide +kernel)
  have h1 := d.lower 1 balance ⟨0,-16,0,-19,179⟩ (-1) (by decide +kernel)
    0 5 (by decide) (by decide +kernel)
  have h2 := d.lower 2 balance ⟨0,-16,0,-19,179⟩ (-1) (by decide +kernel)
    0 5 (by decide) (by decide +kernel)
  have h3 := d.lower 3 balance ⟨133,175,141,-1078,7838⟩ (-1) (by decide +kernel)
    3 8 (by decide) (by decide +kernel)
  have h4 := d.lower 4 balance ⟨113,275,160,-610,8704⟩ (-1) (by decide +kernel)
    2 7 (by decide) (by decide +kernel)
  have h5 := d.lower 5 balance ⟨113,275,160,-610,8704⟩ (-1) (by decide +kernel)
    2 7 (by decide) (by decide +kernel)
  omega

/- The graph of edges with residue zero has degrees 1 or 4.
   If a vertex of degree 1 exists it must be a perfect matching.
   We only need the case with two specified vertices of degree 1. -/
def mark (e : P) : ℤ := if h e % 9 = 0 then 1 else 0
def Degrees (u v : W) := ∀ i, row (onRow u v mark) i = 1 ∨ row (onRow u v mark) i = 4

set_option maxHeartbeats 1500000 in
lemma matching (d : Config a u v) (deg : Degrees u v)
    (r4 : row (onRow u v mark) 4 = 1) (r5 : row (onRow u v mark) 5 = 1) :
    (∑ i, row (onRow u v mark) i) = 6 := by
  let x := onRow u v mark
  have sym (i j : I) (ne : i ≠ j) : x i j = x j i := congrArg mark (d.sym i j ne)
  have both (i j : I) : 0 ≤ x i j ∧ x i j ≤ 1 := by
    unfold x onRow mark
    split <;> decide
  have rr (i : I) : row x i + x i i =
      x i 0 + x i 1 + x i 2 + x i 3 + x i 4 + x i 5 := by
    rw [← expand (x i)]
    exact sum_erase_add _ _ (mem_univ i)
  change row x 4 = 1 at r4
  change row x 5 = 1 at r5
  change (∑ i, row x i) = 6
  rw [expand]
  have h0 := rr 0
  have h1 := rr 1
  rw [sym 1 0 (by decide)] at h1
  have h2 := rr 2
  rw [sym 2 0 (by decide), sym 2 1 (by decide)] at h2
  have h3 := rr 3
  rw [sym 3 0 (by decide), sym 3 1 (by decide), sym 3 2 (by decide)] at h3
  have h4 := rr 4
  rw [sym 4 0 (by decide), sym 4 1 (by decide), sym 4 2 (by decide), sym 4 3 (by decide)] at h4
  have h5 := rr 5
  rw [sym 5 0 (by decide), sym 5 1 (by decide), sym 5 2 (by decide), sym 5 3 (by decide), sym 5 4 (by decide)] at h5
  have b01 := both 0 1
  have b02 := both 0 2
  have b03 := both 0 3
  have b04 := both 0 4
  have b05 := both 0 5
  have b12 := both 1 2
  have b13 := both 1 3
  have b14 := both 1 4
  have b15 := both 1 5
  have b23 := both 2 3
  have b24 := both 2 4
  have b25 := both 2 5
  have b34 := both 3 4
  have b35 := both 3 5
  have b45 := both 4 5
  have s01 : row x 0 + row x 1 ≤ 2 + (row x 2 + row x 3 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b01.2,b23.1,b24.1,b25.1,b34.1,b35.1,b45.1]
  have s02 : row x 0 + row x 2 ≤ 2 + (row x 1 + row x 3 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b02.2,b13.1,b14.1,b15.1,b34.1,b35.1,b45.1]
  have s12 : row x 1 + row x 2 ≤ 2 + (row x 0 + row x 3 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b03.1,b04.1,b05.1,b12.2,b34.1,b35.1,b45.1]
  have s03 : row x 0 + row x 3 ≤ 2 + (row x 1 + row x 2 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b03.2,b12.1,b14.1,b15.1,b24.1,b25.1,b45.1]
  have s13 : row x 1 + row x 3 ≤ 2 + (row x 0 + row x 2 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b02.1,b04.1,b05.1,b13.2,b24.1,b25.1,b45.1]
  have s23 : row x 2 + row x 3 ≤ 2 + (row x 0 + row x 1 + row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b01.1,b04.1,b05.1,b14.1,b15.1,b23.2,b45.1]
  have s0123 : row x 0 + row x 1 + row x 2 + row x 3 ≤ 12 + (row x 4 + row x 5) := by
    linarith only [h0,h1,h2,h3,h4,h5,b01.2,b02.2,b03.2,b12.2,b13.2,b23.2,b45.1]
  have t : (∑ i, row x i) = 2 * weight u v mark := d.twice mark
  rw [expand] at t
  have r0 : row x 0 = 1 ∨ row x 0 = 4 := deg 0
  have r1 : row x 1 = 1 ∨ row x 1 = 4 := deg 1
  have r2 : row x 2 = 1 ∨ row x 2 = 4 := deg 2
  have r3 : row x 3 = 1 ∨ row x 3 = 4 := deg 3
  clear h0 h1 h2 h3 h4 h5 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45
  omega

lemma toDegrees (a : I → P) (u v : W)
    (all : ∀ i, h (a i) % 9 = 3)
    (ds : ∀ i, let d := ((N i).filter (fun j => h (u i j,v i j) % 9 = 0)).card
      if h (a i) % 9 = 3 then d = 1 ∨ d = 4 else d = 0 ∨ d = 3) : Degrees u v := by
  intro i
  have z := ds i
  simp only [all i, ite_true] at z
  have s : row (onRow u v mark) i =
      (((N i).filter fun j => h (u i j,v i j) % 9 = 0).card : ℤ) := by
    simp [row, onRow, mark]
  rw [s]
  omega

def debit (e : P) : ℤ :=
  if e = (1,32) then -1 else if e = (-1,1) then -2 else if e = (-1,-8) then -3
  else if e = (-2,8) then 1 else 0
def adjusted (e : P) := debit e + 10 * mark e

lemma no0 (d : Config A0 u v) (deg : Degrees u v) : False := by
  have g := d.global_cap (by decide +kernel) debit (by decide +kernel)
    ⟨1660,-1577,1907,11406,89887⟩ (-2) 18 (by decide) (by decide +kernel)
  have last (i : I) (hi : i = 4 ∨ i = 5) : row (onRow u v mark) i = 1 := by
    rcases deg i with hm|hm
    · exact hm
    have chk : test A0 i ⟨5,39,13,-35,678⟩ mark anyEdge 4 = false := by
      rcases hi with rfl|rfl <;> decide +kernel
    rw [← hm] at chk
    exact Bool.noConfusion (chk.symm.trans (d.hit i ⟨5,39,13,-35,678⟩ mark anyEdge (fun _ _ => rfl)))
  have count := matching d deg (last 4 (Or.inl rfl)) (last 5 (Or.inr rfl))
  have small : (∑ i, row (onRow u v adjusted) i) < 56 := by
    have eq (i : I) : row (onRow u v adjusted) i = row (onRow u v debit) i +
        10 * row (onRow u v mark) i := by
      simp only [row, onRow, adjusted, sum_add_distrib, mul_sum]
    simp only [eq, sum_add_distrib, ← mul_sum, count]
    omega
  rw [expand] at small
  have h0 := d.lower 0 adjusted ⟨165,-1928,511,4694,33572⟩ (-1) (by decide +kernel)
    10 15 (by decide) (by decide +kernel)
  have h1 := d.lower 1 adjusted ⟨165,-1928,511,4694,33572⟩ (-1) (by decide +kernel)
    10 15 (by decide) (by decide +kernel)
  have h2 := d.lower 2 adjusted ⟨165,-1928,511,4694,33572⟩ (-1) (by decide +kernel)
    10 15 (by decide) (by decide +kernel)
  have h3 := d.lower 3 adjusted ⟨165,-1928,511,4694,33572⟩ (-1) (by decide +kernel)
    10 15 (by decide) (by decide +kernel)
  have h4 := d.lower 4 adjusted ⟨196,451,163,-1678,25640⟩ (-1) (by decide +kernel)
    8 13 (by decide) (by decide +kernel)
  have h5 := d.lower 5 adjusted ⟨196,451,163,-1678,25640⟩ (-1) (by decide +kernel)
    8 13 (by decide) (by decide +kernel)
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma done (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 6)
    (deg : Degrees u v) (d : Config a u v) : False := by
  rcases classify mem mono hs hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no0 d deg
  · exact no1 d
  · exact no2 d
  · exact no3 d
  · exact no4 d
  · exact no5 d
  · exact no6 d
  · exact no7 d
  · exact no8 d
  · exact no9 d
  · exact no10 d
  · exact no11 d
  · exact no12 d
  · exact no13 d
  · exact no14 d
  · exact no15 d
  · exact no16 d
  · exact no17 d
  · exact no18 d
  · exact no19 d
  · exact no20 d
  · exact no21 d
  · exact no22 d
  · exact no23 d
  · exact no24 d
  · exact no25 d
  · exact no26 d
  · exact no27 d
  · exact no28 d
  · exact no29 d
  · exact no30 d
  · exact no31 d
  · exact no32 d
  · exact no33 d

end Six

theorem OG.Sa4b9063541ef110bd117d2b70e8eb133 : let I := Fin 6
let N := fun i : I => Finset.univ.erase i
let L := ([(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] : List (ℤ × ℤ))
let R := ([(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List (ℤ × ℤ))
∀ (x y : I → ℤ) (u v : I → I → ℤ),
let h := fun i => x i + y i
let k := fun i => 4 / x i - 32 / y i
let H := fun i j => u i j + v i j
let K := fun i j => 4 / u i j - 32 / v i j
let row := fun (t : I → I → ℤ) i => ∑ j ∈ N i, t i j
let marked := fun i => h i % 9 = 3
(∀ i, (x i,y i) ∈ L) →
Monotone (fun i => 65*x i + y i) →
(∀ i j, i ≠ j → (u i j,v i j) ∈ R ∧ u i j = u j i ∧ v i j = v j i) →
(∑ i, h i) = 36 →
(∀ i, h i + row H i = 27) →
(∑ i, (2*x i + row u i)) = 84 →
(∑ i, (2*k i + row K i)) = -396 →
(Finset.univ.filter marked).card = 6 →
(∀ i, let d := ((N i).filter (fun j => H i j % 9 = 0)).card
  if marked i then d = 1 ∨ d = 4 else d = 0 ∨ d = 3) →
(∀ i, ∃ z w : I → ℤ,
  (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h i + h j + H i j - 12) ∧
  (∑ j ∈ N i, z j) = 2*x i + h i + (∑ j, x j) + row u i - 22 ∧
  (∑ j ∈ N i, (8 / z j - 16 / w j)) = 2*k i + (∑ j, k j) + row K i + 93) →
False := by
  intro I N L R x y u v h k H K row marked mem sorted edge sh rh sx sk card ds tests
  have all : ∀ i, h i % 9 = 3 := by
    have hh : Finset.univ.filter marked = (Finset.univ : Finset I) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [card]; decide)
    intro i
    exact (Finset.mem_filter.mp (show i ∈ Finset.univ.filter marked by rw [hh]; simp)).2
  exact Six.done (a := fun i => (x i,y i)) (u := u) (v := v) mem sorted sh card
    (Six.toDegrees (fun i => (x i,y i)) u v all ds) ⟨edge,rh,sx,sk,tests⟩
