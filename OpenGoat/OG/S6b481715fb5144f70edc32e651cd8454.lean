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

def bits (t : I → List ℤ) (l : List I) : ℕ :=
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

lemma reached (t : I → List ℤ) (f : I → ℤ) (l : List I)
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

lemma Config.bound (c : Config a u v) (i : I) (p : Code)
    (ok : Filter) (ho : ∀ j ∈ N i, ok j (u i j,v i j) = true)
    (b : ℤ) (n : ℕ) (hn : 20 < b+n)
    (check : ∀ j : Fin n, test a i p fst ok (b+j.val) = false) :
    row u i < b := by
  by_contra! h
  have upper := c.cap i
  let j : Fin n := ⟨(row u i - b).toNat, by omega⟩
  have q := check j
  rw [show b + (j.val : ℤ) = row u i by dsimp [j]; omega] at q
  exact Bool.noConfusion (q.symm.trans (c.hit i p fst ok ho))

def A0 : I → P := ![(-1,-2),(-1,-2),(-1,-2),(-1,16),(-1,16),(-1,16)]
def A1 : I → P := ![(-4,1),(-1,-2),(-1,-2),(-1,16),(-1,16),(-1,16)]
def A2 : I → P := ![(-1,-2),(-1,-2),(-1,16),(-1,16),(2,4),(2,4)]
def A3 : I → P := ![(-4,-8),(-1,-2),(-1,16),(-1,16),(-1,16),(2,4)]
def A4 : I → P := ![(-4,1),(-4,1),(-1,-2),(-1,16),(-1,16),(-1,16)]
def A5 : I → P := ![(-4,1),(-1,-2),(-1,16),(-1,16),(2,4),(2,4)]
def A6 : I → P := ![(-1,-2),(-1,16),(2,4),(2,4),(2,4),(2,4)]
def A7 : I → P := ![(-1,16),(-1,16),(-1,16),(-1,16),(2,-32),(2,4)]
def A8 : I → P := ![(-4,-8),(-4,-8),(-1,16),(-1,16),(-1,16),(-1,16)]
def A9 : I → P := ![(-4,-8),(-4,1),(-1,16),(-1,16),(-1,16),(2,4)]
def A10 : I → P := ![(-4,1),(-4,1),(-4,1),(-1,16),(-1,16),(-1,16)]
def A11 : I → P := ![(-4,-8),(-1,16),(-1,16),(2,4),(2,4),(2,4)]
def A12 : I → P := ![(-4,1),(-4,1),(-1,16),(-1,16),(2,4),(2,4)]
def A13 : I → P := ![(-4,1),(-1,16),(2,4),(2,4),(2,4),(2,4)]
def A14 : I → P := ![(2,4),(2,4),(2,4),(2,4),(2,4),(2,4)]

def key (t : P) := 65*t.1 + t.2
def unmarked : I → P := ![(-4,-8),(-4,1),(-1,-2),(-1,16),(2,-32),(2,4)]
def tup (a : I → P) := (a 0, a 1, a 2, a 3, a 4, a 5)

lemma tup_inj {a b : I → P} (t : tup a = tup b) : a = b := by
  simp only [tup,Prod.mk.injEq] at t
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := t
  funext i
  fin_cases i <;> assumption

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 1024 in
lemma classify (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 0) :
    a = A0 ∨ a = A1 ∨ a = A2 ∨ a = A3 ∨ a = A4 ∨ a = A5 ∨ a = A6 ∨ a = A7 ∨ a = A8 ∨ a = A9 ∨ a = A10 ∨ a = A11 ∨ a = A12 ∨ a = A13 ∨ a = A14 := by
  have un (i : I) : ∃ t : I, a i = unmarked t := by
    have nd : h (a i) % 9 ≠ 3 := fun he => by
      have hh : i ∈ univ.filter (fun j => h (a j) % 9 = 3) := mem_filter.mpr ⟨mem_univ i,he⟩
      rw [card_eq_zero.mp hc] at hh
      simp at hh
    generalize he : a i = b
    have mb := mem i
    rw [he] at mb nd
    simp only [stars,List.mem_cons,List.not_mem_nil,or_false] at mb
    rcases mb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert nd <;> decide +kernel
  have table :
      ∀ i j : I, key (unmarked i) ≤ key (unmarked j) →
      ∀ l : I, key (unmarked j) ≤ key (unmarked l) →
      ∀ m : I, key (unmarked l) ≤ key (unmarked m) →
      ∀ n : I, key (unmarked m) ≤ key (unmarked n) →
      ∀ o : I, key (unmarked n) ≤ key (unmarked o) →
      h (unmarked i) + h (unmarked j) + h (unmarked l) +
        h (unmarked m) + h (unmarked n) + h (unmarked o) = 36 →
      (unmarked i,unmarked j,unmarked l,unmarked m,unmarked n,unmarked o) ∈
        [tup A0, tup A1, tup A2, tup A3, tup A4, tup A5, tup A6, tup A7, tup A8, tup A9, tup A10, tup A11, tup A12, tup A13, tup A14] := by
    decide +kernel
  choose t ht using un
  have pair (i j : I) (hij : i ≤ j) : key (unmarked (t i)) ≤ key (unmarked (t j)) := by
    rw [← ht, ← ht]
    exact mono hij
  have total : h (a 0) + h (a 1) + h (a 2) + h (a 3) + h (a 4) + h (a 5) = 36 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hs
  have d := table _ _ (pair 0 1 (by decide)) _ (pair 1 2 (by decide))
    _ (pair 2 3 (by decide)) _ (pair 3 4 (by decide)) _ (pair 4 5 (by decide))
    (by simpa only [← ht] using total)
  simp only [← ht, List.mem_cons,List.not_mem_nil,or_false] at d
  change tup a = tup A0 ∨ tup a = tup A1 ∨ tup a = tup A2 ∨ tup a = tup A3 ∨ tup a = tup A4 ∨ tup a = tup A5 ∨ tup a = tup A6 ∨ tup a = tup A7 ∨ tup a = tup A8 ∨ tup a = tup A9 ∨ tup a = tup A10 ∨ tup a = tup A11 ∨ tup a = tup A12 ∨ tup a = tup A13 ∨ tup a = tup A14 at d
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

/- In eleven of the fifteen multisets even one row is impossible.
   The first three coefficients combine the row sum identities, the
   fourth is zero and the last merely keeps the shifts nonnegative. -/
lemma no0 (d : Config A0 u v) : False :=
  d.exclude 0 ⟨1,-3,1,0,132⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no1 (d : Config A1 u v) : False :=
  d.exclude 3 ⟨4,-10,1,0,324⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no3 (d : Config A3 u v) : False :=
  d.exclude 0 ⟨1,-3,0,0,72⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no4 (d : Config A4 u v) : False :=
  d.exclude 0 ⟨1,-10,-1,0,216⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no7 (d : Config A7 u v) : False :=
  d.exclude 4 ⟨0,1,0,0,12⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no8 (d : Config A8 u v) : False :=
  d.exclude 0 ⟨0,1,0,0,12⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no9 (d : Config A9 u v) : False :=
  d.exclude 0 ⟨1,-3,0,0,72⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no10 (d : Config A10 u v) : False :=
  d.exclude 0 ⟨0,3,1,0,96⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no11 (d : Config A11 u v) : False :=
  d.exclude 0 ⟨5,-14,2,0,468⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no12 (d : Config A12 u v) : False :=
  d.exclude 0 ⟨2,-8,-1,0,228⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

lemma no13 (d : Config A13 u v) : False :=
  d.exclude 0 ⟨8,-19,-2,0,636⟩ anyEdge (fun _ _ => rfl) rfl (by decide +kernel)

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

/- The first four rows leave too much of the first-coordinate sum
   for the two remaining rows, even at their trivial upper bounds. -/
lemma no2 (d : Config A2 u v) : False := by
  have h0 := d.bound 0 ⟨50,-113,28,169,5600⟩ anyEdge (fun _ _ => rfl) 12 9
    (by decide) (by decide +kernel)
  have h1 := d.bound 1 ⟨50,-113,28,169,5600⟩ anyEdge (fun _ _ => rfl) 12 9
    (by decide) (by decide +kernel)
  have h2 := d.bound 2 ⟨59,-33,48,350,7000⟩ anyEdge (fun _ _ => rfl) 11 10
    (by decide) (by decide +kernel)
  have h3 := d.bound 3 ⟨59,-33,48,350,7000⟩ anyEdge (fun _ _ => rfl) 11 10
    (by decide) (by decide +kernel)
  have t := d.tx
  rw [expand, show (∑ i, (A2 i).1) = 0 by decide +kernel] at t
  have h4 := d.cap 4
  have h5 := d.cap 5
  omega

def atEdge (b : I) (e : P) (wanted : Bool) : Filter :=
  fun j p => if j = b then ((p == e) == wanted) else true

lemma Config.sym (d : Config a u v) (i j : I) (ne : i ≠ j) :
    (u i j,v i j) = (u j i,v j i) := by
  obtain ⟨_,x,y⟩ := d.edge i j ne
  rw [x,y]

/- Row 0 forces the label (2,16) at vertex 1. This in turn forces
   (-1,1) between 1 and 2, which row 2 rules out. -/
lemma no5 (d : Config A5 u v) : False := by
  have e01 : (u 0 1,v 0 1) = (2,16) := by
    by_contra hb
    refine d.exclude 0 ⟨53,-179,-48,0,7000⟩ (atEdge 1 (2,16) false) ?_ rfl (by decide +kernel)
    intro j _
    by_cases hj : j = 1
    · subst j; simp [atEdge,hb]
    · simp [atEdge,hj]
  have e10 := (d.sym 1 0 (by decide)).trans e01
  have e12 : (u 1 2,v 1 2) = (-1,1) := by
    by_contra hb
    refine d.exclude 1 ⟨13,-59,16,0,2200⟩
      (fun j e => atEdge 0 (2,16) true j e && atEdge 2 (-1,1) false j e) ?_ rfl (by decide +kernel)
    intro j _
    by_cases hj : j = 0
    · subst j; simp [atEdge,e10]
    by_cases hj' : j = 2
    · subst j; simp [atEdge,hb]
    · simp [atEdge,hj,hj']
  have e21 := (d.sym 2 1 (by decide)).trans e12
  refine d.exclude 2 ⟨18,-20,1,0,960⟩ (atEdge 1 (-1,1) true) ?_ rfl (by decide +kernel)
  intro j _
  by_cases hj : j = 1
  · subst j; simp [atEdge,e21]
  · simp [atEdge,hj]

def inner (x : W) := x 2 3 + x 2 4 + x 2 5 + x 3 4 + x 3 5 + x 4 5

lemma cut (x : W) (sym : ∀ i j, i ≠ j → x i j = x j i) :
    (∑ i, row x i) = 2*(row x 0 + row x 1 - x 0 1 + inner x) := by
  have rr (i : I) : row x i + x i i =
      x i 0 + x i 1 + x i 2 + x i 3 + x i 4 + x i 5 := by
    rw [← expand (x i)]
    exact sum_erase_add _ _ (mem_univ i)
  rw [expand]
  unfold inner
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

lemma parity {p q r s t w : P} (ep : p ∈ rim) (eq : q ∈ rim) (er : r ∈ rim)
    (es : s ∈ rim) (et : t ∈ rim) (ew : w ∈ rim)
    (big : 22 ≤ p.1 + q.1 + r.1 + s.1 + t.1 + w.1)
    (odd : h p + h q + h r + h s + h t + h w = 21) : False := by
  have bound : ∀ e ∈ rim, e.1 ≤ 4 ∧ (2 ≤ e.1 → h e % 2 = 0) := by decide +kernel
  have bp := bound p ep
  have bq := bound q eq
  have br := bound r er
  have bs := bound s es
  have bt := bound t et
  have bw := bound w ew
  have ap := bp.2 (by omega)
  have aq := bq.2 (by omega)
  have ar := br.2 (by omega)
  have as := bs.2 (by omega)
  have at' := bt.2 (by omega)
  have aw := bw.2 (by omega)
  omega

/- The two exceptional spokes meet at (-1,1). The six edges on
   the other four vertices have first-coordinate sum at least 22.
   This forces every first coordinate to be 2 or 4, so their h-sum
   is even. But the row identities give exactly 21. -/
lemma no6 (d : Config A6 u v) : False := by
  have ne : (u 1 0,v 1 0) ≠ (4,2) := by
    intro he
    refine d.exclude 1 ⟨14,-11,1,0,700⟩ (atEdge 0 (4,2) true) ?_ rfl (by decide +kernel)
    intro j _
    by_cases hj : j = 0
    · subst j; simp [atEdge,he]
    · simp [atEdge,hj]
  have e : (u 0 1,v 0 1) = (-1,1) := by
    have ne' : (u 0 1,v 0 1) ≠ (4,2) := by rwa [d.sym 0 1 (by decide)]
    by_contra hb
    refine d.exclude 0 ⟨2,22,-17,0,1400⟩
      (fun j e => atEdge 1 (-1,1) false j e && atEdge 1 (4,2) false j e)
      ?_ rfl (by decide +kernel)
    intro j _
    by_cases hj : j = 1
    · subst j; simp [atEdge,ne',hb]
    · simp [atEdge,hj]
  have h0 : row u 0 < 9 := by
    refine d.bound 0 ⟨4,-115,17,417,4300⟩ (atEdge 1 (-1,1) true) ?_ 9 12
      (by decide) (by decide +kernel)
    intro j _
    by_cases hj : j = 1
    · subst j; simp [atEdge,e]
    · simp [atEdge,hj]
  have h1 := d.bound 1 ⟨194,-24,197,1574,26000⟩ anyEdge (fun _ _ => rfl) 6 15
    (by decide) (by decide +kernel)
  have ex : u 0 1 = -1 := congrArg Prod.fst e
  have tx := d.tx
  rw [cut u (fun i j ne => (d.edge i j ne).2.1), show (∑ i, (A6 i).1) = 6 by decide +kernel,
    ex] at tx
  have big : 22 ≤ inner u := by omega
  have sh : ∀ i j, i ≠ j → onRow u v h i j = onRow u v h j i :=
    fun i j ne => congrArg h (d.sym i j ne)
  have eh : onRow u v h 0 1 = 0 := by
    change h (u 0 1,v 0 1) = 0
    rw [e]; decide
  have th := d.th
  rw [cut _ sh, show (∑ i, h (A6 i)) = 36 by decide +kernel, eh] at th
  have r0 := d.sumH 0
  have r1 := d.sumH 1
  rw [show h (A6 0) = -3 by decide +kernel] at r0
  rw [show h (A6 1) = 15 by decide +kernel] at r1
  have odd : inner (onRow u v h) = 21 := by omega
  exact parity (d.edge 2 3 (by decide)).1 (d.edge 2 4 (by decide)).1 (d.edge 2 5 (by decide)).1
    (d.edge 3 4 (by decide)).1 (d.edge 3 5 (by decide)).1 (d.edge 4 5 (by decide)).1 big odd

/- The constant spoke case. The score of a row is either at most
   58 or exactly 65. Six such scores cannot sum to 384. -/
def high : Code := ⟨31,-2,-6,1920,61431⟩

set_option maxHeartbeats 1500000 in
lemma gaps : ∀ i : I, ∀ b : Fin 117, (59:ℤ)+b.val ≠ 65 →
    test A14 i high score anyEdge (59 + b.val) = false := by
  decide +kernel

lemma score_gap (d : Config A14 u v) (i : I) :
    row (onRow u v score) i ≤ 58 ∨ row (onRow u v score) i = 65 := by
  by_cases he : row (onRow u v score) i = 65
  · exact Or.inr he
  left
  by_contra! h
  have cap := d.max i score 35 (by decide +kernel)
  let b : Fin 117 := ⟨(row (onRow u v score) i - 59).toNat, by omega⟩
  have eb : 59 + (b.val : ℤ) = row (onRow u v score) i := by dsimp [b]; omega
  have g := gaps i b (by rwa [eb])
  rw [eb] at g
  exact Bool.noConfusion (g.symm.trans (d.hit i high score anyEdge (fun _ _ => rfl)))

lemma no14 (d : Config A14 u v) : False := by
  have tx := d.tx
  have tk := d.tk
  rw [show (∑ i, (A14 i).1) = 12 by decide +kernel] at tx
  rw [show (∑ i, k (A14 i)) = -36 by decide +kernel] at tk
  have st : (∑ i, row (onRow u v score) i) = 384 := by
    have r (i : I) : row (onRow u v score) i = row u i - row (onRow u v k) i :=
      sum_sub_distrib (u i) (onRow u v k i)
    simp only [r, sum_sub_distrib, tx, tk]
    decide
  rw [expand] at st
  have h0 := score_gap d 0
  have h1 := score_gap d 1
  have h2 := score_gap d 2
  have h3 := score_gap d 3
  have h4 := score_gap d 4
  have h5 := score_gap d 5
  omega

lemma done (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 0)
    (d : Config a u v) : False := by
  rcases classify mem mono hs hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no0 d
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

end Six

theorem OG.S6b481715fb5144f70edc32e651cd8454 : let I := Fin 6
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
(Finset.univ.filter marked).card = 0 →
(∀ i, let d := ((N i).filter (fun j => H i j % 9 = 0)).card
  if marked i then d = 1 ∨ d = 4 else d = 0 ∨ d = 3) →
(∀ i, ∃ z w : I → ℤ,
  (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h i + h j + H i j - 12) ∧
  (∑ j ∈ N i, z j) = 2*x i + h i + (∑ j, x j) + row u i - 22 ∧
  (∑ j ∈ N i, (8 / z j - 16 / w j)) = 2*k i + (∑ j, k j) + row K i + 93) →
False := by
  intro I N L R x y u v h k H K row marked mem sorted edge sh rh sx sk card _ tests
  exact Six.done (a := fun i => (x i,y i)) (u := u) (v := v) mem sorted sh card
    ⟨edge,rh,sx,sk,tests⟩
