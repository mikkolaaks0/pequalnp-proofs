import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose

/- The unique unmarked vertex is the centre. Its six incident
   labels can be put in increasing order. The number in residue 3
   is 0, 3 or 6. The three branches below use only the six triangle
   tests at the centre, plus the edge totals and symmetry.

   Each numerical certificate is checked in the kernel. A projection
   need not distinguish different assignments. A missing bit alone
   is enough to rule out the proposed sum. In the mixed branch the
   row certificates use opposite transfers at the two ends of an edge,
   so that their total is still twice the undirected weight. -/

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

def atEdge (b : I) (e : P) (wanted : Bool) : Filter :=
  fun j p => if j = b then ((p == e) == wanted) else true

lemma Config.sym (d : Config a u v) (i j : I) (ne : i ≠ j) :
    (u i j,v i j) = (u j i,v j i) := by
  obtain ⟨_,x,y⟩ := d.edge i j ne
  rw [x,y]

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

/- The fourth statistic can charge an edge differently at its two
   endpoints. The transfer is antisymmetric and cancels in the sum. -/
abbrev Cost := I → I → P → ℤ
def tab (u v : W) (g : Cost) : W := fun i j => g i j (u i j,v i j)

def costs (a : I → P) (i : I) (p : Code) (g : Cost) (ok : Filter) (j : I) :=
  options (h (a i) + h (a j)) p (g i j) (ok j)

def trial (a : I → P) (i : I) (p : Code) (g : Cost) (ok : Filter) (r : ℤ) : Bool :=
  let t := costs a i p g ok
  let l := adj i
  (!(l.all fun j => (t j).all fun q => decide (0 ≤ q))) ||
    (bits t l).testBit (target a i p r).toNat

lemma Config.charged (c : Config a u v) (i : I) (p : Code) (g : Cost)
    (ok : Filter) (ho : ∀ j ∈ N i, ok j (u i j,v i j) = true) :
    trial a i p g ok (row (tab u v g) i) = true := by
  obtain ⟨z,w,tr,sz,sw⟩ := c.tri i
  let f := fun j => phi p (onRow u v h i j) (z j - u i j)
    (8 / z j - 16 / w j - onRow u v k i j) (tab u v g i j)
  have hm : ∀ j ∈ adj i, f j ∈ costs a i p g ok j := by
    intro j hj
    have hn := (adj_mem i j).mp hj
    obtain ⟨hz,hw,eq⟩ := tr j hn
    exact option_mem (c.edge i j (mem_erase.mp hn).1.symm).1 (ho j hn) hz hw eq p (g i j)
  have st : ((adj i).map f).sum = target a i p (row (tab u v g) i) := by
    have sc : (N i).card = 5 := (show ∀ b : I, (N b).card = 5 by decide +kernel) i
    have sh := c.sumH i
    unfold row at sh sz sw
    rw [adj_sum]
    simp only [f, phi, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      sum_const, sc, nsmul_eq_mul, Nat.cast_ofNat, sz, sw, target, row]
    rw [show (∑ j ∈ N i, onRow u v h i j) = 27 - h (a i) by omega]
    ring
  unfold trial
  dsimp only
  rw [Bool.or_eq_true]
  by_cases hn : ((adj i).all fun j => (costs a i p g ok j).all fun q => decide (0 ≤ q)) = true
  · right
    simp only [List.all_eq_true, decide_eq_true_eq] at hn
    have hb := (reached _ _ _ hm hn).2
    rwa [st] at hb
  · left; simp [hn]

structure Line where
  cut : ℤ
  low : ℤ
  code : Code

structure Certificate where
  g : P → ℤ
  transfer : P → P → P → ℤ
  limit : ℤ
  base : ℤ
  globalCode : Code
  lines : I → Line

def cost (a : I → P) (c : Certificate) : Cost :=
  fun i j e => c.g e + c.transfer (a i) (a j) e - c.transfer (a j) (a i) e

lemma neutral (d : Config a u v) (c : Certificate) :
    (∑ i, row (tab u v (cost a c)) i) = 2 * weight u v c.g := by
  let Z := fun i j => c.transfer (a i) (a j) (u i j,v i j)
  let W' := fun i j => Z j i
  have eq (i : I) : row (tab u v (cost a c)) i =
      row (onRow u v c.g) i + row Z i - row W' i := by
    unfold row
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have e := d.sym j i (mem_erase.mp hj).1
    simp only [tab,cost,onRow,W',Z,e]
  have sums (i : I) : row Z i + Z i i = ∑ j, Z i j := sum_erase_add _ _ (mem_univ i)
  have sumt (i : I) : row W' i + Z i i = ∑ j, Z j i :=
    sum_erase_add _ (fun j => Z j i) (mem_univ i)
  have e : (∑ i, (row Z i + Z i i)) = ∑ i, (row W' i + Z i i) := by
    simp_rw [sums,sumt]
    exact sum_comm
  rw [sum_add_distrib, sum_add_distrib] at e
  simp only [eq, sum_sub_distrib, sum_add_distrib, d.twice]
  omega

def validRow (a : I → P) (c : Certificate) (ok : I → Filter) (i : I) : Bool :=
  let l := c.lines i
  decide (∀ j : I, ∀ e ∈ rim, l.low ≤ cost a c i j e) &&
    decide (∀ n : Fin (l.cut-5*l.low).toNat,
      trial a i l.code (cost a c) (ok i) (5*l.low+n.val) = false)

def valid (a : I → P) (c : Certificate) (ok : I → Filter) : Bool :=
  decide (∀ e ∈ rim, c.g e ≤ c.limit) &&
  decide (∀ n : Fin (15*c.limit-c.base+1).toNat,
    allTest a c.globalCode c.g (c.base+n.val) = false) &&
  decide (∀ i : I, validRow a c ok i = true) &&
  decide (2*c.base - 1 ≤ ∑ i, (c.lines i).cut)

lemma validated (d : Config a u v) (hs : (∑ i, h (a i)) = 36)
    (c : Certificate) (ok : I → Filter) (ho : ∀ i j, j ∈ N i → ok i j (u i j,v i j) = true)
    (checked : valid a c ok = true) : False := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨mx,gb⟩,rows⟩,gap⟩ := checked
  have cap : weight u v c.g ≤ 15*c.limit := by
    have t : (∑ i, row (onRow u v c.g) i) ≤ ∑ _i : I, (5:ℤ)*c.limit :=
      sum_le_sum fun i _ => d.max i c.g c.limit mx
    have ct : (∑ _i : I, (5:ℤ)*c.limit) = 30*c.limit := by
      rw [expand]; ring
    rw [d.twice,ct] at t
    omega
  have strict : weight u v c.g < c.base := by
    by_contra! h
    let j : Fin (15*c.limit-c.base+1).toNat := ⟨(weight u v c.g-c.base).toNat, by omega⟩
    have z := gb j
    rw [show c.base + (j.val : ℤ) = weight u v c.g by dsimp [j]; omega] at z
    exact Bool.noConfusion (z.symm.trans (d.all_hit hs _ _))
  have total : (∑ i, (c.lines i).cut) ≤ ∑ i, row (tab u v (cost a c)) i := by
    refine sum_le_sum fun i _ => ?_
    have q := rows i
    simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨bound, ex⟩ := q
    have floor : 5*(c.lines i).low ≤ row (tab u v (cost a c)) i := by
      calc
        _ = ∑ _j ∈ N i, (c.lines i).low := by
          have sc := (show ∀ l : I, (N l).card = 5 by decide +kernel) i
          simp [sum_const,sc]
        _ ≤ _ := sum_le_sum fun j hj => bound j _ (d.edge i j (mem_erase.mp hj).1.symm).1
    by_contra! h
    let j : Fin ((c.lines i).cut-5*(c.lines i).low).toNat :=
      ⟨(row (tab u v (cost a c)) i - 5*(c.lines i).low).toNat, by omega⟩
    have z := ex j
    rw [show 5*(c.lines i).low + (j.val : ℤ) = row (tab u v (cost a c)) i
      by dsimp [j]; omega] at z
    exact Bool.noConfusion (z.symm.trans (d.charged i _ _ (ok i) (ho i)))
  rw [neutral d] at total
  omega

def shared (f : P → Bool) (i j : I) (e : P) :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then f e else true

lemma restricted (d : Config a u v) (hs : (∑ i, h (a i)) = 36)
    (c : Certificate) (f : P → Bool) (hf : f (u 0 1,v 0 1) = true)
    (chk : valid a c (shared f) = true) : False := by
  refine validated d hs c _ ?_ chk
  intro i j _
  unfold shared
  split
  · next t =>
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hf
      · rwa [d.sym 1 0 (by decide)]
  · rfl

def splitA (e : P) := decide (e = (-4,4))
def splitB (e : P) := decide (e ∈ ([(-1,1),(-1,-8),(2,16)] : List P))
def splitC (e : P) := !(splitA e || splitB e)

namespace NoneMarked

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

end NoneMarked

namespace AllMarked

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

end AllMarked

namespace Mixed

def key (t : P) := 65*t.1 + t.2
def tags : Fin 12 → P := ![(-4,-8),(-4,1),(-2,-4),(-2,32),(-1,-2),(-1,16),(1,-16),(1,2),(2,-32),(2,4),(4,-1),(4,8)]
def tup (a : I → P) := (a 0, a 1, a 2, a 3, a 4, a 5)

lemma tup_inj {a b : I → P} (t : tup a = tup b) : a = b := by
  simp only [tup,Prod.mk.injEq] at t
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := t
  funext i
  fin_cases i <;> assumption

structure LocalTest where
  tags : I → P
  pos : I
  code : Code

def quick (s : LocalTest) : Bool :=
  decide (s.code.D = 0) && !test s.tags s.pos s.code fst anyEdge 0

def rows0 : List LocalTest := [
  ⟨![(-2,32),(-1,-2),(-1,-2),(1,2),(1,2),(2,4)],0,⟨0,2,-3,0,90⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(1,2),(1,2),(4,-1)],5,⟨9,-41,10,0,611⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,-2),(-1,16),(1,2),(1,2)],0,⟨1,-7,0,0,84⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(1,2),(1,2),(2,4)],1,⟨5,-14,4,0,287⟩⟩,
  ⟨![(-2,32),(-1,16),(-1,16),(1,2),(1,2),(2,-32)],0,⟨4,-12,1,0,195⟩⟩,
  ⟨![(-4,-8),(-1,16),(-1,16),(1,2),(1,2),(4,8)],0,⟨3,-19,0,0,152⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(-1,16),(1,2),(1,2)],0,⟨2,-20,3,0,212⟩⟩,
  ⟨![(-4,-8),(-2,32),(1,2),(1,2),(2,4),(2,4)],0,⟨0,-13,3,0,178⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(1,2),(1,2),(2,4)],2,⟨4,-4,1,0,173⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,16),(1,-16),(1,2),(2,4)],0,⟨1,-5,3,0,170⟩⟩]

def rows10 : List LocalTest := [
  ⟨![(-1,16),(-1,16),(-1,16),(1,-16),(1,2),(4,-1)],3,⟨11,-43,9,0,351⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,16),(-1,16),(1,-16),(1,2)],0,⟨5,-10,3,0,181⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,16),(1,-16),(1,2),(2,4)],1,⟨5,-8,4,0,252⟩⟩,
  ⟨![(-2,32),(1,-16),(1,2),(2,4),(2,4),(2,4)],0,⟨2,-5,1,0,109⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,-2),(-1,-2),(1,2),(4,8)],0,⟨1,20,-4,0,108⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(-1,-2),(-1,16),(1,2)],1,⟨5,-5,3,0,234⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,-2),(1,2),(2,4),(4,-1)],0,⟨3,-11,2,0,190⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(-1,-2),(1,2),(4,8)],1,⟨5,1,0,0,184⟩⟩,
  ⟨![(-2,-4),(-1,-2),(-1,16),(-1,16),(1,2),(4,8)],0,⟨13,-46,8,0,415⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(1,2),(4,-1),(4,-1)],0,⟨5,-11,4,0,185⟩⟩]

def rows20 : List LocalTest := [
  ⟨![(-1,-2),(-1,16),(1,2),(2,4),(4,-1),(4,8)],4,⟨6,-8,9,0,512⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(-1,-2),(-1,16),(1,2)],2,⟨4,-10,1,0,185⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,-2),(-1,16),(1,2),(4,-1)],0,⟨3,12,-2,0,186⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(1,2),(2,4),(2,4)],1,⟨2,-10,5,0,331⟩⟩,
  ⟨![(-2,32),(-2,32),(-1,-2),(1,2),(2,-32),(2,4)],0,⟨5,-13,3,0,345⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(1,2),(2,4),(4,-1)],1,⟨3,2,3,0,112⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,-2),(1,2),(2,4),(4,8)],0,⟨1,-6,1,0,69⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(-2,32),(-1,-2),(1,2)],0,⟨5,-17,3,0,209⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(-1,-2),(1,2),(4,8)],2,⟨5,-7,0,0,222⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-1,16),(-1,16),(-1,16),(1,2)],0,⟨5,-17,1,0,127⟩⟩]

def rows30 : List LocalTest := [
  ⟨![(-2,-4),(-1,16),(-1,16),(1,2),(2,4),(4,-1)],0,⟨22,-29,32,0,1140⟩⟩,
  ⟨![(-2,32),(-1,16),(-1,16),(1,2),(2,-32),(4,-1)],0,⟨4,1,3,0,198⟩⟩,
  ⟨![(-4,1),(-1,16),(-1,16),(1,2),(4,-1),(4,-1)],4,⟨3,-5,5,0,239⟩⟩,
  ⟨![(-4,-8),(-1,16),(-1,16),(1,2),(4,-1),(4,8)],0,⟨1,-17,4,0,213⟩⟩,
  ⟨![(-1,16),(1,2),(2,4),(2,4),(4,-1),(4,-1)],2,⟨58,295,53,0,4236⟩⟩,
  ⟨![(-2,32),(-1,16),(1,2),(2,-32),(2,4),(4,8)],0,⟨5,8,5,0,270⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,32),(-1,16),(1,2),(2,4)],0,⟨1,-16,2,0,156⟩⟩,
  ⟨![(-4,-8),(-1,16),(1,2),(2,4),(4,8),(4,8)],0,⟨34,-319,63,0,3717⟩⟩,
  ⟨![(-4,-8),(-2,32),(-2,32),(-1,16),(1,2),(2,-32)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,-4),(-2,32),(-1,16),(1,2)],3,⟨3,-10,2,0,199⟩⟩]

def rows40 : List LocalTest := [
  ⟨![(-4,-8),(-4,1),(-2,32),(-1,16),(1,2),(4,-1)],0,⟨3,17,-5,0,374⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(-1,16),(1,2),(4,8)],0,⟨0,15,-4,0,309⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(1,2),(2,4),(2,4)],2,⟨12,-43,0,0,776⟩⟩,
  ⟨![(-4,-8),(-2,32),(1,2),(2,4),(2,4),(4,-1)],0,⟨1,-6,1,0,69⟩⟩,
  ⟨![(-4,1),(-2,32),(-2,32),(1,2),(2,-32),(2,4)],1,⟨4,-6,1,0,219⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(1,2),(2,4),(4,-1)],2,⟨5,-5,2,0,214⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(1,2),(2,4),(4,8)],0,⟨1,11,-2,0,162⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-4,1),(-2,32),(-2,32),(1,2)],0,⟨2,16,-5,0,199⟩⟩,
  ⟨![(-4,1),(-4,1),(-4,1),(-2,32),(1,2),(4,8)],3,⟨4,-1,0,0,150⟩⟩,
  ⟨![(-2,32),(-1,16),(-1,16),(1,-16),(1,-16),(2,4)],0,⟨3,-20,4,0,317⟩⟩]

def rows50 : List LocalTest := [
  ⟨![(-2,32),(-2,32),(-1,-2),(-1,-2),(-1,-2),(1,-16)],0,⟨4,-10,3,0,273⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,-2),(-1,16),(1,-16),(4,8)],0,⟨5,2,4,0,252⟩⟩,
  ⟨![(-4,1),(-2,32),(-2,32),(-1,-2),(-1,-2),(1,-16)],1,⟨1,-13,3,0,232⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(-1,16),(-1,16),(1,-16)],1,⟨3,5,5,0,274⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,16),(1,-16),(2,4),(4,-1)],0,⟨3,-11,2,0,190⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(-1,16),(1,-16),(4,8)],1,⟨4,-15,2,0,228⟩⟩,
  ⟨![(-2,32),(-1,-2),(1,-16),(2,4),(2,4),(4,8)],0,⟨5,-1,0,0,188⟩⟩,
  ⟨![(-4,-8),(-2,32),(-2,32),(-1,-2),(1,-16),(2,4)],0,⟨2,17,0,0,228⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(-2,32),(-1,-2),(1,-16)],2,⟨5,-13,0,0,336⟩⟩,
  ⟨![(-2,-4),(-1,16),(-1,16),(-1,16),(1,-16),(4,8)],0,⟨3,11,-2,0,138⟩⟩]

def rows60 : List LocalTest := [
  ⟨![(-1,16),(-1,16),(-1,16),(1,-16),(4,-1),(4,-1)],3,⟨5,-16,5,0,168⟩⟩,
  ⟨![(-1,16),(-1,16),(1,-16),(2,4),(4,-1),(4,8)],4,⟨3,-11,4,0,236⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(-1,16),(-1,16),(1,-16)],2,⟨2,-11,1,0,161⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,16),(-1,16),(1,-16),(4,-1)],0,⟨2,-8,1,0,81⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,16),(1,-16),(2,4),(2,4)],1,⟨5,-7,2,0,230⟩⟩,
  ⟨![(-1,16),(1,-16),(2,4),(2,4),(4,8),(4,8)],0,⟨22,-355,-49,0,4224⟩⟩,
  ⟨![(-2,32),(-2,32),(-1,16),(1,-16),(2,-32),(2,4)],0,⟨5,-6,3,0,261⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,16),(1,-16),(2,4),(4,-1)],1,⟨4,-13,2,0,242⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,16),(1,-16),(2,4),(4,8)],0,⟨5,-14,5,0,281⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(-2,32),(-1,16),(1,-16)],0,⟨2,-8,5,0,248⟩⟩]

def rows70 : List LocalTest := [
  ⟨![(-4,1),(-4,1),(-2,32),(-1,16),(1,-16),(4,8)],2,⟨5,-6,2,0,216⟩⟩,
  ⟨![(-2,32),(1,-16),(2,4),(2,4),(2,4),(4,-1)],0,⟨5,-6,1,0,225⟩⟩,
  ⟨![(-4,1),(-2,32),(1,-16),(2,4),(2,4),(4,8)],1,⟨13,46,0,0,708⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(-2,32),(1,-16),(2,4)],0,⟨4,-11,3,0,182⟩⟩,
  ⟨![(-4,1),(-4,1),(-4,1),(-2,32),(-2,32),(1,-16)],3,⟨5,-19,5,0,423⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,-2),(-1,-2),(4,-1),(4,8)],0,⟨4,-5,4,0,194⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(-1,-2),(-1,16),(4,-1)],1,⟨5,-20,3,0,350⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(4,-1),(4,8),(4,8)],0,⟨10,-11,4,0,200⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(-1,-2),(2,4),(4,8)],1,⟨2,-10,3,0,241⟩⟩,
  ⟨![(-2,32),(-1,-2),(-1,-2),(2,4),(4,-1),(4,-1)],0,⟨5,7,1,0,205⟩⟩]

def rows80 : List LocalTest := [
  ⟨![(-2,32),(-2,32),(-1,-2),(-1,-2),(2,-32),(4,8)],0,⟨4,5,5,0,209⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,32),(-2,32),(-1,-2),(-1,-2)],0,⟨3,-17,0,0,204⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(-1,-2),(4,-1),(4,8)],1,⟨3,17,4,0,212⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,-2),(-1,-2),(4,8),(4,8)],0,⟨5,17,-2,0,258⟩⟩,
  ⟨![(-2,-4),(-1,-2),(-1,16),(-1,16),(4,-1),(4,8)],0,⟨4,-17,5,0,209⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(4,-1),(4,-1)],0,⟨1,-1,-4,0,242⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(-1,-2),(-1,16),(2,4)],2,⟨1,-13,3,0,268⟩⟩,
  ⟨![(-2,-4),(-1,-2),(-1,16),(2,4),(4,8),(4,8)],0,⟨23,-137,28,0,1289⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(4,-1),(4,-1),(4,8)],0,⟨5,-4,3,0,151⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-1,-2),(-1,16),(2,-32)],1,⟨5,3,4,0,252⟩⟩]

def rows90 : List LocalTest := [
  ⟨![(-2,32),(-1,-2),(-1,16),(2,-32),(4,8),(4,8)],0,⟨5,16,5,0,289⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(-1,-2),(-1,16),(4,-1)],2,⟨4,-18,3,0,327⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,32),(-1,-2),(-1,16),(4,8)],0,⟨5,-12,3,0,189⟩⟩,
  ⟨![(-4,-8),(-2,32),(-1,-2),(-1,16),(4,-1),(4,-1)],0,⟨3,-3,2,0,105⟩⟩,
  ⟨![(-4,-8),(-1,-2),(-1,16),(4,8),(4,8),(4,8)],0,⟨1,14,-4,0,302⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,-2),(2,4),(2,4),(4,-1)],1,⟨5,1,1,0,184⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(4,-1),(4,8),(4,8)],3,⟨10,5,12,0,673⟩⟩,
  ⟨![(-2,32),(-2,32),(-1,-2),(2,-32),(2,4),(4,-1)],0,⟨5,14,4,0,240⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(-1,-2),(2,4),(4,8)],2,⟨5,-14,2,0,286⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,-2),(2,4),(4,-1),(4,-1)],1,⟨0,-2,1,0,53⟩⟩]

def rows100 : List LocalTest := [
  ⟨![(-4,-8),(-2,32),(-1,-2),(2,4),(4,-1),(4,8)],0,⟨3,-5,4,0,197⟩⟩,
  ⟨![(-4,1),(-2,32),(-2,32),(-1,-2),(2,-32),(4,8)],1,⟨5,-13,4,0,348⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,-4),(-2,32),(-2,32),(-1,-2)],0,⟨4,15,-3,0,201⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(-2,32),(-1,-2),(4,-1)],0,⟨2,19,-3,0,216⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(-1,-2),(4,-1),(4,8)],2,⟨1,-7,3,0,172⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(-1,-2),(4,8),(4,8)],0,⟨1,-10,2,0,127⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-1,16),(-1,16),(-1,16),(4,-1)],0,⟨1,-10,3,0,115⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-1,16),(-1,16),(2,4),(4,8)],0,⟨18,-125,25,0,1154⟩⟩,
  ⟨![(-2,-4),(-1,16),(-1,16),(2,4),(4,-1),(4,-1)],0,⟨3,-12,4,0,153⟩⟩,
  ⟨![(-2,-4),(-2,32),(-1,16),(-1,16),(2,-32),(4,8)],1,⟨2,-10,5,0,331⟩⟩]

def rows110 : List LocalTest := [
  ⟨![(-2,32),(-1,16),(-1,16),(2,-32),(4,-1),(4,-1)],0,⟨5,-11,5,0,270⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(4,8),(4,8),(4,8)],2,⟨0,0,1,0,15⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,-4),(-2,32),(-1,16),(-1,16)],0,⟨3,19,-4,0,337⟩⟩,
  ⟨![(-4,1),(-2,-4),(-1,16),(-1,16),(4,-1),(4,8)],1,⟨20,137,-24,0,2244⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-1,16),(-1,16),(4,8),(4,8)],0,⟨5,-29,1,0,220⟩⟩,
  ⟨![(-4,1),(-1,16),(-1,16),(4,-1),(4,-1),(4,-1)],3,⟨4,-1,5,0,226⟩⟩,
  ⟨![(-4,-8),(-1,16),(-1,16),(4,-1),(4,-1),(4,8)],0,⟨2,-3,4,0,132⟩⟩,
  ⟨![(-2,-4),(-1,16),(2,4),(2,4),(4,-1),(4,8)],4,⟨4,-5,5,0,287⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(4,-1),(4,-1),(4,-1)],0,⟨3,-8,4,0,209⟩⟩,
  ⟨![(-2,32),(-1,16),(2,-32),(2,4),(4,-1),(4,8)],0,⟨2,-3,5,0,162⟩⟩]

def rows120 : List LocalTest := [
  ⟨![(-4,1),(-2,-4),(-2,-4),(-2,32),(-1,16),(2,4)],3,⟨5,-8,2,0,238⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,32),(-1,16),(2,4),(4,-1)],0,⟨3,10,-3,0,223⟩⟩,
  ⟨![(-4,1),(-1,16),(2,4),(4,-1),(4,-1),(4,8)],3,⟨9,-1,4,0,244⟩⟩,
  ⟨![(-4,-8),(-1,16),(2,4),(4,-1),(4,8),(4,8)],0,⟨5,19,-9,0,592⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(-2,32),(-1,16),(2,-32)],2,⟨5,-6,3,0,261⟩⟩,
  ⟨![(-4,-8),(-2,32),(-2,32),(-1,16),(2,-32),(4,-1)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-4,1),(-2,32),(-1,16),(2,-32),(4,8),(4,8)],1,⟨5,-19,4,0,337⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,-4),(-2,32),(-1,16),(4,-1)],3,⟨1,-17,4,0,353⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,-4),(-2,32),(-1,16),(4,8)],0,⟨2,-13,2,0,142⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(-1,16),(4,-1),(4,-1)],0,⟨4,13,-5,0,346⟩⟩]

def rows130 : List LocalTest := [
  ⟨![(-4,-8),(-4,-8),(-2,32),(-1,16),(4,-1),(4,8)],0,⟨0,-11,1,0,114⟩⟩,
  ⟨![(-4,-8),(-4,1),(-1,16),(4,8),(4,8),(4,8)],0,⟨11,-49,13,0,678⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(2,4),(2,4),(2,4)],2,⟨5,-7,4,0,265⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(4,-1),(4,-1),(4,8)],3,⟨4,0,5,0,282⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(2,-32),(2,4),(2,4)],1,⟨5,-19,5,0,430⟩⟩,
  ⟨![(-2,32),(2,-32),(2,4),(2,4),(4,8),(4,8)],0,⟨4,-5,3,0,175⟩⟩,
  ⟨![(-4,1),(-2,-4),(-2,32),(2,4),(2,4),(4,-1)],2,⟨5,-18,5,0,420⟩⟩,
  ⟨![(-4,-8),(-2,-4),(-2,32),(2,4),(2,4),(4,8)],0,⟨3,-35,7,0,443⟩⟩,
  ⟨![(-4,-8),(-2,32),(2,4),(2,4),(4,-1),(4,-1)],0,⟨5,-9,2,0,135⟩⟩,
  ⟨![(-4,-8),(2,4),(2,4),(4,8),(4,8),(4,8)],0,⟨2,-26,11,0,315⟩⟩]

def rows140 : List LocalTest := [
  ⟨![(-2,32),(-2,32),(-2,32),(2,-32),(2,-32),(2,4)],0,⟨5,3,5,0,195⟩⟩,
  ⟨![(-4,1),(-2,32),(-2,32),(2,-32),(2,4),(4,-1)],1,⟨1,-1,3,0,112⟩⟩,
  ⟨![(-4,-8),(-2,32),(-2,32),(2,-32),(2,4),(4,8)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,-4),(-2,32),(-2,32),(2,4)],0,⟨1,-14,5,0,269⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,-4),(-2,32),(2,4),(4,8)],3,⟨5,-7,0,0,236⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(2,4),(4,-1),(4,-1)],2,⟨4,-4,3,0,167⟩⟩,
  ⟨![(-4,-8),(-4,1),(-2,32),(2,4),(4,-1),(4,8)],0,⟨1,-17,5,0,281⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(2,4),(4,8),(4,8)],0,⟨1,-16,4,0,235⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-2,32),(-2,32),(-2,32),(2,-32)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-4,1),(-4,1),(-2,32),(-2,32),(2,-32),(4,8)],2,⟨4,-3,2,0,186⟩⟩]

def rows150 : List LocalTest := [
  ⟨![(-4,-8),(-4,1),(-4,1),(-2,-4),(-2,32),(-2,32)],0,⟨0,-19,-1,0,246⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-4,1),(-2,32),(-2,32),(4,-1)],0,⟨3,11,-2,0,144⟩⟩,
  ⟨![(-4,-8),(-4,-8),(-4,-8),(-2,32),(-2,32),(4,8)],0,⟨2,13,-1,0,177⟩⟩,
  ⟨![(-4,1),(-4,1),(-4,1),(-2,32),(4,-1),(4,8)],3,⟨5,-7,2,0,210⟩⟩,
  ⟨![(-4,-8),(-4,1),(-4,1),(-2,32),(4,8),(4,8)],0,⟨2,-17,1,0,186⟩⟩]

def singles := rows0 ++ rows10 ++ rows20 ++ rows30 ++ rows40 ++ rows50 ++ rows60 ++ rows70 ++ rows80 ++ rows90 ++ rows100 ++ rows110 ++ rows120 ++ rows130 ++ rows140 ++ rows150

def other : List (I → P) := [
  ![(-1,-2),(-1,16),(-1,16),(1,2),(1,2),(1,2)],
  ![(-4,1),(-1,16),(-1,16),(1,2),(1,2),(1,2)],
  ![(-1,16),(1,2),(1,2),(1,2),(2,4),(2,4)],
  ![(-1,16),(-1,16),(-1,16),(1,-16),(1,2),(1,2)],
  ![(-1,-2),(-1,16),(1,2),(1,2),(2,4),(4,8)],
  ![(-2,-4),(-1,16),(-1,16),(1,2),(1,2),(2,4)],
  ![(-4,1),(-1,16),(-1,16),(1,2),(1,2),(4,-1)],
  ![(-1,16),(1,2),(1,2),(2,4),(2,4),(4,-1)],
  ![(-4,1),(-1,16),(1,2),(1,2),(2,4),(4,8)],
  ![(1,2),(1,2),(2,4),(2,4),(2,4),(4,8)],
  ![(-1,16),(-1,16),(1,-16),(1,2),(2,4),(4,8)],
  ![(-1,-2),(-1,-2),(-1,16),(1,2),(4,8),(4,8)],
  ![(-4,1),(-1,-2),(-1,16),(1,2),(4,8),(4,8)],
  ![(-1,-2),(1,2),(2,4),(2,4),(4,8),(4,8)],
  ![(-4,1),(-2,-4),(-1,16),(-1,16),(1,2),(4,8)],
  ![(-2,-4),(-1,16),(1,2),(2,4),(2,4),(4,8)],
  ![(-4,1),(-1,16),(1,2),(2,4),(4,-1),(4,8)],
  ![(-4,1),(-4,1),(-1,16),(1,2),(4,8),(4,8)],
  ![(1,2),(2,4),(2,4),(2,4),(4,-1),(4,8)],
  ![(-4,1),(1,2),(2,4),(2,4),(4,8),(4,8)],
  ![(-1,-2),(-1,16),(-1,16),(1,-16),(4,8),(4,8)],
  ![(-4,1),(-1,16),(-1,16),(1,-16),(4,8),(4,8)],
  ![(-1,-2),(-1,-2),(2,4),(4,8),(4,8),(4,8)],
  ![(-4,1),(-1,-2),(-1,16),(4,-1),(4,8),(4,8)],
  ![(-4,1),(-1,-2),(2,4),(4,8),(4,8),(4,8)],
  ![(-4,1),(-2,-4),(-1,16),(2,4),(4,8),(4,8)],
  ![(-4,1),(-4,1),(-1,16),(4,-1),(4,8),(4,8)],
  ![(-2,-4),(2,4),(2,4),(2,4),(4,8),(4,8)],
  ![(-4,1),(2,4),(2,4),(4,-1),(4,8),(4,8)],
  ![(-4,1),(-4,1),(2,4),(4,8),(4,8),(4,8)]]

def countM (t : P) : ℕ := if h t % 9 = 3 then 1 else 0
def catalog := (singles.map fun c => tup c.tags) ++ (other.map tup)

lemma pass0 : rows0.all quick = true := by decide +kernel

lemma pass10 : rows10.all quick = true := by decide +kernel

lemma pass20 : rows20.all quick = true := by decide +kernel

lemma pass30 : rows30.all quick = true := by decide +kernel

lemma pass40 : rows40.all quick = true := by decide +kernel

lemma pass50 : rows50.all quick = true := by decide +kernel

lemma pass60 : rows60.all quick = true := by decide +kernel

lemma pass70 : rows70.all quick = true := by decide +kernel

lemma pass80 : rows80.all quick = true := by decide +kernel

lemma pass90 : rows90.all quick = true := by decide +kernel

lemma pass100 : rows100.all quick = true := by decide +kernel

lemma pass110 : rows110.all quick = true := by decide +kernel

lemma pass120 : rows120.all quick = true := by decide +kernel

lemma pass130 : rows130.all quick = true := by decide +kernel

lemma pass140 : rows140.all quick = true := by decide +kernel

lemma pass150 : rows150.all quick = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 1536 in
lemma classify (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 3) :
    tup a ∈ catalog := by
  have un (i : I) : ∃ t : Fin 12, a i = tags t := by
    generalize he : a i = b
    have mb := mem i
    rw [he] at mb
    simp only [stars,List.mem_cons,List.not_mem_nil,or_false] at mb
    rcases mb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have table :
      ∀ i j : Fin 12, key (tags i) ≤ key (tags j) →
      ∀ l : Fin 12, key (tags j) ≤ key (tags l) →
      ∀ m : Fin 12, key (tags l) ≤ key (tags m) →
      ∀ n : Fin 12, key (tags m) ≤ key (tags n) →
      ∀ o : Fin 12, key (tags n) ≤ key (tags o) →
      h (tags i) + h (tags j) + h (tags l) + h (tags m) + h (tags n) + h (tags o) = 36 →
      countM (tags i) + countM (tags j) + countM (tags l) +
        countM (tags m) + countM (tags n) + countM (tags o) = 3 →
      (tags i,tags j,tags l,tags m,tags n,tags o) ∈ catalog := by
    intro i
    fin_cases i <;> decide +kernel
  choose t ht using un
  have pair (i j : I) (hij : i ≤ j) : key (tags (t i)) ≤ key (tags (t j)) := by
    rw [← ht, ← ht]
    exact mono hij
  have total : h (a 0) + h (a 1) + h (a 2) + h (a 3) + h (a 4) + h (a 5) = 36 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using hs
  have ct : (∑ i, countM (a i)) = 3 := by
    simp [countM, hc]
  have cnt : countM (a 0) + countM (a 1) + countM (a 2) +
      countM (a 3) + countM (a 4) + countM (a 5) = 3 := by
    simpa [Fin.sum_univ_succ,← add_assoc] using ct
  have d := table _ _ (pair 0 1 (by decide)) _ (pair 1 2 (by decide))
    _ (pair 2 3 (by decide)) _ (pair 3 4 (by decide)) _ (pair 4 5 (by decide))
    (by simpa only [← ht] using total) (by simpa only [← ht] using cnt)
  simpa only [← ht,tup] using d

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma to_other (d : Config a u v) (hc : tup a ∈ catalog) : tup a ∈ other.map tup := by
  have qs : singles.all quick = true := by
    simp only [singles,List.all_append,pass0,pass10,pass20,pass30,pass40,pass50,pass60,pass70,pass80,pass90,pass100,pass110,pass120,pass130,pass140,pass150,Bool.and_true]
  rcases List.mem_append.mp hc with hs|ho
  · obtain ⟨c,hm,he⟩ := List.mem_map.mp hs
    have q := List.all_eq_true.mp qs c hm
    simp only [quick,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at q
    obtain ⟨hd,hf⟩ := q
    rw [tup_inj he] at hf
    exact (d.exclude c.pos c.code anyEdge (fun _ _ => rfl) hd hf).elim
  · exact ho

def C0 : Certificate :=
  ⟨(fun e => if e = (2,16) then -1 else if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-10,⟨170,2560,-412,-23,17990⟩,
   ![⟨-3,-1,⟨15,139,0,73,1848⟩⟩,
    ⟨-3,-1,⟨1,-264,-79,-466,5931⟩⟩,
    ⟨-3,-1,⟨1,-264,-79,-466,5931⟩⟩,
    ⟨-4,-1,⟨42,-14,21,299,1064⟩⟩,
    ⟨-4,-1,⟨42,-14,21,299,1064⟩⟩,
    ⟨-4,-1,⟨42,-14,21,299,1064⟩⟩]⟩

lemma hard0 (d : Config ![(-1,-2),(-1,16),(-1,16),(1,2),(1,2),(1,2)] u v) : False :=
  validated d (by decide +kernel) C0 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C1 : Certificate :=
  ⟨(fun _ => 0),
   (fun _ _ _ => 0), 0,0,⟨28,34,28,495,1144⟩,
   ![⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩]⟩

lemma hard1 (d : Config ![(-4,1),(-1,16),(-1,16),(1,2),(1,2),(1,2)] u v) : False :=
  validated d (by decide +kernel) C1 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C2 : Certificate :=
  ⟨(fun e => if e = (-2,-1) then 2 else if e = (-2,8) then 1 else if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun x y e => if x = (1,2) ∧ y = (-1,16) ∧ e = (-1,1) then -2 else
   if x = (1,2) ∧ y = (-1,16) ∧ e = (-1,-8) then -1 else
   if x = (1,2) ∧ y = (2,4) ∧ e = (-1,-8) then -1 else
   if x = (-1,16) ∧ y = (2,4) ∧ e = (1,-4) then -2 else
   if x = (-1,16) ∧ y = (2,4) ∧ e = (-1,1) then 1 else
   0), 2,-8,⟨671,-9367,1252,-7018,45719⟩,
   ![⟨-1,-2,⟨336,2442,-939,5419,34207⟩⟩,
    ⟨-4,-2,⟨1091,-3723,-348,-4514,50940⟩⟩,
    ⟨-4,-2,⟨1091,-3723,-348,-4514,50940⟩⟩,
    ⟨-4,-2,⟨1091,-3723,-348,-4514,50940⟩⟩,
    ⟨-2,-1,⟨224,-1717,568,-4794,41010⟩⟩,
    ⟨-2,-1,⟨224,-1717,568,-4794,41010⟩⟩]⟩

lemma hard2 (d : Config ![(-1,16),(1,2),(1,2),(1,2),(2,4),(2,4)] u v) : False :=
  validated d (by decide +kernel) C2 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C3 : Certificate :=
  ⟨(fun e => if e = (-4,4) then 1 else 0),
   (fun _ _ _ => 0), 1,2,⟨276,1278,-113,2426,15048⟩,
   ![⟨1,0,⟨122,-269,96,207,5474⟩⟩,
    ⟨1,0,⟨122,-269,96,207,5474⟩⟩,
    ⟨1,0,⟨122,-269,96,207,5474⟩⟩,
    ⟨1,0,⟨12,-40,9,67,345⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩]⟩

lemma hard3 (d : Config ![(-1,16),(-1,16),(-1,16),(1,-16),(1,2),(1,2)] u v) : False :=
  validated d (by decide +kernel) C3 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C4 : Certificate :=
  ⟨(fun e => if e = (1,-4) then 1 else if e = (1,32) then -1 else if e = (-2,-1) then 2 else if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun x y e => if x = (1,2) ∧ y = (-1,-2) ∧ e = (-1,1) then -1 else
   if x = (1,2) ∧ y = (2,4) ∧ e = (1,-4) then -1 else
   if x = (1,2) ∧ y = (4,8) ∧ e = (1,-4) then -1 else
   if x = (1,2) ∧ y = (4,8) ∧ e = (-1,-8) then -1 else
   if x = (-1,-2) ∧ y = (-1,16) ∧ e = (2,16) then -4 else
   if x = (-1,-2) ∧ y = (2,4) ∧ e = (-1,1) then 1 else
   if x = (-1,-2) ∧ y = (2,4) ∧ e = (2,-2) then 1 else
   if x = (-1,16) ∧ y = (2,4) ∧ e = (1,-4) then -1 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (1,-4) then -2 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (-1,-8) then -4 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (-2,-1) then -1 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (4,-16) then 3 else
   0), 2,-8,⟨414,4606,-796,4231,33328⟩,
   ![⟨-5,-4,⟨282,-347,208,-1413,12962⟩⟩,
    ⟨-2,-4,⟨775,-822,384,-8513,38767⟩⟩,
    ⟨-4,-1,⟨259,249,-40,1828,8404⟩⟩,
    ⟨-4,-1,⟨259,249,-40,1828,8404⟩⟩,
    ⟨-2,-1,⟨427,2235,-251,4526,33458⟩⟩,
    ⟨0,-4,⟨39,-621,-836,6217,48249⟩⟩]⟩

lemma hard4 (d : Config ![(-1,-2),(-1,16),(1,2),(1,2),(2,4),(4,8)] u v) : False :=
  validated d (by decide +kernel) C4 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C5 : Certificate :=
  ⟨(fun e => if e = (-1,-8) then -1 else if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-10,⟨43,4124,-357,-4845,19087⟩,
   ![⟨-3,-1,⟨73,-295,24,-678,2072⟩⟩,
    ⟨-3,-1,⟨304,-384,109,-2425,12039⟩⟩,
    ⟨-3,-1,⟨304,-384,109,-2425,12039⟩⟩,
    ⟨-4,-1,⟨46,-186,62,-83,3486⟩⟩,
    ⟨-4,-1,⟨46,-186,62,-83,3486⟩⟩,
    ⟨-4,-1,⟨4,-39,-13,-47,702⟩⟩]⟩

lemma hard5 (d : Config ![(-2,-4),(-1,16),(-1,16),(1,2),(1,2),(2,4)] u v) : False :=
  validated d (by decide +kernel) C5 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C6 : Certificate :=
  ⟨(fun e => if e = (2,-2) then 1 else 0),
   (fun _ _ _ => 0), 1,1,⟨79,1838,-402,4258,15973⟩,
   ![⟨2,0,⟨10,-554,108,-717,5661⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩]⟩

lemma hard6 (d : Config ![(-4,1),(-1,16),(-1,16),(1,2),(1,2),(4,-1)] u v) : False :=
  validated d (by decide +kernel) C6 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C7 : Certificate :=
  ⟨(fun e => if e = (2,16) then 1 else if e = (4,-16) then -1 else 0),
   (fun x y e => if x = (-1,16) ∧ y = (2,4) ∧ e = (1,-4) then -1 else
   if x = (-1,16) ∧ y = (2,4) ∧ e = (4,2) then -1 else
   0), 1,1,⟨486,95,467,-1552,17876⟩,
   ![⟨-1,-1,⟨5,2573,229,870,34554⟩⟩,
    ⟨0,-1,⟨38,352,49,397,5665⟩⟩,
    ⟨0,-1,⟨38,352,49,397,5665⟩⟩,
    ⟨1,-1,⟨111,1136,188,504,15468⟩⟩,
    ⟨1,-1,⟨111,1136,188,504,15468⟩⟩,
    ⟨0,-1,⟨86,53,66,-204,3150⟩⟩]⟩

lemma hard7 (d : Config ![(-1,16),(1,2),(1,2),(2,4),(2,4),(4,-1)] u v) : False :=
  validated d (by decide +kernel) C7 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C8 : Certificate :=
  ⟨(fun e => if e = (-1,1) then -3 else if e = (2,-2) then 1 else if e = (2,16) then 1 else if e = (-2,-1) then 2 else if e = (-2,8) then -1 else if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun _ _ _ => 0), 2,-9,⟨1350,-10624,1332,-24537,82217⟩,
   ![⟨1,-3,⟨320,-1024,-187,-2202,14532⟩⟩,
    ⟨-5,-3,⟨477,-1884,58,-4160,30505⟩⟩,
    ⟨-3,-3,⟨1435,7723,1927,-14217,154230⟩⟩,
    ⟨-3,-3,⟨1435,7723,1927,-14217,154230⟩⟩,
    ⟨-4,-3,⟨659,3949,-588,5451,73984⟩⟩,
    ⟨-5,-3,⟨481,-291,-106,-4826,11569⟩⟩]⟩

lemma hard8 (d : Config ![(-4,1),(-1,16),(1,2),(1,2),(2,4),(4,8)] u v) : False :=
  validated d (by decide +kernel) C8 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C30 : Certificate :=
  ⟨(fun e => if e = (1,-4) then -1 else if e = (1,32) then -2 else if e = (-1,-8) then -1 else if e = (-4,-32) then -2 else 0),
   (fun _ _ _ => 0), 0,-2,⟨188,175,-159,2394,12256⟩,
   ![⟨0,-2,⟨206,-2477,269,4371,32651⟩⟩,
    ⟨0,-2,⟨206,-2477,269,4371,32651⟩⟩,
    ⟨-1,-2,⟨1361,2309,-1809,5809,103922⟩⟩,
    ⟨-1,-2,⟨1361,2309,-1809,5809,103922⟩⟩,
    ⟨-1,-2,⟨1361,2309,-1809,5809,103922⟩⟩,
    ⟨-1,-2,⟨79,3709,74,-7402,46344⟩⟩]⟩

def C31 : Certificate :=
  ⟨(fun e => if e = (-1,-8) then -1 else if e = (2,16) then 1 else if e = (-2,8) then 1 else if e = (-4,-32) then -3 else 0),
   (fun x y e => if x = (1,2) ∧ y = (4,8) ∧ e = (-1,-8) then 1 else
   0), 1,1,⟨642,7036,-906,3541,61879⟩,
   ![⟨1,-3,⟨1095,-4279,-924,7798,71291⟩⟩,
    ⟨1,-3,⟨1095,-4279,-924,7798,71291⟩⟩,
    ⟨0,-3,⟨29,-186,-62,107,4464⟩⟩,
    ⟨0,-3,⟨29,-186,-62,107,4464⟩⟩,
    ⟨0,-3,⟨29,-186,-62,107,4464⟩⟩,
    ⟨-1,-3,⟨435,-1159,445,-7635,26494⟩⟩]⟩

def C32 : Certificate :=
  ⟨(fun e => if e = (1,32) then -1 else if e = (-1,-8) then -1 else if e = (2,-2) then 1 else if e = (2,16) then 1 else if e = (-2,8) then 2 else if e = (-4,4) then 1 else if e = (-4,-32) then -3 else 0),
   (fun x y e => if x = (1,2) ∧ y = (2,4) ∧ e = (-4,4) then 1 else
   if x = (1,2) ∧ y = (4,8) ∧ e = (-1,1) then -1 else
   if x = (1,2) ∧ y = (4,8) ∧ e = (-1,-8) then 1 else
   if x = (1,2) ∧ y = (4,8) ∧ e = (4,2) then -1 else
   if x = (2,4) ∧ y = (4,8) ∧ e = (-1,1) then -1 else
   0), 2,2,⟨771,-4110,667,-10324,32435⟩,
   ![⟨1,-3,⟨430,4108,383,-6777,58198⟩⟩,
    ⟨1,-3,⟨430,4108,383,-6777,58198⟩⟩,
    ⟨0,-3,⟨958,-139,70,-6732,11496⟩⟩,
    ⟨0,-3,⟨958,-139,70,-6732,11496⟩⟩,
    ⟨0,-3,⟨958,-139,70,-6732,11496⟩⟩,
    ⟨1,-3,⟨1421,-4609,-1689,-7817,125303⟩⟩]⟩

lemma hard9 (d : Config ![(1,2),(1,2),(2,4),(2,4),(2,4),(4,8)] u v) : False := by
  by_cases ha : splitA (u 0 1,v 0 1) = true
  · exact restricted d (by decide +kernel) C30 splitA ha (by decide +kernel)
  by_cases hb : splitB (u 0 1,v 0 1) = true
  · exact restricted d (by decide +kernel) C31 splitB hb (by decide +kernel)
  exact restricted d (by decide +kernel) C32 splitC (by simp [splitC,ha,hb]) (by decide +kernel)

def C10 : Certificate :=
  ⟨(fun e => if e = (1,32) then -1 else if e = (2,-2) then 1 else if e = (4,2) then -1 else if e = (-4,4) then 1 else 0),
   (fun _ _ _ => 0), 1,-7,⟨112,3235,-184,2033,16972⟩,
   ![⟨-1,-1,⟨298,-953,319,-674,20951⟩⟩,
    ⟨-1,-1,⟨298,-953,319,-674,20951⟩⟩,
    ⟨-4,-1,⟨22,-133,28,-258,1053⟩⟩,
    ⟨-3,-1,⟨131,458,-151,450,8880⟩⟩,
    ⟨-4,-1,⟨5,0,5,-37,225⟩⟩,
    ⟨-2,-1,⟨0,190,-57,-230,3760⟩⟩]⟩

lemma hard10 (d : Config ![(-1,16),(-1,16),(1,-16),(1,2),(2,4),(4,8)] u v) : False :=
  validated d (by decide +kernel) C10 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C11 : Certificate :=
  ⟨(fun e => if e = (1,32) then -1 else 0),
   (fun _ _ _ => 0), 0,0,⟨46,346,-29,475,3040⟩,
   ![⟨0,-1,⟨16,174,-84,-131,4692⟩⟩,
    ⟨0,-1,⟨16,174,-84,-131,4692⟩⟩,
    ⟨0,-1,⟨2,-6,-4,37,252⟩⟩,
    ⟨0,-1,⟨5,12,1,-20,216⟩⟩,
    ⟨0,-1,⟨0,-15,-5,1,345⟩⟩,
    ⟨0,-1,⟨0,-15,-5,1,345⟩⟩]⟩

lemma hard11 (d : Config ![(-1,-2),(-1,-2),(-1,16),(1,2),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C11 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C12 : Certificate :=
  ⟨(fun e => if e = (-1,1) then 1 else if e = (2,-2) then 1 else if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 1,-9,⟨313,-6552,961,-2023,36722⟩,
   ![⟨-2,-1,⟨299,-888,-107,329,11940⟩⟩,
    ⟨-5,-1,⟨0,0,0,0,0⟩⟩,
    ⟨0,-1,⟨440,-1657,483,-1263,33829⟩⟩,
    ⟨-4,-1,⟨27,-72,-24,-239,1967⟩⟩,
    ⟨-4,-1,⟨5,15,0,37,240⟩⟩,
    ⟨-4,-1,⟨5,15,0,37,240⟩⟩]⟩

lemma hard12 (d : Config ![(-4,1),(-1,-2),(-1,16),(1,2),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C12 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C13 : Certificate :=
  ⟨(fun e => if e = (1,-4) then 1 else if e = (-1,-8) then 1 else if e = (-2,-1) then 1 else 0),
   (fun _ _ _ => 0), 1,1,⟨366,3442,-1729,-2261,62113⟩,
   ![⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨1,0,⟨5,-18,-2,-1,252⟩⟩,
    ⟨1,0,⟨5,-18,-2,-1,252⟩⟩]⟩

lemma hard13 (d : Config ![(-1,-2),(1,2),(2,4),(2,4),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C13 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C14 : Certificate :=
  ⟨(fun _ => 0),
   (fun _ _ _ => 0), 0,0,⟨1,-19,1,-12,85⟩,
   ![⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩]⟩

lemma hard14 (d : Config ![(-4,1),(-2,-4),(-1,16),(-1,16),(1,2),(4,8)] u v) : False :=
  validated d (by decide +kernel) C14 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C15 : Certificate :=
  ⟨(fun e => if e = (1,-4) then 1 else if e = (2,16) then 1 else if e = (-2,-1) then 1 else if e = (-4,-32) then -1 else 0),
   (fun x y e => if x = (-1,16) ∧ y = (4,8) ∧ e = (-1,-8) then -1 else
   if x = (2,4) ∧ y = (-2,-4) ∧ e = (4,-16) then -2 else
   0), 1,3,⟨87,-3437,615,380,22451⟩,
   ![⟨2,-1,⟨156,2454,-647,5065,47922⟩⟩,
    ⟨0,-1,⟨41,1152,181,1765,16488⟩⟩,
    ⟨0,-1,⟨5,15,-5,1,300⟩⟩,
    ⟨1,-2,⟨57,2384,-561,5140,38567⟩⟩,
    ⟨1,-2,⟨57,2384,-561,5140,38567⟩⟩,
    ⟨1,-1,⟨503,175,449,-5033,30613⟩⟩]⟩

lemma hard15 (d : Config ![(-2,-4),(-1,16),(1,2),(2,4),(2,4),(4,8)] u v) : False :=
  validated d (by decide +kernel) C15 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C16 : Certificate :=
  ⟨(fun e => if e = (1,32) then -3 else if e = (2,16) then -1 else if e = (-2,8) then -1 else if e = (4,2) then -1 else 0),
   (fun x y e => if x = (-1,16) ∧ y = (2,4) ∧ e = (-1,-8) then 1 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (-1,-8) then -1 else
   if x = (-1,16) ∧ y = (4,8) ∧ e = (4,-16) then 1 else
   if x = (4,8) ∧ y = (-4,1) ∧ e = (-2,-1) then -2 else
   0), 0,-10,⟨262,1270,-199,1986,14512⟩,
   ![⟨-3,-3,⟨67,-2025,-534,-4103,39051⟩⟩,
    ⟨-3,-3,⟨588,-304,119,-4424,12657⟩⟩,
    ⟨-4,-3,⟨518,2465,-479,1460,41544⟩⟩,
    ⟨-4,-3,⟨389,-1411,462,-4908,26265⟩⟩,
    ⟨-4,-3,⟨16,-4,-3,217,651⟩⟩,
    ⟨-3,-3,⟨372,-2482,-471,1047,43533⟩⟩]⟩

lemma hard16 (d : Config ![(-4,1),(-1,16),(1,2),(2,4),(4,-1),(4,8)] u v) : False :=
  validated d (by decide +kernel) C16 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C17 : Certificate :=
  ⟨(fun e => if e = (2,16) then 1 else if e = (4,-16) then -1 else 0),
   (fun _ _ _ => 0), 1,1,⟨161,627,-296,1150,10617⟩,
   ![⟨0,-1,⟨54,-1037,-269,-1899,19824⟩⟩,
    ⟨0,-1,⟨54,-1037,-269,-1899,19824⟩⟩,
    ⟨0,-1,⟨187,1170,121,1286,19022⟩⟩,
    ⟨1,-1,⟨472,2347,136,999,36459⟩⟩,
    ⟨0,-1,⟨36,623,137,5,9189⟩⟩,
    ⟨0,-1,⟨36,623,137,5,9189⟩⟩]⟩

lemma hard17 (d : Config ![(-4,1),(-4,1),(-1,16),(1,2),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C17 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C18 : Certificate :=
  ⟨(fun e => if e = (1,-4) then -1 else if e = (-1,-8) then -1 else if e = (2,-2) then -1 else if e = (4,-16) then -1 else 0),
   (fun x y e => if x = (1,2) ∧ y = (2,4) ∧ e = (1,-4) then -1 else
   if x = (2,4) ∧ y = (4,-1) ∧ e = (1,-4) then 1 else
   0), 0,-2,⟨611,605,-907,8092,30253⟩,
   ![⟨-1,-2,⟨397,2332,640,-1772,40143⟩⟩,
    ⟨-1,-1,⟨382,-945,-619,584,39030⟩⟩,
    ⟨-1,-1,⟨382,-945,-619,584,39030⟩⟩,
    ⟨-1,-1,⟨382,-945,-619,584,39030⟩⟩,
    ⟨0,-2,⟨78,-34,40,-221,2428⟩⟩,
    ⟨-1,-1,⟨307,361,195,-114,11090⟩⟩]⟩

lemma hard18 (d : Config ![(1,2),(2,4),(2,4),(2,4),(4,-1),(4,8)] u v) : False :=
  validated d (by decide +kernel) C18 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C19 : Certificate :=
  ⟨(fun e => if e = (-1,1) then -3 else if e = (-1,-8) then -1 else if e = (2,-2) then 1 else if e = (-2,-1) then 2 else if e = (4,2) then -2 else if e = (4,-16) then -1 else if e = (-4,-32) then -2 else 0),
   (fun _ _ _ => 0), 2,-19,⟨81,6732,-1624,13712,57268⟩,
   ![⟨-2,-3,⟨430,-263,-482,-3800,12262⟩⟩,
    ⟨-7,-3,⟨370,-878,-637,3118,48142⟩⟩,
    ⟨-8,-3,⟨168,558,41,-2389,10229⟩⟩,
    ⟨-8,-3,⟨168,558,41,-2389,10229⟩⟩,
    ⟨-7,-3,⟨624,1335,-345,-4807,22841⟩⟩,
    ⟨-7,-3,⟨624,1335,-345,-4807,22841⟩⟩]⟩

lemma hard19 (d : Config ![(-4,1),(1,2),(2,4),(2,4),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C19 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C20 : Certificate :=
  ⟨(fun e => if e = (2,16) then 1 else 0),
   (fun _ _ _ => 0), 1,3,⟨204,-1224,-95,289,7629⟩,
   ![⟨1,0,⟨13,77,-8,-191,1080⟩⟩,
    ⟨1,0,⟨64,-70,87,-24,4228⟩⟩,
    ⟨1,0,⟨64,-70,87,-24,4228⟩⟩,
    ⟨2,0,⟨22,-226,77,-339,2607⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩,
    ⟨0,0,⟨0,0,0,0,0⟩⟩]⟩

lemma hard20 (d : Config ![(-1,-2),(-1,16),(-1,16),(1,-16),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C20 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C21 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-7,⟨1020,3708,-862,6517,51552⟩,
   ![⟨-2,-1,⟨149,350,-49,-2,5988⟩⟩,
    ⟨-2,-1,⟨49,313,67,-577,4545⟩⟩,
    ⟨-2,-1,⟨49,313,67,-577,4545⟩⟩,
    ⟨-4,-1,⟨4,-6,4,-25,144⟩⟩,
    ⟨-2,-1,⟨28,-237,71,-566,5649⟩⟩,
    ⟨-2,-1,⟨28,-237,71,-566,5649⟩⟩]⟩

lemma hard21 (d : Config ![(-4,1),(-1,16),(-1,16),(1,-16),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C21 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C22 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun _ _ _ => 0), 0,-7,⟨18,2425,-177,5003,10348⟩,
   ![⟨-2,-1,⟨67,-218,70,-703,3399⟩⟩,
    ⟨-2,-1,⟨67,-218,70,-703,3399⟩⟩,
    ⟨-2,-1,⟨19,1067,170,-1231,13841⟩⟩,
    ⟨-3,-1,⟨26,74,0,-275,1232⟩⟩,
    ⟨-3,-1,⟨26,74,0,-275,1232⟩⟩,
    ⟨-3,-1,⟨26,74,0,-275,1232⟩⟩]⟩

lemma hard22 (d : Config ![(-1,-2),(-1,-2),(2,4),(4,8),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C22 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C23 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-7,⟨152,-3768,175,-8150,16371⟩,
   ![⟨-4,-1,⟨0,27,12,-98,630⟩⟩,
    ⟨-2,-1,⟨71,75,71,-715,3771⟩⟩,
    ⟨-2,-1,⟨86,345,4,704,5220⟩⟩,
    ⟨-1,-1,⟨16,-28,17,-146,994⟩⟩,
    ⟨-3,-1,⟨12,-18,-8,73,522⟩⟩,
    ⟨-3,-1,⟨12,-18,-8,73,522⟩⟩]⟩

lemma hard23 (d : Config ![(-4,1),(-1,-2),(-1,16),(4,-1),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C23 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C24 : Certificate :=
  ⟨(fun e => if e = (1,32) then 1 else if e = (-1,1) then -1 else if e = (-2,-1) then 1 else if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun x y e => if x = (2,4) ∧ y = (4,8) ∧ e = (1,-4) then 1 else
   0), 1,-9,⟨31,3190,-105,6972,13876⟩,
   ![⟨-2,-1,⟨42,473,-28,1000,6928⟩⟩,
    ⟨-5,-1,⟨0,0,0,0,0⟩⟩,
    ⟨-3,-1,⟨36,989,-164,2394,17681⟩⟩,
    ⟨-3,-1,⟨283,1153,311,-1126,21022⟩⟩,
    ⟨-3,-1,⟨283,1153,311,-1126,21022⟩⟩,
    ⟨-3,-1,⟨283,1153,311,-1126,21022⟩⟩]⟩

lemma hard24 (d : Config ![(-4,1),(-1,-2),(2,4),(4,8),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C24 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C25 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-8,⟨284,2512,-348,453,20272⟩,
   ![⟨-2,-1,⟨41,-204,-35,-607,3201⟩⟩,
    ⟨-3,-1,⟨8,57,19,34,1107⟩⟩,
    ⟨-2,-1,⟨42,-270,64,-433,4938⟩⟩,
    ⟨-4,-1,⟨6,12,-4,79,288⟩⟩,
    ⟨-3,-1,⟨26,114,28,277,2016⟩⟩,
    ⟨-3,-1,⟨26,114,28,277,2016⟩⟩]⟩

lemma hard25 (d : Config ![(-4,1),(-2,-4),(-1,16),(2,4),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C25 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C26 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else 0),
   (fun _ _ _ => 0), 0,-9,⟨602,3725,-728,-1304,36572⟩,
   ![⟨-2,-1,⟨260,-2552,-507,-4807,42741⟩⟩,
    ⟨-2,-1,⟨260,-2552,-507,-4807,42741⟩⟩,
    ⟨-2,-1,⟨69,569,-111,-147,7656⟩⟩,
    ⟨-4,-1,⟨0,0,5,-37,270⟩⟩,
    ⟨-4,-1,⟨4,6,-1,7,168⟩⟩,
    ⟨-4,-1,⟨4,6,-1,7,168⟩⟩]⟩

lemma hard26 (d : Config ![(-4,1),(-4,1),(-1,16),(4,-1),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C26 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C27 : Certificate :=
  ⟨(fun e => if e = (1,32) then -1 else 0),
   (fun _ _ _ => 0), 0,0,⟨91,1036,-268,1111,10385⟩,
   ![⟨0,-1,⟨0,9,-3,-2,180⟩⟩,
    ⟨0,-1,⟨4,-3,-1,10,72⟩⟩,
    ⟨0,-1,⟨4,-3,-1,10,72⟩⟩,
    ⟨0,-1,⟨4,-3,-1,10,72⟩⟩,
    ⟨0,-1,⟨2,0,4,-13,186⟩⟩,
    ⟨0,-1,⟨2,0,4,-13,186⟩⟩]⟩

lemma hard27 (d : Config ![(-2,-4),(2,4),(2,4),(2,4),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C27 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C28 : Certificate :=
  ⟨(fun e => if e = (2,16) then 1 else if e = (4,-16) then -1 else 0),
   (fun _ _ _ => 0), 1,0,⟨649,-6880,451,-10198,30391⟩,
   ![⟨1,-1,⟨267,-1017,-524,-1816,27186⟩⟩,
    ⟨-1,-1,⟨210,1937,442,-4164,29490⟩⟩,
    ⟨-1,-1,⟨210,1937,442,-4164,29490⟩⟩,
    ⟨0,-1,⟨9,6,4,-97,237⟩⟩,
    ⟨0,-1,⟨21,592,0,144,7500⟩⟩,
    ⟨0,-1,⟨21,592,0,144,7500⟩⟩]⟩

lemma hard28 (d : Config ![(-4,1),(2,4),(2,4),(4,-1),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C28 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

def C29 : Certificate :=
  ⟨(fun e => if e = (4,2) then -1 else if e = (4,-16) then -1 else 0),
   (fun _ _ _ => 0), 0,-8,⟨1272,7705,-322,4354,76612⟩,
   ![⟨-2,-1,⟨58,-93,-43,-550,2250⟩⟩,
    ⟨-2,-1,⟨58,-93,-43,-550,2250⟩⟩,
    ⟨-3,-1,⟨4,42,-18,-211,1212⟩⟩,
    ⟨-3,-1,⟨93,144,-27,833,3924⟩⟩,
    ⟨-3,-1,⟨93,144,-27,833,3924⟩⟩,
    ⟨-3,-1,⟨93,144,-27,833,3924⟩⟩]⟩

lemma hard29 (d : Config ![(-4,1),(-4,1),(2,4),(4,8),(4,8),(4,8)] u v) : False :=
  validated d (by decide +kernel) C29 (fun _ => anyEdge) (fun _ _ _ => rfl) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma done (mem : ∀ i, a i ∈ stars) (mono : Monotone (fun i => key (a i)))
    (hs : (∑ i, h (a i)) = 36)
    (hc : (univ.filter (fun i => h (a i) % 9 = 3)).card = 3)
    (d : Config a u v) : False := by
  have t := to_other d (classify mem mono hs hc)
  simp only [other,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> apply tup_inj at e <;> subst a
  · exact hard0 d
  · exact hard1 d
  · exact hard2 d
  · exact hard3 d
  · exact hard4 d
  · exact hard5 d
  · exact hard6 d
  · exact hard7 d
  · exact hard8 d
  · exact hard9 d
  · exact hard10 d
  · exact hard11 d
  · exact hard12 d
  · exact hard13 d
  · exact hard14 d
  · exact hard15 d
  · exact hard16 d
  · exact hard17 d
  · exact hard18 d
  · exact hard19 d
  · exact hard20 d
  · exact hard21 d
  · exact hard22 d
  · exact hard23 d
  · exact hard24 d
  · exact hard25 d
  · exact hard26 d
  · exact hard27 d
  · exact hard28 d
  · exact hard29 d

end Mixed

end Six

/- Choose the unique unmarked vertex as the centre. Spokes and edges
   between marked vertices have twelve possible labels apiece. We
   only need the five triangle tests on each of the six spokes. -/
namespace Spoke
open Finset
abbrev V := Fin 7
abbrev I := Fin 6
abbrev Edge := Finset V
abbrev E := (univ : Finset V).powersetCard 2
def row (x : Edge → ℤ) (i : V) := ∑ j ∈ univ.erase i, x {i,j}
def rim (x : I → I → ℤ) (i : I) := ∑ j ∈ univ.erase i, x i j

theorem pair_mem {i j : V} (h : i ≠ j) : ({i,j} : Edge) ∈ E := by
  simp [E,h]

lemma count_twice (x : Edge → ℤ) :
    (∑ i, row x i) = 2 * ∑ e ∈ E, x e := by
  have cnt : ∀ e ∈ E, (∑ i : V, ∑ j ∈ univ.erase i, if e = {i,j} then (1:ℤ) else 0) = 2 := by
    decide +kernel
  have occurrence (i j : V) (hne : j ≠ i) :
      x {i,j} = ∑ e ∈ E, (if e = {i,j} then (1:ℤ) else 0) * x e := by
    simp [ite_mul, pair_mem hne.symm]
  calc
    _ = ∑ i : V, ∑ j ∈ univ.erase i, ∑ e ∈ E,
        (if e = {i,j} then (1:ℤ) else 0) * x e := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => occurrence i j (mem_erase.mp hj).1
    _ = ∑ i : V, ∑ e ∈ E, ∑ j ∈ univ.erase i,
        (if e = {i,j} then (1:ℤ) else 0) * x e := sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro e he
      simp only [← sum_mul, cnt e he]

lemma tri {o i j : V} (hoi : o ≠ i) (hoj : o ≠ j) (hij : i ≠ j) (h : Edge → ℤ) :
    (∑ t ∈ (insert j ({o,i} : Edge)).powersetCard 2, h t) = h {o,i} + h {o,j} + h {i,j} := by
  have table : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c →
      (insert c ({a,b} : Edge)).powersetCard 2 = {{a,b},{a,c},{b,c}} ∧
      ({a,b} : Edge) ∉ ({{a,c},{b,c}} : Finset Edge) ∧ ({a,c} : Edge) ≠ {b,c} := by
    decide +kernel
  obtain ⟨eq,h1,h2⟩ := table o i j hoi hoj hij
  rw [eq, sum_insert h1, sum_insert (by simpa using h2), sum_singleton, add_assoc]

def spokes : List (ℤ × ℤ) := ([(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] : List (ℤ × ℤ))
def edges : List (ℤ × ℤ) := ([(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List (ℤ × ℤ))

set_option synthInstance.maxSize 512 in
lemma alphabet (x y : ℤ) (hx : x ∣ 4) (hy : y ∣ 32) :
    ((9:ℤ) ∣ x+y+3*(2*x-2-1) → (x,y) ∈ spokes ∧ (x+y)%9 ∈ ([3,6] : List ℤ)) ∧
    ((9:ℤ) ∣ x+y+3*(2*x-2-2) → (x,y) ∈ edges ∧ (x+y)%9 ∈ ([0,6] : List ℤ)) := by
  have table : ∀ i : Fin 9, ∀ j : Fin 65,
      let a := (i.val:ℤ)-4
      let b := (j.val:ℤ)-32
      a ∣ 4 → b ∣ 32 →
      ((9:ℤ) ∣ a+b+3*(2*a-2-1) → (a,b) ∈ spokes ∧ (a+b)%9 ∈ ([3,6] : List ℤ)) ∧
      ((9:ℤ) ∣ a+b+3*(2*a-2-2) → (a,b) ∈ edges ∧ (a+b)%9 ∈ ([0,6] : List ℤ)) := by
    decide +kernel
  have bx : x.natAbs ≤ 4 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hx)
  have by' : y.natAbs ≤ 32 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hy)
  let i : Fin 9 := ⟨(x+4).toNat, by omega⟩
  let j : Fin 65 := ⟨(y+32).toNat, by omega⟩
  have ex : (i.val:ℤ)-4 = x := by dsimp [i]; omega
  have ey : (j.val:ℤ)-32 = y := by dsimp [j]; omega
  simpa only [ex,ey] using (table i j (by rwa [ex]) (by rwa [ey]))

lemma mark_sum {s : Finset I} {w : I → ℤ} {b : ℤ}
    (hw : ∀ i ∈ s, w i % 9 ∈ ([b,6] : List ℤ)) :
    (9 : ℤ) ∣ (∑ i ∈ s, w i) - 6*(s.card:ℤ) -
      (b-6)*((s.filter fun i => w i % 9 = b).card:ℤ) := by
  have div : (9:ℤ) ∣ ∑ i ∈ s, (w i - 6 - (b-6)*(if w i % 9 = b then (1:ℤ) else 0)) := by
    refine dvd_sum fun i hi => ?_
    have he := hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    split <;> simp only [mul_zero, mul_one] <;> omega
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul] at div
  rwa [mul_comm (s.card:ℤ)] at div

lemma marks {h : I → ℤ} (hs : ∀ i, h i % 9 ∈ ([3,6] : List ℤ)) (ht : ∑ i, h i = 36) :
    let n := (univ.filter fun i => h i % 9 = 3).card
    n = 0 ∨ n = 3 ∨ n = 6 := by
  have div := mark_sum (w := h) (s := univ) (b := 3) (fun i _ => hs i)
  have bd := card_filter_le (univ : Finset I) (fun i => h i % 9 = 3)
  rw [ht, card_univ, Fintype.card_fin] at div
  rw [card_univ, Fintype.card_fin] at bd
  dsimp only
  omega

lemma degree {i : I} {u : ℤ} {w : I → ℤ} (hu : u % 9 ∈ ([3,6] : List ℤ))
    (hw : ∀ j ∈ univ.erase i, w j % 9 ∈ ([0,6] : List ℤ))
    (sum : u + (∑ j ∈ univ.erase i, w j) = 27) :
    let d := ((univ.erase i).filter fun j => w j % 9 = 0).card
    if u % 9 = 3 then d = 1 ∨ d = 4 else d = 0 ∨ d = 3 := by
  have div := mark_sum hw
  have bd := card_filter_le (univ.erase i) (fun j => w j % 9 = 0)
  have hc : (univ.erase i).card = 5 := by simp [I]
  rw [hc] at div bd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  dsimp only
  split <;> omega

structure Frame (o : V) (p : I → V) : Prop where
  inj : Function.Injective p
  ne : ∀ i, o ≠ p i
  all : ∀ j, j ≠ o → ∃ i, p i = j

variable {o : V} {p : I → V}

lemma Frame.total (g : Frame o p) (x : V → ℤ) :
    (∑ i, x (p i)) = ∑ j ∈ univ.erase o, x j := by
  apply sum_bij (fun i _ => p i)
  · exact fun i _ => mem_erase.mpr ⟨(g.ne i).symm, mem_univ _⟩
  · exact fun _ _ _ _ h => g.inj h
  · intro j hj
    obtain ⟨i,rfl⟩ := g.all j (mem_erase.mp hj).1
    exact ⟨i,mem_univ _,rfl⟩
  · intros; rfl

lemma Frame.without (g : Frame o p) (i : I) (x : V → ℤ) :
    (∑ j ∈ univ.erase i, x (p j)) = ∑ j ∈ ({o,p i} : Edge)ᶜ, x j := by
  have he : ({o,p i} : Edge)ᶜ = (univ.erase o).erase (p i) := by
    ext j
    simp [and_comm]
  rw [he]
  have h := g.total x
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add (univ.erase o) x
      (mem_erase.mpr ⟨(g.ne i).symm,mem_univ _⟩)] at h
  omega

lemma Frame.atPoint (g : Frame o p) (x : Edge → ℤ) (i : I) :
    row x (p i) = x {o,p i} + rim (fun j k => x {p j,p k}) i := by
  have he : ({o,p i} : Edge)ᶜ = (univ.erase (p i)).erase o := by
    ext j
    simp
  have k := g.without i (fun j => x {p i,j})
  rw [he] at k
  unfold row rim
  rw [← sum_erase_add _ _ (mem_erase.mpr ⟨g.ne i,mem_univ _⟩),
      ← k, pair_comm (p i) o, add_comm]

lemma Frame.aggregate (g : Frame o p) (x : Edge → ℤ) :
    (∑ i, (2*x {o,p i} + rim (fun j k => x {p j,p k}) i)) = 2 * ∑ e ∈ E, x e := by
  have key (i : I) : 2*x {o,p i} + rim (fun j k => x {p j,p k}) i =
      x {o,p i} + row x (p i) := by rw [g.atPoint]; ring
  simp_rw [key]
  rw [sum_add_distrib, g.total (fun j => x {o,j}), g.total (row x), add_comm,
      ← count_twice x]
  exact sum_erase_add _ _ (mem_univ o)

lemma order (A : Finset V) (size : A.card = 6) (key : V → V → ℤ) :
    ∃ (o : V) (p : I → V), Frame o p ∧ o ∉ A ∧ (∀ i, p i ∈ A) ∧
      Monotone (fun i => key o (p i)) := by
  obtain ⟨o, ho⟩ := card_eq_one.mp (show Aᶜ.card = 1 by rw [card_compl,size]; decide)
  have no : o ∉ A := mem_compl.mp (by rw [ho]; simp)
  let e : I ≃ A := (equivFinOfCardEq size).symm
  let lab : I → ℤ := fun i => key o (e i).val
  let f : I ≃ A := (Tuple.sort lab).trans e
  refine ⟨o, fun i => (f i).val, ?_, no, fun i => (f i).property, Tuple.monotone_sort lab⟩
  constructor
  · exact fun _ _ h => f.injective (Subtype.ext h)
  · intro i h
    exact no (h.symm ▸ (f i).property)
  · intro j hj
    have jA : j ∈ A := by
      by_contra h
      have := mem_compl.mpr h
      rw [ho] at this
      exact hj (mem_singleton.mp this)
    obtain ⟨i,hi⟩ := f.surjective ⟨j,jA⟩
    exact ⟨i,congrArg Subtype.val hi⟩

lemma Frame.twoRows (g : Frame o p) (x : Edge → ℤ) (i : I) :
    (∑ j ∈ ({o,p i} : Edge), row x j) =
      (∑ j, x {o,p j}) + x {o,p i} + rim (fun j k => x {p j,p k}) i := by
  rw [sum_insert (by simpa using g.ne i), sum_singleton, g.atPoint, add_assoc,
    g.total (fun j => x {o,j})]
  rfl

end Spoke

open Spoke

theorem OG.S0b18da183ec4b606fb3f15f7ffb7d04d : ∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
let E := (Finset.univ : Finset (Fin 7)).powersetCard 2
let a := fun i : Fin 7 => if i ∈ A then (1:ℤ) else 0
let m := (A.card : ℤ)
let r := fun e : Finset (Fin 7) => ∑ i ∈ e, a i
let h := fun e => x e + y e
let k := fun e => 4 / x e - 32 / y e
let rows := fun (f : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) =>
  ∑ i ∈ e, ∑ j ∈ Finset.univ.erase i, f {i,j}
A.card = 6 →
(∀ e ∈ E, x e ∣ 4 ∧ y e ∣ 32 ∧ (9:ℤ) ∣ h e + 3*(2*x e-2-r e)) →
(∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i, h {i,j}) = 54-9*a i-3*m) →
(∑ e ∈ E, x e) = 42 → (∑ e ∈ E, k e) = -36-27*m →
(∀ e ∈ E, ∃ z w : Fin 7 → ℤ,
  (∀ i ∈ eᶜ, z i ∣ 8 ∧ w i ∣ 16 ∧
     z i + w i = (∑ t ∈ (insert i e).powersetCard 2, h t)-18+3*r (insert i e)) ∧
  (∑ i ∈ eᶜ, z i) = x e + h e + rows x e - 17 - m + r e ∧
  (∑ i ∈ eᶜ, (8 / z i - 16 / w i)) = k e + rows k e + 21 + 9*m + 18*r e) →
False := by
  intro A x y E a m r h k rows ha types sums sumx sumk test
  obtain ⟨o,p,g,ho,pm,sorted⟩ := Spoke.order A ha (fun i j => 65*x {i,j} + y {i,j})
  let X := fun i => x {o,p i}
  let Y := fun i => y {o,p i}
  let U := fun i j => x {p i,p j}
  let V := fun i j => y {p i,p j}
  let H := fun i => h {o,p i}
  let K := fun i => k {o,p i}
  let J := fun i j => h {p i,p j}
  let L := fun i j => k {p i,p j}
  have me : m = 6 := by simp [m,ha]
  have spoke (i : Spoke.I) : r {o,p i} = 1 := by
    simp [r, a, ho, pm i]
  have star (i : Spoke.I) : (X i,Y i) ∈ spokes ∧ H i % 9 ∈ ([3,6] : List ℤ) := by
    obtain ⟨hx,hy,hz⟩ := types _ (pair_mem (g.ne i))
    rw [spoke] at hz
    exact (alphabet _ _ hx hy).1 hz
  have within (i j : Spoke.I) (hne : i ≠ j) :
      ((U i j,V i j) ∈ edges ∧ U i j = U j i ∧ V i j = V j i) ∧
      J i j % 9 ∈ ([0,6] : List ℤ) := by
    have hn := g.inj.ne hne
    obtain ⟨hx,hy,hz⟩ := types _ (pair_mem hn)
    have rr : r {p i,p j} = 2 := by simp [r,a,pm i,pm j,hn]
    rw [rr] at hz
    obtain ⟨ok,mod⟩ := (alphabet _ _ hx hy).2 hz
    exact ⟨⟨ok, congrArg x (Finset.pair_comm _ _), congrArg y (Finset.pair_comm _ _)⟩,mod⟩
  have s0 : ∑ i, H i = 36 := by
    rw [show (∑ i, H i) = row h o from g.total (fun j => h {o,j})]
    simpa [row,a,ho,me] using sums o
  have sn (i : Spoke.I) : H i + rim J i = 27 := by
    rw [show H i + rim J i = row h (p i) from (g.atPoint h i).symm]
    simpa [row,a,pm i,me] using sums (p i)
  have tx : (∑ i, (2*X i + rim U i)) = 84 := (g.aggregate x).trans (by rw [sumx]; decide)
  have tk : (∑ i, (2*K i + rim L i)) = -396 := (g.aggregate k).trans (by rw [sumk,me]; decide)
  have ds (i : Spoke.I) :
      let d := ((Finset.univ.erase i).filter (fun j => J i j % 9 = 0)).card
      if H i % 9 = 3 then d = 1 ∨ d = 4 else d = 0 ∨ d = 3 :=
    degree (w := J i) (i := i) (star i).2
      (fun j hj => (within i j (Finset.mem_erase.mp hj).1.symm).2) (sn i)
  have tests (i : Spoke.I) : ∃ z w : Spoke.I → ℤ,
      (∀ j ∈ Finset.univ.erase i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = H i + H j + J i j - 12) ∧
      (∑ j ∈ Finset.univ.erase i, z j) = 2*X i + H i + (∑ j, X j) + rim U i - 22 ∧
      (∑ j ∈ Finset.univ.erase i, (8 / z j - 16 / w j)) =
        2*K i + (∑ j, K j) + rim L i + 93 := by
    obtain ⟨z,w,hzw,eq1,eq2⟩ := test _ (pair_mem (g.ne i))
    refine ⟨fun j => z (p j), fun j => w (p j), ?_, ?_, ?_⟩
    · intro j hj
      have hji := g.inj.ne (Finset.mem_erase.mp hj).1
      have hjo := (g.ne j).symm
      obtain ⟨h1,h2,h3⟩ := hzw (p j) (by simp [hjo,hji])
      have rr : r (insert (p j) {o,p i}) = 2 := by
        simp [r, a, hji, pm i, pm j, ho]
      rw [tri (g.ne i) (g.ne j) hji.symm, rr] at h3
      exact ⟨h1, h2, h3.trans (by unfold H J; ring)⟩
    · rw [g.without i z, eq1, me, spoke]
      have r1 : rows x {o,p i} = (∑ j, X j) + X i + rim U i := g.twoRows x i
      rw [r1]
      change X i + H i + _ - 17 - 6 + 1 = _
      ring
    · rw [g.without i (fun j => 8 / z j - 16 / w j), eq2, me, spoke]
      have r2 : rows k {o,p i} = (∑ j, K j) + K i + rim L i := g.twoRows k i
      rw [r2]
      change K i + _ + 21 + 9 * 6 + 18 * 1 = _
      ring
  have nm := marks (h := H) (fun i => (star i).2) s0
  let a' : Six.I → Six.P := fun i => (X i,Y i)
  have cfg : Six.Config a' U V := ⟨fun i j h => (within i j h).1,sn,tx,tk,tests⟩
  have sm : ∀ i, a' i ∈ Six.stars := fun i => (star i).1
  rcases nm with hm|hm|hm
  · exact Six.NoneMarked.done sm sorted s0 hm cfg
  · exact Six.Mixed.done sm sorted s0 hm cfg
  · have all : ∀ i, H i % 9 = 3 := by
      have hh : Finset.univ.filter (fun i => H i % 9 = 3) = (Finset.univ : Finset Spoke.I) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hm]; decide)
      intro i
      exact (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun j => H j % 9 = 3)
        by rw [hh]; simp)).2
    exact Six.AllMarked.done sm sorted s0 hm (Six.AllMarked.toDegrees a' U V all ds) cfg
