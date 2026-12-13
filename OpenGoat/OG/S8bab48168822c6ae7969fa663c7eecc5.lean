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

end Six

theorem OG.S8bab48168822c6ae7969fa663c7eecc5 : let I := Fin 6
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
(Finset.univ.filter marked).card = 3 →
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
