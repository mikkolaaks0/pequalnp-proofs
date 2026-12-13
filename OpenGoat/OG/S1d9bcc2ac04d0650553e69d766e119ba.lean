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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose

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
def band (r : ℤ) : List P :=
  if r = 0 then [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)]
  else if r = 1 then [(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
  else [(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)]
def kind (i : I) : ℤ := if i.val < 4 then 0 else 1
def pool (i j : I) := band (kind i + kind j)
def shift (i j : I) := -18 + 3 * (1 + kind i + kind j)
def h (b : P) := b.1 + b.2
def k (b : P) := 4/b.1 - 32/b.2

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
  edge : ∀ i j, i ≠ j → (u i j,v i j) ∈ pool i j ∧ u i j = u j i ∧ v i j = v j i
  sumH : ∀ i, h (a i) + row (onRow u v h) i = 45 - 9*kind i
  sumX : (∑ i, (2*(a i).1 + row u i)) = 84
  sumK : (∑ i, (2*k (a i) + row (onRow u v k) i)) = -234
  tri : ∀ i, ∃ z w : I → ℤ,
    (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (u i j,v i j) + shift i j) ∧
    (∑ j ∈ N i, z j) = 2*(a i).1 + h (a i) + (∑ j, (a j).1) + row u i - 19 + kind i ∧
    (∑ j ∈ N i, (8 / z j - 16 / w j)) = 2*k (a i) + (∑ j, k (a j)) + row (onRow u v k) i + 66 + 18*kind i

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

def options (l : List P) (b : ℤ) (p : Code) (g : P → ℤ) : List ℤ :=
  l.flatMap fun e =>
    zs.filterMap fun z =>
      let w := b + h e - z
      if w ∣ 16 then
        some (phi p (h e) (z-e.1) (8/z-16/w-k e) (g e))
      else none

lemma option_mem {b z w : ℤ} {e : P} {l : List P} (he : e ∈ l)
    (hz : z ∣ 8) (hw : w ∣ 16) (eq : z+w = b + h e) (p : Code) (g : P → ℤ) :
    phi p (h e) (z-e.1) (8/z-16/w-k e) (g e) ∈ options l b p g := by
  apply List.mem_flatMap.mpr
  refine ⟨e,he,List.mem_filterMap.mpr ⟨z,mem_zs z hz,?_⟩⟩
  simp only [show b + h e - z = w by omega, hw, ite_true]

def target (a : I → P) (i : I) (p : Code) (r : ℤ) : ℤ :=
  5*p.off + p.A*(45 - 9*kind i - h (a i)) +
  p.B*(2*(a i).1 + h (a i) + (∑ j, (a j).1) - 19 + kind i) +
  p.C*(2*k (a i) + (∑ j, k (a j)) + 66 + 18*kind i) + p.D*r

variable {a : I → P} {u v : W}

/- The fourth statistic can charge an edge differently at its two
   endpoints. The transfer is antisymmetric and cancels in the sum. -/
abbrev Cost := I → I → P → ℤ
def tab (u v : W) (g : Cost) : W := fun i j => g i j (u i j,v i j)

def costs (a : I → P) (i : I) (p : Code) (g : Cost) (j : I) :=
  options (pool i j) (h (a i) + h (a j) + shift i j) p (g i j)

def trial (a : I → P) (i : I) (p : Code) (g : Cost) (r : ℤ) : Bool :=
  let t := costs a i p g
  let l := adj i
  (!(l.all fun j => (t j).all fun q => decide (0 ≤ q))) ||
    (decide (0 ≤ target a i p r) && (bits t l).testBit (target a i p r).toNat)

lemma Config.charged (c : Config a u v) (i : I) (p : Code) (g : Cost) :
    trial a i p g (row (tab u v g) i) = true := by
  obtain ⟨z,w,tr,sz,sw⟩ := c.tri i
  let f := fun j => phi p (onRow u v h i j) (z j - u i j)
    (8 / z j - 16 / w j - onRow u v k i j) (tab u v g i j)
  have hm : ∀ j ∈ adj i, f j ∈ costs a i p g j := by
    intro j hj
    have hn := (adj_mem i j).mp hj
    obtain ⟨hz,hw,eq⟩ := tr j hn
    exact option_mem (c.edge i j (mem_erase.mp hn).1.symm).1 hz hw (by rw [eq]; ring) p (g i j)
  have st : ((adj i).map f).sum = target a i p (row (tab u v g) i) := by
    have sc : (N i).card = 5 := (show ∀ b : I, (N b).card = 5 by decide +kernel) i
    have sh := c.sumH i
    unfold row at sh sz sw
    rw [adj_sum]
    simp only [f, phi, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      sum_const, sc, nsmul_eq_mul, Nat.cast_ofNat, sz, sw, target, row]
    rw [show (∑ j ∈ N i, onRow u v h i j) = 45 - 9*kind i - h (a i) by omega]
    ring
  unfold trial
  dsimp only
  rw [Bool.or_eq_true]
  by_cases hn : ((adj i).all fun j => (costs a i p g j).all fun q => decide (0 ≤ q)) = true
  · right
    simp only [List.all_eq_true, decide_eq_true_eq] at hn
    have hb := reached _ _ _ hm hn
    rw [st] at hb
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact hb
  · left; simp [hn]

lemma Config.tx (d : Config a u v) :
    (∑ i, row u i) = 84 - 2*∑ i, (a i).1 := by
  have t := d.sumX
  rw [sum_add_distrib, ← mul_sum] at t
  omega

lemma Config.tk (d : Config a u v) :
    (∑ i, row (onRow u v k) i) = -234 - 2*∑ i, k (a i) := by
  have t := d.sumK
  rw [sum_add_distrib, ← mul_sum] at t
  omega

lemma Config.sym (d : Config a u v) (i j : I) (ne : i ≠ j) :
    (u i j,v i j) = (u j i,v j i) := by
  obtain ⟨_,x,y⟩ := d.edge i j ne
  rw [x,y]

lemma expand (f : I → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ,← add_assoc]

structure Line where
  cut : ℤ
  bound : I → ℤ
  codes : List Code

structure Certificate where
  m : ℤ
  n : ℤ
  transfer : P → P → P → ℤ
  lines : I → Line

def Certificate.g (c : Certificate) (e : P) := c.m*e.1 + c.n*k e

def budget (a : I → P) (c : Certificate) :=
  c.m*(84 - 2*∑ i, (a i).1) + c.n*(-234 - 2*∑ i, k (a i))

def cost (a : I → P) (c : Certificate) : Cost :=
  fun i j e => c.g e + c.transfer (a i) (a j) e - c.transfer (a j) (a i) e

lemma neutral (d : Config a u v) (c : Certificate) :
    (∑ i, row (tab u v (cost a c)) i) = budget a c := by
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
  have formula (i : I) : row (onRow u v c.g) i =
      c.m*row u i + c.n*row (onRow u v k) i := by
    simp only [row, onRow, Certificate.g, sum_add_distrib, mul_sum]
  simp only [eq,formula,sum_sub_distrib,sum_add_distrib,← mul_sum,d.tx,d.tk,budget]
  omega

structure Projection where
  ok : Bool
  start : ℤ
  step : ℤ
  mask : ℕ

def image (a : I → P) (i : I) (g : Cost) (lo : ℤ) (p : Code) : Projection :=
  let t := costs a i p g
  let l := adj i
  ⟨l.all (fun j => (t j).all fun q => decide (0 ≤ q)), target a i p lo, p.D, bits t l⟩

def misses (n : ℕ) (z : Projection) : Bool :=
  let atN := z.start + z.step*n
  z.ok && !(decide (0 ≤ atN) && z.mask.testBit atN.toNat)

lemma exclude_at (d : Config a u v) (i : I) (g : Cost) (lo : ℤ) (p : Code) (n : ℕ)
    (e : lo+n = row (tab u v g) i)
    (hm : misses n (image a i g lo p) = true) : False := by
  have t := d.charged i p g
  unfold trial at t
  dsimp only at t
  rw [← e, show target a i p (lo+n) = target a i p lo + p.D*n by unfold target; ring] at t
  simp only [misses,image,Bool.and_eq_true,Bool.not_eq_true'] at hm
  obtain ⟨ht,hf⟩ := hm
  simp only [ht,Bool.not_true,Bool.false_or] at t
  exact Bool.noConfusion (hf.symm.trans t)

def validRow (a : I → P) (c : Certificate) (i : I) : Bool :=
  let l := c.lines i
  let hi := ∑ j ∈ N i, l.bound j
  decide (∀ j ∈ N i, ∀ e ∈ pool i j, cost a c i j e ≤ l.bound j) &&
    (List.range (hi-l.cut).toNat).all fun n =>
      (l.codes.map (image a i (cost a c) (l.cut+1))).any (misses n)

def valid (a : I → P) (c : Certificate) : Bool :=
  decide (∀ i : I, validRow a c i = true) &&
  decide ((∑ i, (c.lines i).cut) < budget a c)

lemma validated (d : Config a u v) (c : Certificate)
    (checked : valid a c = true) : False := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨rows,gap⟩ := checked
  have total : (∑ i, row (tab u v (cost a c)) i) ≤ ∑ i, (c.lines i).cut := by
    refine sum_le_sum fun i _ => ?_
    have q := rows i
    simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨bound, ex⟩ := q
    have top : row (tab u v (cost a c)) i ≤ ∑ j ∈ N i, (c.lines i).bound j :=
      sum_le_sum fun j hj => bound j hj _ (d.edge i j (mem_erase.mp hj).1.symm).1
    by_contra! h
    let n := (row (tab u v (cost a c)) i - (c.lines i).cut - 1).toNat
    have hn : n ∈ List.range ((∑ j ∈ N i, (c.lines i).bound j)-(c.lines i).cut).toNat :=
      List.mem_range.mpr (by dsimp [n]; omega)
    obtain ⟨z,hz,hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp ex n hn)
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact exclude_at d i (cost a c) ((c.lines i).cut+1) p n (by dsimp [n]; omega) hm
  rw [neutral d] at total
  omega

def emptyCost : Cost := fun _ _ _ => 0
lemma single (d : Config a u v) (i : I) (p : Code) (hf : trial a i p emptyCost 0 = false) : False := by
  have ht := d.charged i p emptyCost
  rw [show row (tab u v emptyCost) i = 0 by simp [row,tab,emptyCost]] at ht
  exact Bool.noConfusion (hf.symm.trans ht)

/- The two marked neighbours are placed last. We check the star if
   one of its last two edges is canonical or the two have the same
   colour. Two of the three internal edges always share a colour. -/
abbrev J := Fin 12
def first : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
def last : J → P := ![(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)]
def blue (e : P) := decide (e ∈ ([(1,-4),(-1,1),(-1,-8),(-2,-1),(4,-16),(-4,-32)] : List P))
def eligible (p q : P) := p = (4,2) ∨ q = (4,2) ∨ blue p = blue q
instance (p q : P) : Decidable (eligible p q) := by unfold eligible; infer_instance

def standard : I → P := ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]
def solved (a : I → P) := ∀ u v, Config a u v → a = standard

def tup (a : I → P) := (a 0, a 1, a 2, a 3, a 4, a 5)

lemma tup_inj {a b : I → P} (t : tup a = tup b) : a = b := by
  simp only [tup,Prod.mk.injEq] at t
  obtain ⟨t0,t1,t2,t3,t4,t5⟩ := t
  funext i
  fin_cases i <;> assumption

structure Short where
  tags : I → P
  pos : I
  code : Code

def quick (s : Short) := !trial s.tags s.pos s.code emptyCost 0

def handles (p q : P) : Prop :=
  ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
    h (first i) + h (first j) + h (first l) + h (first m) + h p + h q = 36 →
    solved ![first i,first j,first l,first m,p,q]

lemma combine (p q : P) (easy : List Short) (rest : List (I → P))
    (cover : ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
      h (first i) + h (first j) + h (first l) + h (first m) + h p + h q = 36 →
      (first i,first j,first l,first m,p,q) ∈
        easy.map (fun s => tup s.tags) ++ rest.map tup)
    (qe : easy.all quick = true) (cert : ∀ x ∈ rest, solved x) : handles p q := by
  intro i j ij l jl m lm hi u v d
  let a' : I → P := ![first i,first j,first l,first m,p,q]
  have mm : tup a' ∈ easy.map (fun s => tup s.tags) ++ rest.map tup :=
    cover i j ij l jl m lm hi
  rcases List.mem_append.mp mm with he|hr
  · obtain ⟨s,hs,eq⟩ := List.mem_map.mp he
    have hh := List.all_eq_true.mp qe s hs
    simp only [quick,Bool.not_eq_true'] at hh
    rw [tup_inj eq] at hh
    exact (single d s.pos s.code hh).elim
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp hr
    have hc := cert _ hb
    rw [tup_inj eq] at hc
    exact hc u v d

def Complete := ∀ p q : J, p ≤ q → eligible (last p) (last q) → handles (last p) (last q)

/- We only need one suitable marked centre. Divide the twelve internal
   labels into two colours. At least one centre has two edges of the same
   colour. A centre with even one canonical internal edge is also tested.

   The 48 permitted pairs give 1,243 sorted stars with the required total.
   The short tests exclude 1,084 by one row. The next 158 certificates
   bound a linear combination of the two totals at each row, allowing an
   antisymmetric transfer across each edge. Adding cancels every transfer.
   The sum of the upper bounds is strictly below the required total.

   Every catalogue and every certificate is checked by reduction in the
   kernel. The last case is the canonical star itself. -/
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 1536

/- Internal labels 0 and 0. -/
def w70 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨1195,4640,-607,-8023,80488⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨885,2144,556,2910,39618⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨1,-239,-135,-1247,9449⟩]⟩
  let l24 : Line := ⟨3,![4,4,4,4,4,4],[⟨479,-5529,-1448,-3199,81446⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l15,l21,l21,l24,l24]⟩

lemma certify70 : valid ![(1,2),(-1,16),(4,8),(4,8),(1,-4),(1,-4)] w70 = true := by decide +kernel

def w209 : Certificate :=
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨33,128,49,774,4911⟩]⟩
  let l21 : Line := ⟨-1,![4,4,4,4,8,8],[⟨899,-3206,2442,12238,153720⟩]⟩
  let l24 : Line := ⟨-7,![4,18,18,18,4,4],[⟨54,-149,-89,-485,8436⟩,⟨18,530,-413,-2314,46743⟩,⟨1255,-4517,1869,-688,82935⟩,⟨258,-4589,1901,7922,79351⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 7 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (4,8) then -14 else 0),
    ![l16,l21,l21,l21,l24,l24]⟩

lemma certify209 : valid ![(2,4),(4,8),(4,8),(4,8),(1,-4),(1,-4)] w209 = true := by decide +kernel

def easy2424_0 : List Short := [
  ⟨![(1,2),(1,2),(2,4),(-2,32),(1,-4),(1,-4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,8),(1,-4),(1,-4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,-4),(-2,32),(1,-4),(1,-4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,-1),(1,-4),(1,-4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,1),(1,-4),(1,-4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(-2,32),(1,-4),(1,-4)],1,⟨0,0,1,0,39⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,8),(1,-4),(1,-4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,1),(1,-4),(1,-4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(-1,16),(1,-4),(1,-4)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,8),(1,-4),(1,-4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-4,1),(1,-4),(1,-4)],0,⟨82,-293,89,0,6678⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(2,4),(1,-4),(1,-4)],4,⟨29,-154,37,0,1580⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,-1),(1,-4),(1,-4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(4,-1),(4,8),(4,8),(1,-4),(1,-4)],1,⟨8,-4,9,0,532⟩⟩]

lemma easy2424_0OK : easy2424_0.all quick = true := by decide +kernel

def easy2424_14 : List Short := [
  ⟨![(2,4),(-2,-4),(-2,32),(4,8),(1,-4),(1,-4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,-1),(1,-4),(1,-4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,8),(1,-4),(1,-4)],0,⟨0,1,0,0,10⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,-8),(1,-4),(1,-4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,1),(1,-4),(1,-4)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(-4,-8),(1,-4),(1,-4)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2424_14OK : easy2424_14.all quick = true := by decide +kernel

def rest2424 : List (I → P) := [![(1,2),(-1,16),(4,8),(4,8),(1,-4),(1,-4)],
  ![(2,4),(4,8),(4,8),(4,8),(1,-4),(1,-4)]]

lemma r2424 : handles (1,-4) (1,-4) := by
  apply combine _ _ (easy2424_0 ++ easy2424_14) rest2424
  · decide +kernel
  · simp only [List.all_append,easy2424_0OK,easy2424_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2424,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact fun _ _ d => (validated d w70 certify70).elim
    · exact fun _ _ d => (validated d w209 certify209).elim

/- Internal labels 0 and 2. -/
def w41 : Certificate :=
  let l12 : Line := ⟨57,![38,44,44,42,19,19],[⟨242,-822,441,-2188,86606⟩,⟨39,556,-103,-2725,124479⟩,⟨1295,977,-1195,6355,199236⟩]⟩
  let l15 : Line := ⟨81,![32,38,38,38,19,17],[⟨1000,-811,-1770,3232,126177⟩]⟩
  let l16 : Line := ⟨65,![34,38,38,38,19,19],[⟨205,1322,-354,1931,62131⟩,⟨331,6281,1964,-7598,271457⟩,⟨1371,-2176,398,3654,152388⟩]⟩
  let l24 : Line := ⟨105,![19,19,19,19,32,32],[⟨14,27,-18,-95,3931⟩]⟩
  let l26 : Line := ⟨45,![19,23,23,19,32,32],[⟨415,1355,209,-2293,83599⟩,⟨171,-1000,-228,1800,67125⟩,⟨1215,-1890,1498,6643,293207⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (-1,4) then 6 else
    if a = (1,2) ∧ b = (-1,16) ∧ e = (2,1) then 6 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (1,8) then -2 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (-1,4) then 4 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (2,1) then 4 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (4,-4) then -2 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then 19 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -4 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else 0),
    ![l12,l15,l15,l16,l24,l26]⟩

lemma certify41 : valid ![(1,2),(-1,16),(-1,16),(2,4),(1,-4),(-1,1)] w41 = true := by decide +kernel

def w86 : Certificate :=
  let l12 : Line := ⟨26,![8,8,8,8,8,16],[⟨903,-4383,-513,11360,147121⟩]⟩
  let l21 : Line := ⟨8,![11,8,8,8,9,23],[⟨2749,6598,4326,3155,256981⟩,⟨4091,6782,3529,5379,198409⟩,⟨1449,9032,-774,-8216,194951⟩]⟩
  let l24 : Line := ⟨23,![8,8,8,8,8,8],[⟨161,374,206,1323,14630⟩]⟩
  let l26 : Line := ⟨37,![8,16,16,16,12,8],[⟨329,-1329,-371,3989,56887⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,-1) then -3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then 2 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 4 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,-1) then 8 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 7 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -3 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (1,2) then 2 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then -8 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 15 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -8 else
    if a = (1,-4) ∧ b = (-1,1) ∧ e = (-1,1) then -7 else
    if a = (1,-4) ∧ b = (-1,1) ∧ e = (4,2) then -4 else 0),
    ![l12,l21,l21,l21,l24,l26]⟩

lemma certify86 : valid ![(1,2),(4,8),(4,8),(4,8),(1,-4),(-1,1)] w86 = true := by decide +kernel

def w101 : Certificate :=
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨545,-607,176,4977,30146⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨763,-1273,341,2770,41164⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨2230,5038,1027,4799,89209⟩]⟩
  let l24 : Line := ⟨15,![4,10,10,4,4,4],[⟨210,-1,148,724,5860⟩]⟩
  let l26 : Line := ⟨17,![4,4,4,4,4,4],[⟨663,-1000,193,4947,35744⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (4,-1) then -6 else 0),
    ![l14,l15,l15,l21,l24,l26]⟩

lemma certify101 : valid ![(-1,-2),(-1,16),(-1,16),(4,8),(1,-4),(-1,1)] w101 = true := by decide +kernel

def w153 : Certificate :=
  let l15 : Line := ⟨18,![8,8,8,8,12,8],[⟨911,7706,880,7472,111906⟩]⟩
  let l16 : Line := ⟨20,![8,8,8,8,12,13],[⟨455,2905,188,5845,64494⟩,⟨1517,-6124,-1156,8132,143951⟩,⟨4121,5620,-3722,-2743,205217⟩]⟩
  let l21 : Line := ⟨16,![10,8,8,8,9,8],[⟨2043,-2925,1140,6182,109054⟩,⟨4061,-7451,-4424,-3262,222422⟩,⟨1939,-12175,2934,8123,240322⟩]⟩
  let l24 : Line := ⟨27,![10,10,10,8,8,8],[⟨32,-16,-581,-4177,53587⟩]⟩
  let l26 : Line := ⟨35,![8,8,8,8,8,8],[⟨77,1294,-20,-3281,42640⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then 2 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (1,-1) then -2 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-1,4) then -2 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -2 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (1,2) then 10 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (4,8) then -2 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (-4,1) then 2 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -2 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (1,2) then 10 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (-1,16) then -2 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (4,8) then -2 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (-4,1) then 2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-2,32) then -2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 7 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -2 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (2,4) then -2 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-4,1) then 5 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -2 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then -2 else 0),
    ![l15,l16,l16,l21,l24,l26]⟩

lemma certify153 : valid ![(-1,16),(2,4),(2,4),(4,8),(1,-4),(-1,1)] w153 = true := by decide +kernel

def w220 : Certificate :=
  let l20 : Line := ⟨-83,![38,38,38,38,41,41],[⟨8,-2,-12,-7,374⟩,⟨62,-45,-66,-507,18873⟩,⟨1239,1530,1360,-511,104078⟩,⟨1871,1924,-1048,-7480,305291⟩]⟩
  let l21 : Line := ⟨-54,![38,38,38,38,41,50],[⟨85,1414,303,910,35949⟩,⟨2389,4927,-3944,7879,497832⟩,⟨8308,-10509,7949,4417,311116⟩,⟨367,-12177,-7594,3663,553899⟩]⟩
  let l24 : Line := ⟨-36,![41,41,41,41,26,26],[⟨57,338,166,2270,90609⟩,⟨480,675,-300,2537,117157⟩,⟨179,-1213,-1322,-1513,45959⟩,⟨187,-11513,-1645,5449,357203⟩]⟩
  let l26 : Line := ⟨80,![41,32,32,32,26,26],[⟨526,-2474,825,3242,124592⟩]⟩
  ⟨2,1,(fun a b e =>
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 11 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -15 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 9 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -13 else 0),
    ![l20,l21,l21,l21,l24,l26]⟩

lemma certify220 : valid ![(4,-1),(4,8),(4,8),(4,8),(1,-4),(-1,1)] w220 = true := by decide +kernel

def easy2426_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-2,32),(1,-4),(-1,1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(4,-1),(1,-4),(-1,1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,8),(1,-4),(-1,1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,-1),(1,-4),(-1,1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(-2,32),(1,-4),(-1,1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(4,8),(4,8),(1,-4),(-1,1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-2,32),(1,-4),(-1,1)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,1),(1,-4),(-1,1)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(-2,32),(1,-4),(-1,1)],3,⟨9,-8,5,0,307⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-2,-4),(1,-4),(-1,1)],3,⟨9,-14,1,0,178⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(4,-1),(1,-4),(-1,1)],3,⟨36,-43,26,0,1291⟩⟩,
  ⟨![(-1,16),(-1,16),(4,8),(-4,1),(1,-4),(-1,1)],3,⟨16,-152,-39,0,2151⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,-8),(1,-4),(-1,1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,1),(1,-4),(-1,1)],1,⟨1,-1,0,0,35⟩⟩]

lemma easy2426_0OK : easy2426_0.all quick = true := by decide +kernel

def easy2426_14 : List Short := [
  ⟨![(2,4),(2,4),(-2,32),(-4,1),(1,-4),(-1,1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,8),(1,-4),(-1,1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,-1),(1,-4),(-1,1)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2426_14OK : easy2426_14.all quick = true := by decide +kernel

def rest2426 : List (I → P) := [![(1,2),(-1,16),(-1,16),(2,4),(1,-4),(-1,1)],
  ![(1,2),(4,8),(4,8),(4,8),(1,-4),(-1,1)],
  ![(-1,-2),(-1,16),(-1,16),(4,8),(1,-4),(-1,1)],
  ![(-1,16),(2,4),(2,4),(4,8),(1,-4),(-1,1)],
  ![(4,-1),(4,8),(4,8),(4,8),(1,-4),(-1,1)]]

lemma r2426 : handles (1,-4) (-1,1) := by
  apply combine _ _ (easy2426_0 ++ easy2426_14) rest2426
  · decide +kernel
  · simp only [List.all_append,easy2426_0OK,easy2426_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2426,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w41 certify41).elim
    · exact fun _ _ d => (validated d w86 certify86).elim
    · exact fun _ _ d => (validated d w101 certify101).elim
    · exact fun _ _ d => (validated d w153 certify153).elim
    · exact fun _ _ d => (validated d w220 certify220).elim

/- Internal labels 0 and 3. -/
def w223 : Certificate :=
  let l21 : Line := ⟨-18,![39,39,39,39,45,45],[⟨2,21,-14,29,1899⟩,⟨14,16,15,9,583⟩,⟨72,-232,-80,173,12737⟩,⟨99,-592,-380,2164,116093⟩]⟩
  let l24 : Line := ⟨-30,![45,45,45,45,24,24],[⟨0,15,-10,-16,675⟩,⟨419,-1199,-471,-2668,110967⟩,⟨114,-605,-301,-272,8046⟩,⟨302,341,-318,1492,80448⟩]⟩
  let l27 : Line := ⟨-48,![45,45,45,45,24,24],[⟨2,30,10,-65,3699⟩,⟨2,-28,14,265,11651⟩,⟨41,76,-29,516,24691⟩,⟨6,-134,47,532,23338⟩]⟩
  ⟨3,1,(fun a b e =>
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -9 else 0),
    ![l21,l21,l21,l21,l24,l27]⟩

lemma certify223 : valid ![(4,8),(4,8),(4,8),(4,8),(1,-4),(-1,-8)] w223 = true := by decide +kernel

def easy2427_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,32),(4,8),(1,-4),(-1,-8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(-2,32),(1,-4),(-1,-8)],5,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-1,16),(1,-4),(-1,-8)],4,⟨19,-31,21,0,826⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,8),(1,-4),(-1,-8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(4,-1),(1,-4),(-1,-8)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(-2,32),(1,-4),(-1,-8)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(4,-1),(1,-4),(-1,-8)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(4,8),(1,-4),(-1,-8)],4,⟨17,-52,33,0,1570⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,32),(-4,-8),(1,-4),(-1,-8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,1),(1,-4),(-1,-8)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(-2,32),(1,-4),(-1,-8)],3,⟨6,-19,2,0,281⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(-2,32),(1,-4),(-1,-8)],5,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(4,8),(1,-4),(-1,-8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,8),(1,-4),(-1,-8)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2427_0OK : easy2427_0.all quick = true := by decide +kernel

def rest2427 : List (I → P) := [![(4,8),(4,8),(4,8),(4,8),(1,-4),(-1,-8)]]

lemma r2427 : handles (1,-4) (-1,-8) := by
  apply combine _ _ (easy2427_0) rest2427
  · decide +kernel
  · exact easy2427_0OK
  · intro y hy
    simp only [rest2427,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact fun _ _ d => (validated d w223 certify223).elim

/- Internal labels 0 and 6. -/
def easy2430_0 : List Short := [
  ⟨![(1,2),(1,2),(2,4),(-2,32),(1,-4),(-2,-1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,8),(1,-4),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,-4),(-2,32),(1,-4),(-2,-1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(4,8),(4,8),(1,-4),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,-1),(1,-4),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,1),(1,-4),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(-2,32),(1,-4),(-2,-1)],1,⟨0,0,1,0,39⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,8),(1,-4),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,1),(1,-4),(-2,-1)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(-1,16),(1,-4),(-2,-1)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,8),(1,-4),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-4,1),(1,-4),(-2,-1)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(2,4),(1,-4),(-2,-1)],5,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,-1),(1,-4),(-2,-1)],1,⟨1,-3,1,0,72⟩⟩]

lemma easy2430_0OK : easy2430_0.all quick = true := by decide +kernel

def easy2430_14 : List Short := [
  ⟨![(-1,16),(4,-1),(4,8),(4,8),(1,-4),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(4,8),(1,-4),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,-1),(1,-4),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,8),(4,8),(4,8),(1,-4),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,8),(1,-4),(-2,-1)],0,⟨0,1,0,0,10⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,-8),(1,-4),(-2,-1)],0,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,1),(1,-4),(-2,-1)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(-4,-8),(1,-4),(-2,-1)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2430_14OK : easy2430_14.all quick = true := by decide +kernel

def rest2430 : List (I → P) := []

lemma r2430 : handles (1,-4) (-2,-1) := by
  apply combine _ _ (easy2430_0 ++ easy2430_14) rest2430
  · decide +kernel
  · simp only [List.all_append,easy2430_0OK,easy2430_14OK,Bool.and_true]
  · simp [rest2430]

/- Internal labels 0 and 8. -/
def w12 : Certificate :=
  let l12 : Line := ⟨94,![46,46,54,54,35,30],[⟨126,-197,-447,2241,105727⟩,⟨1475,-4704,987,-7424,386202⟩,⟨2024,-6015,-1852,-4430,341466⟩,⟨4057,2224,1005,4481,268114⟩,⟨1546,-5468,-381,4010,227125⟩]⟩
  let l15 : Line := ⟨92,![38,38,46,38,22,35],[⟨881,-1709,455,4521,241011⟩]⟩
  let l21 : Line := ⟨62,![38,38,54,46,30,30],[⟨437,1313,-104,368,22674⟩,⟨1751,-2534,1914,8449,468075⟩,⟨5674,20475,-627,-4502,431615⟩]⟩
  let l24 : Line := ⟨181,![35,35,66,66,47,47],[⟨78,-1859,-387,2828,118249⟩]⟩
  let l32 : Line := ⟨144,![40,40,35,40,47,47],[⟨255,-814,251,-1238,55394⟩]⟩
  ⟨8,-1,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (2,1) then 8 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (2,1) then 8 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (2,4) then 5 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (-2,32) then -21 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (-1,16) then -5 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -5 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-1,4) then 10 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (2,1) then -8 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (4,-1) then 8 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (4,8) then -31 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (1,2) then 5 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (2,4) then -5 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (4,-1) then 3 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 10 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -47 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (4,-1) then 8 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (4,8) then -31 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-4,1) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -5 else 0),
    ![l12,l12,l15,l21,l24,l32]⟩

lemma certify12 : valid ![(1,2),(1,2),(-1,16),(4,8),(1,-4),(4,2)] w12 = true := by decide +kernel

def w68 : Certificate :=
  let l12 : Line := ⟨24,![8,8,12,8,8,8],[⟨1481,6211,195,12919,146553⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨297,1,217,1244,18895⟩]⟩
  let l20 : Line := ⟨-23,![8,8,8,8,8,8],[⟨337,40,361,755,20230⟩,⟨1124,-411,-1842,-452,87674⟩,⟨438,1833,-2133,1957,100157⟩,⟨1937,-3977,1605,7889,176949⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨303,306,149,802,13064⟩]⟩
  let l24 : Line := ⟨30,![8,8,21,8,8,8],[⟨17,-724,-233,1143,23300⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨244,-817,-244,14,20896⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,-1) ∧ e = (2,1) then 8 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (-2,32) then -2 else
    if a = (4,-1) ∧ b = (1,-4) ∧ e = (-2,32) then -25 else 0),
    ![l12,l15,l20,l21,l24,l32]⟩

lemma certify68 : valid ![(1,2),(-1,16),(4,-1),(4,8),(1,-4),(4,2)] w68 = true := by decide +kernel

def w81 : Certificate :=
  let l12 : Line := ⟨42,![45,45,45,45,69,75],[⟨749,2947,-454,-7650,590523⟩,⟨942,2269,1468,-5788,526295⟩,⟨4253,-14203,7419,5745,506827⟩,⟨3378,3875,-4889,-8564,739096⟩,⟨6278,-16190,-2850,8237,864236⟩,⟨2726,16975,-6977,6025,712059⟩,⟨4220,7194,-3211,8141,748278⟩,⟨971,15697,-7991,7910,905511⟩,⟨3966,14513,1004,7105,626208⟩]⟩
  let l16 : Line := ⟨43,![45,45,45,45,69,69],[⟨248,1105,-31,-2633,192891⟩,⟨1339,-2320,1745,7146,470916⟩,⟨3728,-4627,2260,-2691,266941⟩,⟨2846,6532,-314,-8133,617835⟩]⟩
  let l21 : Line := ⟨24,![65,54,45,45,69,66],[⟨1291,2295,1785,4765,288288⟩,⟨5598,10008,8145,6883,446916⟩,⟨8359,13921,7941,4569,408156⟩,⟨4484,-17149,4853,8193,579750⟩,⟨4207,-13408,6520,-7728,864019⟩,⟨7146,-32883,11648,3466,668259⟩,⟨14996,26277,4676,3056,701451⟩,⟨13329,44621,2897,3866,789905⟩]⟩
  let l24 : Line := ⟨80,![69,69,69,69,39,39],[⟨1401,961,867,8391,809557⟩,⟨899,-4222,-1071,-7228,480793⟩,⟨636,-3316,2040,-7549,618673⟩,⟨817,-2021,-54,-4724,329969⟩]⟩
  let l32 : Line := ⟨65,![63,69,72,72,39,39],[⟨321,-149,8,2687,187150⟩,⟨855,-293,-1875,6963,580981⟩,⟨2125,3919,1233,7914,538525⟩,⟨1139,-11449,-1889,-5986,382699⟩]⟩
  ⟨9,1,(fun a b e =>
    if a = (1,2) ∧ b = (2,4) ∧ e = (1,8) then 14 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (-2,2) then -32 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then 3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then -42 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -20 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 1 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (1,2) then 71 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (-1,16) then -4 else
    if a = (1,2) ∧ b = (1,-4) ∧ e = (-2,32) then -85 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 55 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (-1,16) then -8 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,-1) then 6 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -11 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-1,4) then 3 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then 3 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then -9 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-4,16) then 4 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (1,2) then 50 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (-1,16) then -6 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (4,8) then -21 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 23 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 50 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-1,16) then -24 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (2,4) then -1 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-2,-4) then 12 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (4,8) then -21 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (-4,1) then 29 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 46 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -5 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 31 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,-1) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -8 else 0),
    ![l12,l16,l21,l21,l24,l32]⟩

lemma certify81 : valid ![(1,2),(2,4),(4,8),(4,8),(1,-4),(4,2)] w81 = true := by decide +kernel

def w125 : Certificate :=
  let l14 : Line := ⟨-10,![4,4,4,4,4,4],[⟨2372,6637,2023,12292,138476⟩]⟩
  let l21 : Line := ⟨13,![13,4,4,4,12,4],[⟨1413,-1023,2479,10316,123274⟩]⟩
  let l24 : Line := ⟨-3,![4,4,4,4,4,4],[⟨289,1393,981,3406,48391⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨3,-93,-24,-421,2470⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (2,1) then -11 else
    if a = (4,8) ∧ b = (1,-4) ∧ e = (1,2) then 11 else 0),
    ![l14,l21,l21,l21,l24,l32]⟩

lemma certify125 : valid ![(-1,-2),(4,8),(4,8),(4,8),(1,-4),(4,2)] w125 = true := by decide +kernel

def w141 : Certificate :=
  let l15 : Line := ⟨50,![36,36,36,36,21,21],[⟨463,-675,-124,1727,58368⟩,⟨305,-970,-289,1446,49044⟩,⟨31,969,-214,2492,87175⟩,⟨213,-520,110,-2803,101739⟩,⟨220,-245,296,2557,100471⟩,⟨1420,1692,-239,4730,166222⟩]⟩
  let l16 : Line := ⟨79,![36,36,36,36,21,21],[⟨1000,-2286,987,-4295,150531⟩]⟩
  let l22 : Line := ⟨9,![36,36,36,36,21,21],[⟨9,3,-44,-365,15492⟩,⟨198,-281,32,1996,69568⟩,⟨179,-315,-176,2818,92711⟩,⟨189,1132,-357,-2609,120742⟩]⟩
  let l24 : Line := ⟨93,![21,21,21,21,33,33],[⟨60,481,-202,1320,47556⟩]⟩
  let l32 : Line := ⟨84,![21,21,21,21,33,33],[⟨28,22,77,-259,7628⟩]⟩
  ⟨3,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then -5 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,-8) then 5 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -14 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (4,-1) then -14 else
    if a = (2,4) ∧ b = (-4,1) ∧ e = (4,32) then 19 else
    if a = (-4,1) ∧ b = (4,2) ∧ e = (4,-1) then -14 else 0),
    ![l15,l15,l16,l22,l24,l32]⟩

lemma certify141 : valid ![(-1,16),(-1,16),(2,4),(-4,1),(1,-4),(4,2)] w141 = true := by decide +kernel

def w150 : Certificate :=
  let l15 : Line := ⟨14,![8,8,8,8,13,8],[⟨551,3568,1488,12860,153514⟩]⟩
  let l16 : Line := ⟨13,![8,8,8,8,13,19],[⟨1865,-1685,689,4328,77740⟩,⟨1269,2619,-3193,5149,150638⟩,⟨1205,-10251,1989,-2500,134110⟩]⟩
  let l24 : Line := ⟨16,![9,9,9,9,8,8],[⟨258,-5351,-1597,-9194,113187⟩]⟩
  let l32 : Line := ⟨54,![19,20,20,20,14,8],[⟨647,1827,133,3866,87877⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (1,2) then 11 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (4,8) then -1 else
    if a = (-1,16) ∧ b = (1,-4) ∧ e = (-4,1) then 5 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -12 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-2,-4) then 11 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (4,-1) then -11 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-4,-8) then 12 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (1,2) then 11 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (-1,16) then -1 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (4,8) then -1 else
    if a = (2,4) ∧ b = (1,-4) ∧ e = (-4,1) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -10 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then -11 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,-1) then 11 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -12 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-4,1) then 11 else
    if a = (1,-4) ∧ b = (4,2) ∧ e = (-2,8) then 2 else
    if a = (1,-4) ∧ b = (4,2) ∧ e = (4,2) then -6 else 0),
    ![l15,l16,l16,l16,l24,l32]⟩

lemma certify150 : valid ![(-1,16),(2,4),(2,4),(2,4),(1,-4),(4,2)] w150 = true := by decide +kernel

def w172 : Certificate :=
  let l15 : Line := ⟨14,![8,8,8,8,8,8],[⟨232,2080,-717,-3898,53330⟩]⟩
  let l18 : Line := ⟨16,![8,8,8,8,8,8],[⟨1866,1421,1029,8628,100187⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨562,2149,556,3430,49452⟩]⟩
  let l24 : Line := ⟨30,![8,8,8,8,8,8],[⟨2,-54,-18,-97,1304⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨715,-1707,-272,-4583,44098⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l18,l21,l21,l24,l32]⟩

lemma certify172 : valid ![(-1,16),(-2,-4),(4,8),(4,8),(1,-4),(4,2)] w172 = true := by decide +kernel

def w207 : Certificate :=
  let l16 : Line := ⟨-9,![39,39,39,39,45,45],[⟨0,-12,-2,89,4173⟩,⟨11,-24,10,-23,1404⟩,⟨34,-253,-85,402,23282⟩,⟨288,997,382,-2358,133254⟩]⟩
  let l20 : Line := ⟨-81,![39,39,39,39,45,45],[⟨14,31,14,22,820⟩,⟨6,0,-13,-19,720⟩,⟨0,-207,48,5,2838⟩,⟨180,-274,-453,-2281,97206⟩]⟩
  let l21 : Line := ⟨-45,![39,39,39,39,45,45],[⟨66,-168,-45,-100,3624⟩,⟨437,2668,-424,-7891,370536⟩,⟨582,-901,63,-5813,266467⟩]⟩
  let l24 : Line := ⟨-21,![45,45,45,45,24,24],[⟨1529,430,1755,1344,38114⟩]⟩
  let l32 : Line := ⟨-3,![45,45,45,45,24,24],[⟨8,39,-15,-50,2208⟩,⟨211,464,99,2398,108023⟩,⟨248,849,0,2517,117405⟩,⟨360,842,-100,1811,88343⟩,⟨115,574,178,-2352,118791⟩]⟩
  ⟨3,1,(fun _ _ _ => 0),
    ![l16,l20,l21,l21,l24,l32]⟩

lemma certify207 : valid ![(2,4),(4,-1),(4,8),(4,8),(1,-4),(4,2)] w207 = true := by decide +kernel

def w228 : Certificate :=
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨2436,7360,2083,8930,151045⟩]⟩
  let l22 : Line := ⟨4,![4,4,4,4,4,4],[⟨1571,-7033,172,11891,115318⟩]⟩
  let l24 : Line := ⟨15,![4,4,4,4,4,4],[⟨5,53,248,1103,11096⟩]⟩
  let l32 : Line := ⟨15,![5,5,5,4,4,4],[⟨195,-2518,63,-4150,34499⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -3 else 0),
    ![l21,l21,l21,l22,l24,l32]⟩

lemma certify228 : valid ![(4,8),(4,8),(4,8),(-4,1),(1,-4),(4,2)] w228 = true := by decide +kernel

def easy2432_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,-2),(-2,32),(1,-4),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(-4,1),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-2,32),(1,-4),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,-1),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(-2,-4),(-2,32),(1,-4),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,-32),(-2,32),(-2,32),(1,-4),(4,2)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(-4,1),(1,-4),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,-8),(1,-4),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,-1),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(4,8),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,-8),(1,-4),(4,2)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(2,4),(1,-4),(4,2)],4,⟨103,419,-120,0,6305⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(4,8),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,-1),(1,-4),(4,2)],1,⟨1,0,0,0,33⟩⟩]

lemma easy2432_0OK : easy2432_0.all quick = true := by decide +kernel

def easy2432_14 : List Short := [
  ⟨![(-1,16),(-1,16),(-1,16),(-4,-8),(1,-4),(4,2)],3,⟨9,-35,6,0,303⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,-4),(-2,32),(1,-4),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(4,8),(1,-4),(4,2)],4,⟨5,-8,8,0,401⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(4,-1),(1,-4),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,-1),(1,-4),(4,2)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(-4,1),(1,-4),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(-4,1),(1,-4),(4,2)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,-8),(1,-4),(4,2)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2432_14OK : easy2432_14.all quick = true := by decide +kernel

def rest2432 : List (I → P) := [![(1,2),(1,2),(-1,16),(4,8),(1,-4),(4,2)],
  ![(1,2),(-1,16),(4,-1),(4,8),(1,-4),(4,2)],
  ![(1,2),(2,4),(4,8),(4,8),(1,-4),(4,2)],
  ![(-1,-2),(4,8),(4,8),(4,8),(1,-4),(4,2)],
  ![(-1,16),(-1,16),(2,4),(-4,1),(1,-4),(4,2)],
  ![(-1,16),(2,4),(2,4),(2,4),(1,-4),(4,2)],
  ![(-1,16),(-2,-4),(4,8),(4,8),(1,-4),(4,2)],
  ![(2,4),(4,-1),(4,8),(4,8),(1,-4),(4,2)],
  ![(4,8),(4,8),(4,8),(-4,1),(1,-4),(4,2)]]

lemma r2432 : handles (1,-4) (4,2) := by
  apply combine _ _ (easy2432_0 ++ easy2432_14) rest2432
  · decide +kernel
  · simp only [List.all_append,easy2432_0OK,easy2432_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2432,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w12 certify12).elim
    · exact fun _ _ d => (validated d w68 certify68).elim
    · exact fun _ _ d => (validated d w81 certify81).elim
    · exact fun _ _ d => (validated d w125 certify125).elim
    · exact fun _ _ d => (validated d w141 certify141).elim
    · exact fun _ _ d => (validated d w150 certify150).elim
    · exact fun _ _ d => (validated d w172 certify172).elim
    · exact fun _ _ d => (validated d w207 certify207).elim
    · exact fun _ _ d => (validated d w228 certify228).elim

/- Internal labels 0 and 9. -/
def w177 : Certificate :=
  let l15 : Line := ⟨-5,![4,7,7,7,4,4],[⟨1190,6054,-1678,-10111,99073⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨682,1508,663,4784,36859⟩]⟩
  let l24 : Line := ⟨6,![4,4,4,4,4,4],[⟨119,-371,312,1006,11548⟩]⟩
  let l33 : Line := ⟨12,![4,4,4,4,4,4],[⟨72,-839,-252,-1373,10508⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-2,2) then -3 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then 3 else 0),
    ![l15,l21,l21,l21,l24,l33]⟩

lemma certify177 : valid ![(-1,16),(4,8),(4,8),(4,8),(1,-4),(4,-16)] w177 = true := by decide +kernel

def easy2433_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(-2,32),(1,-4),(4,-16)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(4,-1),(1,-4),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,8),(1,-4),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(-2,32),(-4,-8),(1,-4),(4,-16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(-2,32),(1,-4),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(-2,32),(1,-4),(4,-16)],0,⟨0,0,1,0,39⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(4,8),(1,-4),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(2,4),(1,-4),(4,-16)],4,⟨46,-331,91,0,3295⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,8),(1,-4),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(4,-1),(1,-4),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,8),(1,-4),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,1),(1,-4),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(-4,-8),(1,-4),(4,-16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(-4,1),(1,-4),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2433_0OK : easy2433_0.all quick = true := by decide +kernel

def rest2433 : List (I → P) := [![(-1,16),(4,8),(4,8),(4,8),(1,-4),(4,-16)]]

lemma r2433 : handles (1,-4) (4,-16) := by
  apply combine _ _ (easy2433_0) rest2433
  · decide +kernel
  · exact easy2433_0OK
  · intro y hy
    simp only [rest2433,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact fun _ _ d => (validated d w177 certify177).elim

/- Internal labels 0 and 11. -/
def easy2435_0 : List Short := [
  ⟨![(1,2),(-2,32),(-2,32),(4,8),(1,-4),(-4,-32)],5,⟨0,1,0,0,13⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-2,32),(1,-4),(-4,-32)],5,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-2,32),(1,-4),(-4,-32)],5,⟨0,1,0,0,14⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(4,8),(1,-4),(-4,-32)],5,⟨0,1,0,0,13⟩⟩]

lemma easy2435_0OK : easy2435_0.all quick = true := by decide +kernel

def rest2435 : List (I → P) := []

lemma r2435 : handles (1,-4) (-4,-32) := by
  apply combine _ _ (easy2435_0) rest2435
  · decide +kernel
  · exact easy2435_0OK
  · simp [rest2435]

/- Internal labels 1 and 1. -/
def easy2525_0 : List Short := [
  ⟨![(1,2),(1,2),(2,-32),(-2,-4),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(1,-16),(-1,-2),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(1,-16),(-4,1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(2,-32),(4,8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(-2,-4),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(2,-32),(-2,-4),(4,-1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(1,-16),(-1,16),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,-2),(4,-1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(2,4),(-2,-4),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(2,-32),(-2,32),(1,32),(1,32)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(4,-1),(-4,1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(4,8),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,-4),(-2,-4),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(2,-32),(4,-1),(4,8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩]

lemma easy2525_0OK : easy2525_0.all quick = true := by decide +kernel

def easy2525_14 : List Short := [
  ⟨![(1,-16),(-2,-4),(-2,-4),(-4,1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-2,-4),(4,-1),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(2,-32),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-4,-8),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,-32),(-4,-8),(1,32),(1,32)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(2,4),(2,-32),(-4,1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-4,1),(-4,-8),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(2,-32),(1,32),(1,32)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(2,-32),(-4,1),(-4,-8),(1,32),(1,32)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(2,4),(2,-32),(-4,-8),(1,32),(1,32)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(2,-32),(-4,1),(-4,1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(-4,-8),(-4,-8),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,-4),(4,8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,-32),(-2,-4),(4,-1),(4,-1),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩]

lemma easy2525_14OK : easy2525_14.all quick = true := by decide +kernel

def easy2525_28 : List Short := [
  ⟨![(-2,-4),(-2,-4),(-2,-4),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(-4,1),(-4,1),(-4,-8),(-4,-8),(1,32),(1,32)],4,⟨0,0,0,0,0⟩⟩]

lemma easy2525_28OK : easy2525_28.all quick = true := by decide +kernel

def rest2525 : List (I → P) := []

lemma r2525 : handles (1,32) (1,32) := by
  apply combine _ _ (easy2525_0 ++ easy2525_14 ++ easy2525_28) rest2525
  · decide +kernel
  · simp only [List.all_append,easy2525_0OK,easy2525_14OK,easy2525_28OK,Bool.and_true]
  · simp [rest2525]

/- Internal labels 1 and 4. -/
def easy2528_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-2,-4),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(1,-16),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-2,-4),(4,-1),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(1,-16),(-2,32),(1,32),(2,-2)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(4,-1),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,-2),(2,4),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(2,-32),(1,32),(2,-2)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-1,16),(-4,1),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(-4,-8),(1,32),(2,-2)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,2),(2,4),(-4,1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,-4),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(4,-1),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2528_0OK : easy2528_0.all quick = true := by decide +kernel

def easy2528_14 : List Short := [
  ⟨![(1,-16),(1,-16),(-2,32),(4,-1),(1,32),(2,-2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,16),(2,4),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(2,4),(2,4),(2,4),(1,32),(2,-2)],4,⟨1,-3,1,0,57⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,-4),(-2,32),(1,32),(2,-2)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-2,-4),(4,8),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(4,-1),(4,-1),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,-2),(4,8),(1,32),(2,-2)],4,⟨0,0,1,0,21⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-2,-4),(1,32),(2,-2)],4,⟨0,0,1,0,30⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(4,-1),(1,32),(2,-2)],4,⟨0,0,1,0,21⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,8),(-4,1),(1,32),(2,-2)],4,⟨1,1,0,0,40⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,-1),(-4,-8),(1,32),(2,-2)],4,⟨0,0,1,0,36⟩⟩]

lemma easy2528_14OK : easy2528_14.all quick = true := by decide +kernel

def easy2528_28 : List Short := [
  ⟨![(-1,-2),(2,4),(2,4),(-2,-4),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(2,4),(2,-32),(-2,32),(1,32),(2,-2)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(2,4),(4,-1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(2,4),(4,8),(-4,-8),(1,32),(2,-2)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(-2,32),(-4,-8),(-4,-8),(1,32),(2,-2)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(4,8),(-4,1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(4,-1),(1,32),(2,-2)],2,⟨0,0,1,0,42⟩⟩,
  ⟨![(-1,16),(2,4),(2,-32),(4,8),(1,32),(2,-2)],2,⟨1,0,0,0,15⟩⟩,
  ⟨![(-1,16),(2,4),(-2,-4),(-4,-8),(1,32),(2,-2)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(-4,-8),(1,32),(2,-2)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-2,-4),(-4,1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(4,-1),(-4,1),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(4,8),(-4,-8),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩]

lemma easy2528_28OK : easy2528_28.all quick = true := by decide +kernel

def easy2528_42 : List Short := [
  ⟨![(2,4),(2,4),(4,-1),(-4,-8),(1,32),(2,-2)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-4,1),(1,32),(2,-2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(4,-1),(-4,1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(2,4),(4,8),(-4,1),(-4,-8),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-2,-4),(-2,-4),(4,-1),(4,8),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(4,-1),(1,32),(2,-2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,32),(-4,1),(-4,-8),(-4,-8),(1,32),(2,-2)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(4,8),(-4,1),(-4,1),(-4,1),(1,32),(2,-2)],4,⟨1,-1,0,0,44⟩⟩]

lemma easy2528_42OK : easy2528_42.all quick = true := by decide +kernel

def rest2528 : List (I → P) := []

lemma r2528 : handles (1,32) (2,-2) := by
  apply combine _ _ (easy2528_0 ++ easy2528_14 ++ easy2528_28 ++ easy2528_42) rest2528
  · decide +kernel
  · simp only [List.all_append,easy2528_0OK,easy2528_14OK,easy2528_28OK,easy2528_42OK,Bool.and_true]
  · simp [rest2528]

/- Internal labels 1 and 5. -/
def easy2529_0 : List Short := [
  ⟨![(1,2),(1,2),(1,-16),(-2,-4),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(1,-16),(4,8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(-2,-4),(4,-1),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,-2),(-4,-8),(1,32),(2,16)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(2,-32),(1,32),(2,16)],3,⟨1,1,0,0,24⟩⟩,
  ⟨![(1,2),(-1,-2),(-4,1),(-4,-8),(1,32),(2,16)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-1,16),(2,-32),(-4,1),(1,32),(2,16)],2,⟨1,1,0,0,24⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(2,-32),(1,32),(2,16)],3,⟨1,0,0,0,15⟩⟩,
  ⟨![(1,2),(2,4),(-4,-8),(-4,-8),(1,32),(2,16)],2,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,-4),(-2,-4),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-4,1),(-4,1),(-4,-8),(1,32),(2,16)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,-16),(1,-16),(1,-16),(-2,32),(1,32),(2,16)],4,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(4,-1),(4,8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,-2),(2,4),(1,32),(2,16)],0,⟨1,-3,1,0,57⟩⟩]

lemma easy2529_0OK : easy2529_0.all quick = true := by decide +kernel

def easy2529_14 : List Short := [
  ⟨![(1,-16),(-1,-2),(-1,16),(-4,-8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-1,-2),(2,4),(-4,1),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(2,-32),(1,32),(2,16)],3,⟨1,1,0,0,24⟩⟩,
  ⟨![(1,-16),(-1,16),(-4,1),(-4,-8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,4),(2,4),(-4,-8),(1,32),(2,16)],3,⟨7,22,-5,0,349⟩⟩,
  ⟨![(1,-16),(2,4),(-4,1),(-4,1),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,-4),(4,8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-2,-4),(4,-1),(4,-1),(1,32),(2,16)],0,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,-2),(-2,-4),(1,32),(2,16)],0,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,-4),(-4,1),(1,32),(2,16)],0,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,-1),(-4,-8),(1,32),(2,16)],3,⟨0,0,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,-32),(4,-1),(1,32),(2,16)],2,⟨0,0,1,0,42⟩⟩,
  ⟨![(-1,-2),(2,4),(2,-32),(4,8),(1,32),(2,16)],2,⟨1,0,0,0,15⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,-4),(-4,-8),(1,32),(2,16)],3,⟨1,-3,1,0,45⟩⟩]

lemma easy2529_14OK : easy2529_14.all quick = true := by decide +kernel

def easy2529_28 : List Short := [
  ⟨![(-1,-2),(2,-32),(-2,32),(-4,-8),(1,32),(2,16)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-4,1),(-4,1),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(4,-1),(-4,1),(-4,-8),(1,32),(2,16)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(4,8),(-4,-8),(-4,-8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,16),(2,4),(2,-32),(-2,-4),(1,32),(2,16)],2,⟨1,1,0,0,24⟩⟩,
  ⟨![(-1,16),(2,-32),(2,-32),(-2,32),(1,32),(2,16)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(2,-32),(4,-1),(-4,1),(1,32),(2,16)],1,⟨1,1,0,0,24⟩⟩,
  ⟨![(-1,16),(2,-32),(4,8),(-4,-8),(1,32),(2,16)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-2,-4),(-4,-8),(-4,-8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(2,4),(2,4),(2,-32),(4,-1),(1,32),(2,16)],2,⟨1,0,0,0,15⟩⟩,
  ⟨![(2,4),(2,-32),(4,8),(-4,1),(1,32),(2,16)],1,⟨1,0,0,0,15⟩⟩,
  ⟨![(2,4),(-2,-4),(-4,1),(-4,-8),(1,32),(2,16)],3,⟨0,1,0,0,10⟩⟩,
  ⟨![(2,4),(4,-1),(-4,-8),(-4,-8),(1,32),(2,16)],2,⟨1,-3,1,0,45⟩⟩,
  ⟨![(2,-32),(-2,32),(-4,1),(-4,-8),(1,32),(2,16)],0,⟨0,0,0,0,0⟩⟩]

lemma easy2529_28OK : easy2529_28.all quick = true := by decide +kernel

def easy2529_42 : List Short := [
  ⟨![(-2,-4),(-2,-4),(-2,-4),(4,-1),(1,32),(2,16)],0,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-2,-4),(-4,1),(-4,1),(-4,1),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(4,-1),(-4,1),(-4,1),(-4,-8),(1,32),(2,16)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(4,8),(-4,1),(-4,-8),(-4,-8),(1,32),(2,16)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2529_42OK : easy2529_42.all quick = true := by decide +kernel

def rest2529 : List (I → P) := []

lemma r2529 : handles (1,32) (2,16) := by
  apply combine _ _ (easy2529_0 ++ easy2529_14 ++ easy2529_28 ++ easy2529_42) rest2529
  · decide +kernel
  · simp only [List.all_append,easy2529_0OK,easy2529_14OK,easy2529_28OK,easy2529_42OK,Bool.and_true]
  · simp [rest2529]

/- Internal labels 1 and 7. -/
def easy2531_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(1,-16),(2,4),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-1,-2),(-2,-4),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-2,-4),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(4,-1),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(-1,-2),(4,8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-2,-4),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(4,-1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(4,8),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,-4),(4,-1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(2,4),(-2,-4),(-2,-4),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(2,-32),(-2,-4),(-2,32),(1,32),(-2,8)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(2,-32),(4,8),(4,8),(1,32),(-2,8)],1,⟨1,0,0,0,15⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2531_0OK : easy2531_0.all quick = true := by decide +kernel

def easy2531_14 : List Short := [
  ⟨![(1,2),(-2,-4),(4,8),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(4,-1),(4,-1),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,-2),(-2,32),(1,32),(-2,8)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,16),(4,8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-4,1),(1,32),(-2,8)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-1,-2),(4,-1),(4,8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,-4),(4,-1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,4),(-2,-4),(4,8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,4),(4,-1),(4,-1),(1,32),(-2,8)],0,⟨1,-3,1,0,57⟩⟩,
  ⟨![(1,-16),(2,-32),(-2,32),(4,8),(1,32),(-2,8)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(-4,-8),(1,32),(-2,8)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(4,-1),(4,8),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(4,8),(4,8),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,-2),(2,4),(1,32),(-2,8)],4,⟨0,0,1,0,21⟩⟩]

lemma easy2531_14OK : easy2531_14.all quick = true := by decide +kernel

def easy2531_28 : List Short := [
  ⟨![(-1,-2),(-1,-2),(-1,16),(-4,-8),(1,32),(-2,8)],4,⟨0,0,1,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-4,1),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(2,-32),(1,32),(-2,8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,-2),(-1,16),(-4,1),(-4,-8),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(-4,-8),(1,32),(-2,8)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(2,4),(-4,1),(-4,1),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,-4),(4,8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-2,-4),(4,-1),(4,-1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-4,1),(1,32),(-2,8)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(2,-32),(1,32),(-2,8)],3,⟨1,0,0,0,15⟩⟩,
  ⟨![(-1,16),(2,4),(-4,-8),(-4,-8),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,-4),(-2,-4),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,16),(-4,1),(-4,1),(-4,-8),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(2,4),(2,4),(-4,1),(-4,-8),(1,32),(-2,8)],3,⟨1,-3,1,0,45⟩⟩]

lemma easy2531_28OK : easy2531_28.all quick = true := by decide +kernel

def easy2531_42 : List Short := [
  ⟨![(2,4),(-2,-4),(-2,-4),(4,-1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(2,4),(-4,1),(-4,1),(-4,1),(1,32),(-2,8)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,32),(4,-1),(1,32),(-2,8)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,-32),(4,-1),(4,8),(4,8),(1,32),(-2,8)],0,⟨1,0,0,0,15⟩⟩,
  ⟨![(-2,-4),(-2,-4),(4,8),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(-4,1),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,8),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(4,-1),(4,-1),(4,-1),(-4,-8),(1,32),(-2,8)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2531_42OK : easy2531_42.all quick = true := by decide +kernel

def rest2531 : List (I → P) := []

lemma r2531 : handles (1,32) (-2,8) := by
  apply combine _ _ (easy2531_0 ++ easy2531_14 ++ easy2531_28 ++ easy2531_42) rest2531
  · decide +kernel
  · simp only [List.all_append,easy2531_0OK,easy2531_14OK,easy2531_28OK,easy2531_42OK,Bool.and_true]
  · simp [rest2531]

/- Internal labels 1 and 8. -/
def easy2532_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(1,-16),(2,4),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-1,-2),(-2,-4),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-2,-4),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(4,-1),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(-1,-2),(4,8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-2,-4),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(4,8),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,-4),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(2,4),(-2,-4),(-2,-4),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(2,-32),(-2,-4),(-2,32),(1,32),(4,2)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(2,-32),(4,8),(4,8),(1,32),(4,2)],1,⟨1,0,0,0,15⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2532_0OK : easy2532_0.all quick = true := by decide +kernel

def easy2532_14 : List Short := [
  ⟨![(1,2),(-2,-4),(4,8),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(4,-1),(4,-1),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,-2),(-2,32),(1,32),(4,2)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,16),(4,8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-4,1),(1,32),(4,2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-1,-2),(4,-1),(4,8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,-4),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,4),(-2,-4),(4,8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,4),(4,-1),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(2,-32),(-2,32),(4,8),(1,32),(4,2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(-4,-8),(1,32),(4,2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(4,-1),(4,8),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(4,8),(4,8),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,-2),(2,4),(1,32),(4,2)],4,⟨0,0,1,0,21⟩⟩]

lemma easy2532_14OK : easy2532_14.all quick = true := by decide +kernel

def easy2532_28 : List Short := [
  ⟨![(-1,-2),(-1,-2),(-1,16),(-4,-8),(1,32),(4,2)],4,⟨0,0,1,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-4,1),(1,32),(4,2)],4,⟨1,1,0,0,40⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(2,-32),(1,32),(4,2)],3,⟨1,1,0,0,24⟩⟩,
  ⟨![(-1,-2),(-1,16),(-4,1),(-4,-8),(1,32),(4,2)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(-4,-8),(1,32),(4,2)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(2,4),(-4,1),(-4,1),(1,32),(4,2)],4,⟨1,1,0,0,40⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,-4),(4,8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-2,-4),(4,-1),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-4,1),(1,32),(4,2)],2,⟨1,1,0,0,24⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(2,-32),(1,32),(4,2)],3,⟨1,0,0,0,15⟩⟩,
  ⟨![(-1,16),(2,4),(-4,-8),(-4,-8),(1,32),(4,2)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,-4),(-2,-4),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,16),(-4,1),(-4,1),(-4,-8),(1,32),(4,2)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(2,4),(2,4),(-4,1),(-4,-8),(1,32),(4,2)],4,⟨1,-1,0,0,42⟩⟩]

lemma easy2532_28OK : easy2532_28.all quick = true := by decide +kernel

def easy2532_42 : List Short := [
  ⟨![(2,4),(-2,-4),(-2,-4),(4,-1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(2,4),(-4,1),(-4,1),(-4,1),(1,32),(4,2)],4,⟨1,-1,0,0,42⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,32),(4,-1),(1,32),(4,2)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,-32),(4,-1),(4,8),(4,8),(1,32),(4,2)],0,⟨1,0,0,0,15⟩⟩,
  ⟨![(-2,-4),(-2,-4),(4,8),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(-4,1),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,8),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(4,-1),(4,-1),(4,-1),(-4,-8),(1,32),(4,2)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2532_42OK : easy2532_42.all quick = true := by decide +kernel

def rest2532 : List (I → P) := []

lemma r2532 : handles (1,32) (4,2) := by
  apply combine _ _ (easy2532_0 ++ easy2532_14 ++ easy2532_28 ++ easy2532_42) rest2532
  · decide +kernel
  · simp only [List.all_append,easy2532_0OK,easy2532_14OK,easy2532_28OK,easy2532_42OK,Bool.and_true]
  · simp [rest2532]

/- Internal labels 1 and 10. -/
def easy2534_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-2,-4),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(1,-16),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,2),(-2,-4),(4,-1),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(1,-16),(1,-16),(-2,32),(1,32),(-4,4)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,2),(1,-16),(4,-1),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,-2),(2,4),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(2,-32),(1,32),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-1,16),(-4,1),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(2,4),(-4,1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,-4),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(4,-1),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩]

lemma easy2534_0OK : easy2534_0.all quick = true := by decide +kernel

def easy2534_14 : List Short := [
  ⟨![(1,-16),(1,-16),(-2,32),(4,-1),(1,32),(-4,4)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,16),(2,4),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(2,4),(2,4),(2,4),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,-4),(-2,32),(1,32),(-4,4)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(1,-16),(-2,-4),(4,8),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(1,-16),(4,-1),(4,-1),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,-2),(4,8),(1,32),(-4,4)],4,⟨0,0,1,0,21⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-2,-4),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(4,-1),(1,32),(-4,4)],4,⟨0,0,1,0,21⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,8),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,-1),(-4,-8),(1,32),(-4,4)],4,⟨0,0,1,0,36⟩⟩]

lemma easy2534_14OK : easy2534_14.all quick = true := by decide +kernel

def easy2534_28 : List Short := [
  ⟨![(-1,-2),(2,4),(2,4),(-2,-4),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(2,4),(2,-32),(-2,32),(1,32),(-4,4)],3,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(2,4),(4,-1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,-2),(2,4),(4,8),(-4,-8),(1,32),(-4,4)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,-2),(-2,32),(-4,-8),(-4,-8),(1,32),(-4,4)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(4,8),(-4,1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(4,-1),(1,32),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(2,4),(2,-32),(4,8),(1,32),(-4,4)],2,⟨1,0,0,0,15⟩⟩,
  ⟨![(-1,16),(2,4),(-2,-4),(-4,-8),(1,32),(-4,4)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(-4,-8),(1,32),(-4,4)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-2,-4),(-4,1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(4,-1),(-4,1),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-1,16),(4,8),(-4,-8),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩]

lemma easy2534_28OK : easy2534_28.all quick = true := by decide +kernel

def easy2534_42 : List Short := [
  ⟨![(2,4),(2,4),(4,-1),(-4,-8),(1,32),(-4,4)],3,⟨1,-3,1,0,45⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-4,1),(1,32),(-4,4)],2,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(4,-1),(-4,1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(2,4),(4,8),(-4,1),(-4,-8),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩,
  ⟨![(-2,-4),(-2,-4),(4,-1),(4,8),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(4,-1),(1,32),(-4,4)],4,⟨1,0,0,0,36⟩⟩,
  ⟨![(-2,32),(-4,1),(-4,-8),(-4,-8),(1,32),(-4,4)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(4,8),(-4,1),(-4,1),(-4,1),(1,32),(-4,4)],4,⟨1,-1,0,0,44⟩⟩]

lemma easy2534_42OK : easy2534_42.all quick = true := by decide +kernel

def rest2534 : List (I → P) := []

lemma r2534 : handles (1,32) (-4,4) := by
  apply combine _ _ (easy2534_0 ++ easy2534_14 ++ easy2534_28 ++ easy2534_42) rest2534
  · decide +kernel
  · simp only [List.all_append,easy2534_0OK,easy2534_14OK,easy2534_28OK,easy2534_42OK,Bool.and_true]
  · simp [rest2534]

/- Internal labels 2 and 2. -/
def w7 : Certificate :=
  let l12 : Line := ⟨-3,![30,30,30,30,33,33],[⟨3,0,7,-34,900⟩,⟨2,0,3,13,612⟩,⟨96,542,105,2777,107055⟩,⟨776,-4636,-349,1884,75450⟩]⟩
  let l15 : Line := ⟨-33,![30,30,30,30,33,33],[⟨5,-18,9,31,1566⟩,⟨36,-3,-64,125,3357⟩,⟨431,1133,-127,2390,82591⟩,⟨695,5107,-571,5202,177954⟩]⟩
  let l26 : Line := ⟨-54,![33,33,33,33,36,36],[⟨15,-3,-3,-50,1932⟩,⟨399,-554,-418,1847,51938⟩,⟨454,-329,378,2195,85815⟩,⟨138,69,-181,-2327,93486⟩]⟩
  ⟨0,-1,(fun _ _ _ => 0),
    ![l12,l12,l15,l15,l26,l26]⟩

lemma certify7 : valid ![(1,2),(1,2),(-1,16),(-1,16),(-1,1),(-1,1)] w7 = true := by decide +kernel

def w45 : Certificate :=
  let l12 : Line := ⟨11,![4,4,4,4,6,6],[⟨256,98,75,1414,9667⟩]⟩
  let l15 : Line := ⟨16,![6,4,4,4,10,10],[⟨1939,-5103,2503,-4862,130696⟩]⟩
  let l20 : Line := ⟨1,![4,4,4,4,8,8],[⟨1654,-6411,2118,10775,122918⟩]⟩
  let l26 : Line := ⟨14,![6,4,4,6,4,4],[⟨1771,-5518,1694,12560,216086⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (4,-4) then -2 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,8) then -2 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (-2,-4) then 12 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 4 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (-1,16) then -7 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,-1) then 4 else 0),
    ![l12,l15,l15,l20,l26,l26]⟩

lemma certify45 : valid ![(1,2),(-1,16),(-1,16),(4,-1),(-1,1),(-1,1)] w45 = true := by decide +kernel

def w58 : Certificate :=
  let l12 : Line := ⟨-1,![32,32,32,32,29,29],[⟨239,-23,148,2253,87689⟩,⟨297,311,18,2143,78614⟩,⟨2037,-349,-1183,-8155,312331⟩,⟨1691,-554,390,-8456,258499⟩]⟩
  let l15 : Line := ⟨4,![32,32,32,32,29,29],[⟨182,-802,-26,-905,37351⟩,⟨197,-1144,-1679,5206,155420⟩,⟨755,5958,1583,5329,278042⟩]⟩
  let l16 : Line := ⟨19,![32,32,32,32,29,29],[⟨323,-816,438,-2695,83597⟩,⟨1445,5532,-1273,7243,246008⟩,⟨2090,-4565,1258,-4446,144522⟩]⟩
  let l21 : Line := ⟨20,![32,32,32,32,29,29],[⟨989,-21,-2349,3326,88222⟩]⟩
  let l26 : Line := ⟨-25,![29,29,29,29,35,35],[⟨9,37,15,-24,743⟩,⟨471,-879,-300,517,16303⟩,⟨1940,-1364,-1976,-5771,293213⟩,⟨2011,-648,1617,-8517,249585⟩]⟩
  ⟨1,-1,(fun _ _ _ => 0),
    ![l12,l15,l16,l21,l26,l26]⟩

lemma certify58 : valid ![(1,2),(-1,16),(2,4),(4,8),(-1,1),(-1,1)] w58 = true := by decide +kernel

def w116 : Certificate :=
  let l14 : Line := ⟨77,![34,34,34,34,25,25],[⟨842,-4899,-2133,7206,193812⟩]⟩
  let l15 : Line := ⟨35,![34,34,34,34,25,25],[⟨359,575,-374,530,16926⟩,⟨1446,-740,14,8563,296868⟩,⟨1989,-5358,-497,7589,276149⟩,⟨1669,4190,-1266,7568,239498⟩]⟩
  let l21 : Line := ⟨29,![34,34,34,34,25,25],[⟨62,7,-83,103,2934⟩,⟨1622,2572,1027,-7085,239132⟩,⟨1328,-3922,1667,4110,252211⟩,⟨267,445,292,7051,256879⟩]⟩
  let l26 : Line := ⟨18,![25,25,25,25,34,34],[⟨78,-3635,-2527,3833,91490⟩]⟩
  ⟨2,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then 11 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then 2 else 0),
    ![l14,l15,l21,l21,l26,l26]⟩

lemma certify116 : valid ![(-1,-2),(-1,16),(4,8),(4,8),(-1,1),(-1,1)] w116 = true := by decide +kernel

def w142 : Certificate :=
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨1871,-2200,1948,-8365,103819⟩]⟩
  let l18 : Line := ⟨11,![4,4,4,4,4,4],[⟨238,96,32,-1063,5980⟩]⟩
  let l21 : Line := ⟨17,![4,4,4,4,4,4],[⟨5,3,-1,23,164⟩]⟩
  let l26 : Line := ⟨20,![4,4,4,4,4,4],[⟨0,0,0,0,0⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l15,l18,l21,l26,l26]⟩

lemma certify142 : valid ![(-1,16),(-1,16),(-2,-4),(4,8),(-1,1),(-1,1)] w142 = true := by decide +kernel

def w161 : Certificate :=
  let l15 : Line := ⟨55,![38,37,38,38,26,26],[⟨83,98,-71,310,10257⟩,⟨460,-663,-441,1607,59861⟩,⟨519,-3424,1906,4916,255614⟩,⟨2086,2521,-1786,3243,118165⟩]⟩
  let l16 : Line := ⟨84,![39,38,55,45,33,33],[⟨63,146,-74,475,15039⟩,⟨323,-1789,1861,-5705,279740⟩,⟨411,-3623,718,6793,265141⟩,⟨5548,45608,8821,-6053,810197⟩]⟩
  let l20 : Line := ⟨46,![38,21,38,38,21,21],[⟨68,481,-30,2301,76791⟩,⟨876,-6205,1421,5912,279512⟩,⟨1417,258,2039,2144,191464⟩]⟩
  let l21 : Line := ⟨82,![38,31,38,38,40,40],[⟨73,109,-83,254,7845⟩,⟨156,-3157,1323,-5331,215929⟩,⟨1884,2692,-1162,969,54020⟩]⟩
  let l26 : Line := ⟨60,![32,19,38,21,32,32],[⟨8,23,71,-115,5028⟩,⟨1416,719,-1251,5089,168167⟩,⟨1942,480,1687,-5971,221177⟩,⟨2096,-4430,235,7876,338501⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then -6 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then -1 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (-2,2) then 4 else
    if a = (-1,16) ∧ b = (4,-1) ∧ e = (1,8) then -1 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -10 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (1,2) then 10 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (-1,-2) then 10 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 6 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -13 else
    if a = (2,4) ∧ b = (4,-1) ∧ e = (2,1) then 17 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -21 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then 7 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-1,16) then -16 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (2,4) then 19 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-2,32) then -21 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 19 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (1,8) then 1 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (4,-4) then 23 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (1,2) then 5 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (-1,16) then -20 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,-1) then 1 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,8) then -19 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (1,2) then 24 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -19 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 19 else 0),
    ![l15,l16,l20,l21,l26,l26]⟩

lemma certify161 : valid ![(-1,16),(2,4),(4,-1),(4,8),(-1,1),(-1,1)] w161 = true := by decide +kernel

def w196 : Certificate :=
  let l16 : Line := ⟨23,![32,32,32,32,29,29],[⟨67,-158,-80,80,2560⟩,⟨467,-2047,1587,6944,321263⟩,⟨536,1118,218,-7611,247238⟩,⟨464,4605,431,-2702,119485⟩,⟨1220,4747,-127,6522,245147⟩]⟩
  let l21 : Line := ⟨23,![32,32,32,32,29,29],[⟨744,-2084,-138,-4763,168070⟩]⟩
  let l26 : Line := ⟨-7,![29,29,29,29,35,35],[⟨348,35,-303,1647,56997⟩,⟨509,4136,-1803,3802,115904⟩,⟨1920,4577,-606,7430,272195⟩,⟨1420,-6818,-1907,7625,256885⟩]⟩
  ⟨1,-1,(fun a b e =>
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,8) then -5 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 9 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -3 else 0),
    ![l16,l16,l21,l21,l26,l26]⟩

lemma certify196 : valid ![(2,4),(2,4),(4,8),(4,8),(-1,1),(-1,1)] w196 = true := by decide +kernel

def easy2626_0 : List Short := [
  ⟨![(1,2),(-1,-2),(2,4),(-2,32),(-1,1),(-1,1)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(-4,-8),(-1,1),(-1,1)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(-4,1),(-1,1),(-1,1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-2,32),(-1,1),(-1,1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(4,8),(-1,1),(-1,1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-2,32),(-1,1),(-1,1)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(4,-1),(-1,1),(-1,1)],3,⟨50,461,-120,0,8420⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(-4,1),(-1,1),(-1,1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(4,-1),(-1,1),(-1,1)],2,⟨95,-512,99,0,5264⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(-4,1),(-1,1),(-1,1)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(-4,-8),(-1,1),(-1,1)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(4,8),(4,8),(-4,1),(-1,1),(-1,1)],3,⟨37,-90,-24,0,1221⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-2,32),(-1,1),(-1,1)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-2,32),(-1,1),(-1,1)],1,⟨0,1,0,0,10⟩⟩]

lemma easy2626_0OK : easy2626_0.all quick = true := by decide +kernel

def easy2626_14 : List Short := [
  ⟨![(2,4),(-2,32),(4,-1),(-4,1),(-1,1),(-1,1)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(-4,-8),(-1,1),(-1,1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,-8),(-4,-8),(-1,1),(-1,1)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(-4,1),(-4,1),(-1,1),(-1,1)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2626_14OK : easy2626_14.all quick = true := by decide +kernel

def rest2626 : List (I → P) := [![(1,2),(1,2),(-1,16),(-1,16),(-1,1),(-1,1)],
  ![(1,2),(-1,16),(-1,16),(4,-1),(-1,1),(-1,1)],
  ![(1,2),(-1,16),(2,4),(4,8),(-1,1),(-1,1)],
  ![(-1,-2),(-1,16),(4,8),(4,8),(-1,1),(-1,1)],
  ![(-1,16),(-1,16),(-2,-4),(4,8),(-1,1),(-1,1)],
  ![(-1,16),(2,4),(4,-1),(4,8),(-1,1),(-1,1)],
  ![(2,4),(2,4),(4,8),(4,8),(-1,1),(-1,1)]]

lemma r2626 : handles (-1,1) (-1,1) := by
  apply combine _ _ (easy2626_0 ++ easy2626_14) rest2626
  · decide +kernel
  · simp only [List.all_append,easy2626_0OK,easy2626_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2626,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w7 certify7).elim
    · exact fun _ _ d => (validated d w45 certify45).elim
    · exact fun _ _ d => (validated d w58 certify58).elim
    · exact fun _ _ d => (validated d w116 certify116).elim
    · exact fun _ _ d => (validated d w142 certify142).elim
    · exact fun _ _ d => (validated d w161 certify161).elim
    · exact fun _ _ d => (validated d w196 certify196).elim

/- Internal labels 2 and 3. -/
def w46 : Certificate :=
  let l12 : Line := ⟨37,![36,41,41,36,21,21],[⟨353,-261,154,2516,91746⟩,⟨1687,-2364,1967,8063,379371⟩]⟩
  let l15 : Line := ⟨62,![31,36,36,36,21,29],[⟨2549,-4998,-1608,4312,182046⟩]⟩
  let l21 : Line := ⟨71,![36,36,36,36,21,21],[⟨2298,2861,-1425,5243,155919⟩]⟩
  let l26 : Line := ⟨33,![21,21,21,21,33,34],[⟨1791,-3695,-1157,4988,166195⟩]⟩
  let l27 : Line := ⟨78,![21,22,22,21,33,33],[⟨266,2203,715,-4828,137932⟩]⟩
  ⟨3,-1,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (2,1) then 5 else
    if a = (1,2) ∧ b = (-1,16) ∧ e = (4,-4) then -16 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -16 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,8) then -5 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-1,4) then 2 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 16 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (1,2) then 14 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (2,4) then -2 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (4,8) then -7 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (2,4) then -2 else
    if a = (-1,1) ∧ b = (-1,-8) ∧ e = (4,2) then 7 else 0),
    ![l12,l15,l15,l21,l26,l27]⟩

lemma certify46 : valid ![(1,2),(-1,16),(-1,16),(4,8),(-1,1),(-1,-8)] w46 = true := by decide +kernel

def w144 : Certificate :=
  let l15 : Line := ⟨16,![8,8,8,8,8,8],[⟨164,-765,-2497,-11761,148525⟩]⟩
  let l20 : Line := ⟨11,![8,8,8,8,8,31],[⟨373,-4732,-2070,4149,146687⟩,⟨102,2888,-833,-7910,274587⟩,⟨1256,3025,445,4243,64260⟩]⟩
  let l21 : Line := ⟨32,![18,18,8,8,8,8],[⟨625,358,822,2170,45696⟩]⟩
  let l26 : Line := ⟨34,![8,8,8,8,8,8],[⟨711,-2818,689,3667,60412⟩]⟩
  let l27 : Line := ⟨11,![8,8,8,8,8,8],[⟨2173,848,-1734,11764,187255⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -10 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (2,4) then -2 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (2,4) then -2 else
    if a = (4,-1) ∧ b = (-1,-8) ∧ e = (-1,16) then -5 else
    if a = (4,-1) ∧ b = (-1,-8) ∧ e = (4,8) then 23 else 0),
    ![l15,l15,l20,l21,l26,l27]⟩

lemma certify144 : valid ![(-1,16),(-1,16),(4,-1),(4,8),(-1,1),(-1,-8)] w144 = true := by decide +kernel

def w162 : Certificate :=
  let l15 : Line := ⟨63,![38,38,38,38,29,35],[⟨39,91,47,-364,13360⟩,⟨212,1281,-249,-2668,110993⟩,⟨375,-407,-206,2597,86646⟩,⟨355,-34,293,1348,55544⟩]⟩
  let l16 : Line := ⟨74,![38,38,38,38,17,17],[⟨1429,6166,-1747,5352,167704⟩]⟩
  let l21 : Line := ⟨53,![38,38,38,38,27,37],[⟨33,9,-24,85,2833⟩,⟨1825,5741,975,4503,210826⟩,⟨1924,749,-1421,-7667,336499⟩]⟩
  let l26 : Line := ⟨56,![36,25,27,27,32,47],[⟨60,-37,80,-210,7193⟩,⟨397,2384,-7,-8241,389942⟩,⟨302,-2263,2115,-5366,190927⟩,⟨40,3136,1936,-4851,201452⟩]⟩
  let l27 : Line := ⟨105,![30,27,27,27,25,32],[⟨317,2522,250,-2518,88108⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then -19 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-4,16) then 8 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (-1,16) then -4 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (2,4) then 15 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 15 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -17 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (1,2) then 19 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (4,8) then -11 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-4,16) then 8 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-1,16) then -13 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,8) then -6 else
    if a = (2,4) ∧ b = (-1,-8) ∧ e = (-1,16) then -15 else
    if a = (2,4) ∧ b = (-1,-8) ∧ e = (4,8) then -8 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (1,2) then 11 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,-2) then 8 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -15 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -8 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (1,2) then 21 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (-1,16) then -17 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (4,8) then -8 else
    if a = (-1,1) ∧ b = (-1,-8) ∧ e = (-1,1) then 15 else
    if a = (-1,1) ∧ b = (-1,-8) ∧ e = (2,16) then -6 else
    if a = (-1,1) ∧ b = (-1,-8) ∧ e = (4,2) then 6 else 0),
    ![l15,l16,l21,l21,l26,l27]⟩

lemma certify162 : valid ![(-1,16),(2,4),(4,8),(4,8),(-1,1),(-1,-8)] w162 = true := by decide +kernel

def easy2627_0 : List Short := [
  ⟨![(1,2),(-1,-2),(-1,16),(-2,32),(-1,1),(-1,-8)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(-4,1),(-1,1),(-1,-8)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(-2,32),(-1,1),(-1,-8)],3,⟨40,-51,-2,0,1587⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-2,32),(-1,1),(-1,-8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(4,-1),(-1,1),(-1,-8)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(4,8),(-1,1),(-1,-8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,32),(-2,32),(-4,-8),(-1,1),(-1,-8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(2,4),(-2,-4),(-2,32),(-1,1),(-1,-8)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(-2,32),(-1,1),(-1,-8)],1,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(-4,1),(-1,1),(-1,-8)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(-2,32),(4,8),(-4,-8),(-1,1),(-1,-8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(4,-1),(-1,1),(-1,-8)],2,⟨4,-5,1,0,151⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(-4,1),(-1,1),(-1,-8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,1),(-4,-8),(-1,1),(-1,-8)],3,⟨0,1,0,0,12⟩⟩]

lemma easy2627_0OK : easy2627_0.all quick = true := by decide +kernel

def rest2627 : List (I → P) := [![(1,2),(-1,16),(-1,16),(4,8),(-1,1),(-1,-8)],
  ![(-1,16),(-1,16),(4,-1),(4,8),(-1,1),(-1,-8)],
  ![(-1,16),(2,4),(4,8),(4,8),(-1,1),(-1,-8)]]

lemma r2627 : handles (-1,1) (-1,-8) := by
  apply combine _ _ (easy2627_0) rest2627
  · decide +kernel
  · exact easy2627_0OK
  · intro y hy
    simp only [rest2627,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact fun _ _ d => (validated d w46 certify46).elim
    · exact fun _ _ d => (validated d w144 certify144).elim
    · exact fun _ _ d => (validated d w162 certify162).elim

/- Internal labels 2 and 6. -/
def easy2630_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-2,32),(-1,1),(-2,-1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(4,-1),(-1,1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(2,4),(-1,1),(-2,-1)],5,⟨1,-3,1,0,36⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,8),(-1,1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,-1),(-1,1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(4,8),(4,8),(4,8),(-1,1),(-2,-1)],5,⟨91,-77,99,0,4985⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(-2,32),(-1,1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(4,8),(4,8),(-1,1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-2,32),(-1,1),(-2,-1)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,8),(-1,1),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,1),(-1,1),(-2,-1)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(-2,32),(-1,1),(-2,-1)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-2,-4),(-1,1),(-2,-1)],5,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(4,-1),(-1,1),(-2,-1)],5,⟨1,-3,1,0,36⟩⟩]

lemma easy2630_0OK : easy2630_0.all quick = true := by decide +kernel

def easy2630_14 : List Short := [
  ⟨![(-1,16),(-1,16),(4,8),(-4,1),(-1,1),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(4,8),(-1,1),(-2,-1)],5,⟨28,-89,16,0,1048⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,-8),(-1,1),(-2,-1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,1),(-1,1),(-2,-1)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,1),(-1,1),(-2,-1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,8),(-1,1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,-1),(-1,1),(-2,-1)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(4,-1),(4,8),(4,8),(4,8),(-1,1),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩]

lemma easy2630_14OK : easy2630_14.all quick = true := by decide +kernel

def rest2630 : List (I → P) := []

lemma r2630 : handles (-1,1) (-2,-1) := by
  apply combine _ _ (easy2630_0 ++ easy2630_14) rest2630
  · decide +kernel
  · simp only [List.all_append,easy2630_0OK,easy2630_14OK,Bool.and_true]
  · simp [rest2630]

/- Internal labels 2 and 8. -/
def w22 : Certificate :=
  let l12 : Line := ⟨33,![34,34,34,34,25,25],[⟨27,77,-61,235,7402⟩,⟨947,2686,-221,4666,178177⟩,⟨914,5024,1932,7591,384062⟩]⟩
  let l21 : Line := ⟨30,![34,34,34,34,25,25],[⟨429,1129,-170,1227,45249⟩,⟨1427,522,-1202,-8435,339161⟩,⟨1120,-5580,171,-5020,196183⟩,⟨1410,5528,-915,1355,93480⟩]⟩
  let l26 : Line := ⟨3,![25,25,25,25,34,34],[⟨458,826,-310,881,25540⟩,⟨1165,-364,834,5117,207815⟩,⟨392,3850,-1127,8069,256174⟩,⟨2976,-12248,-1658,8023,290910⟩]⟩
  let l32 : Line := ⟨36,![25,25,25,25,34,34],[⟨89,-91,87,-294,8157⟩,⟨213,1052,-205,-2184,85148⟩,⟨1111,-51,-2027,4322,101837⟩]⟩
  ⟨2,-1,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 5 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (1,2) then 5 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -19 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (4,2) then 9 else 0),
    ![l12,l12,l21,l21,l26,l32]⟩

lemma certify22 : valid ![(1,2),(1,2),(4,8),(4,8),(-1,1),(4,2)] w22 = true := by decide +kernel

def w31 : Certificate :=
  let l12 : Line := ⟨28,![8,12,12,12,8,8],[⟨646,23,-796,3529,61214⟩]⟩
  let l14 : Line := ⟨14,![8,8,8,8,8,8],[⟨408,7577,1755,-9370,238370⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨1650,-679,-44,8898,94775⟩]⟩
  let l26 : Line := ⟨41,![8,8,9,9,8,8],[⟨19,-202,-37,294,6165⟩]⟩
  let l32 : Line := ⟨36,![8,8,8,8,8,8],[⟨76,101,46,447,5454⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,-2) ∧ e = (2,1) then 8 else
    if a = (1,2) ∧ b = (-1,16) ∧ e = (2,1) then 8 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -1 else 0),
    ![l12,l14,l15,l15,l26,l32]⟩

lemma certify31 : valid ![(1,2),(-1,-2),(-1,16),(-1,16),(-1,1),(4,2)] w31 = true := by decide +kernel

def w51 : Certificate :=
  let l12 : Line := ⟨28,![34,34,34,34,25,25],[⟨64,263,-55,133,4414⟩,⟨2123,1663,-2102,1016,63293⟩,⟨1674,6313,1528,-8553,305322⟩,⟨280,-4037,-1681,2731,79635⟩]⟩
  let l15 : Line := ⟨20,![34,34,34,34,25,25],[⟨6,-13,12,-14,356⟩,⟨277,831,75,1853,68645⟩,⟨1134,6107,1080,6634,289610⟩,⟨686,-5110,1117,8208,345001⟩]⟩
  let l16 : Line := ⟨45,![34,34,34,34,25,25],[⟨0,-27,13,-24,783⟩,⟨346,10,303,-2638,86866⟩,⟨1016,-3244,1387,-4934,163367⟩,⟨3268,-12238,345,7023,333763⟩]⟩
  let l26 : Line := ⟨20,![25,25,25,25,34,34],[⟨2,14,-6,15,400⟩,⟨314,-677,-466,436,19989⟩,⟨1534,-6279,-2114,2602,91445⟩,⟨2026,-337,-864,-6024,246962⟩]⟩
  let l32 : Line := ⟨45,![25,25,25,25,34,34],[⟨2385,4431,-1572,3023,85274⟩]⟩
  ⟨2,-1,(fun a b e =>
    if a = (1,2) ∧ b = (2,4) ∧ e = (1,8) then 5 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,8) then -5 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (1,2) then 5 else 0),
    ![l12,l15,l16,l16,l26,l32]⟩

lemma certify51 : valid ![(1,2),(-1,16),(2,4),(2,4),(-1,1),(4,2)] w51 = true := by decide +kernel

def w84 : Certificate :=
  let l12 : Line := ⟨73,![44,44,44,44,132,65],[⟨1577,4790,-1375,4414,360301⟩,⟨4041,25631,6291,-3587,1033155⟩,⟨3494,-16856,3389,-7125,987809⟩,⟨2561,22914,2097,5881,431276⟩,⟨6198,-18936,-2247,2722,427904⟩,⟨8381,23826,-3667,3932,508039⟩,⟨5331,-9389,-6028,-8148,878009⟩]⟩
  let l20 : Line := ⟨-24,![44,44,44,44,132,65],[⟨12,15,12,7,539⟩,⟨611,4448,1733,785,78336⟩,⟨1644,1382,145,-8400,1126542⟩,⟨1811,3877,-981,8584,614217⟩,⟨601,-3671,913,-7210,967226⟩,⟨1890,-724,643,-5013,674364⟩]⟩
  let l21 : Line := ⟨5,![44,44,44,44,132,71],[⟨199,659,213,117,11828⟩,⟨4069,16503,-7290,5383,687311⟩,⟨8792,21170,-249,5160,543555⟩,⟨5314,-437,992,748,177555⟩,⟨1866,11161,-2174,5233,518216⟩,⟨7191,19424,-4698,3296,450694⟩,⟨1566,18780,5969,1994,314075⟩,⟨6878,-21303,6231,16666,1415459⟩]⟩
  let l26 : Line := ⟨101,![29,29,29,29,35,47],[⟨28,-144,3,533,35773⟩,⟨126,-330,-461,2842,207503⟩,⟨122,-49,241,2713,173096⟩]⟩
  let l32 : Line := ⟨89,![65,65,87,87,67,35],[⟨73,592,0,-1569,138060⟩,⟨1957,2040,215,5741,508338⟩,⟨66,3666,-183,5968,538470⟩,⟨727,-592,855,5689,474236⟩]⟩
  ⟨8,1,(fun a b e =>
    if a = (1,2) ∧ b = (4,-1) ∧ e = (1,8) then -20 else
    if a = (1,2) ∧ b = (4,-1) ∧ e = (-1,4) then 2 else
    if a = (1,2) ∧ b = (4,-1) ∧ e = (2,1) then 7 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 46 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 3 else
    if a = (1,2) ∧ b = (-1,1) ∧ e = (4,-1) then 67 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 41 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (-1,16) then -9 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -22 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (-1,4) then -8 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (2,1) then -13 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (-2,2) then 46 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (-1,16) then -27 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,-1) then 67 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (1,2) then 37 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (-1,16) then -13 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (2,4) then -4 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (-4,1) then 22 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,-2) then 17 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then -9 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 67 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-1,-2) then 67 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -23 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 4 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,-1) then -22 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -22 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (1,-4) then -5 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (-1,-8) then 15 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (2,-2) then -33 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (4,2) then 30 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (-4,4) then 3 else 0),
    ![l12,l20,l21,l21,l26,l32]⟩

lemma certify84 : valid ![(1,2),(4,-1),(4,8),(4,8),(-1,1),(4,2)] w84 = true := by decide +kernel

def w110 : Certificate :=
  let l14 : Line := ⟨110,![42,42,42,42,32,27],[⟨138,241,-367,2457,97615⟩,⟨7,197,-219,-2369,111500⟩,⟨431,12,-267,1133,46821⟩,⟨27,-1075,52,1173,55133⟩,⟨98,206,-1826,3039,119933⟩]⟩
  let l15 : Line := ⟨57,![42,42,42,42,18,27],[⟨368,-479,-421,1876,81556⟩,⟨1038,3689,-1446,7456,311768⟩]⟩
  let l16 : Line := ⟨97,![42,42,42,42,27,27],[⟨147,834,-154,2338,92628⟩,⟨1640,35,2069,-5534,196263⟩,⟨1919,4291,-1842,8235,327802⟩]⟩
  let l21 : Line := ⟨60,![42,42,42,42,18,27],[⟨147,548,-15,2375,95519⟩,⟨68,775,3,-2584,112938⟩,⟨1812,4118,2050,3343,229602⟩,⟨1086,4765,1964,3317,230775⟩,⟨870,-1118,972,-5505,210228⟩]⟩
  let l26 : Line := ⟨98,![23,52,28,47,39,42],[⟨15,-224,105,2489,107999⟩,⟨228,-1109,233,-2875,142617⟩,⟨1021,5961,2012,-5629,322333⟩]⟩
  let l32 : Line := ⟨111,![27,27,27,27,36,39],[⟨75,199,-160,392,13247⟩]⟩
  ⟨6,-1,(fun a b e =>
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (1,8) then 11 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (1,8) then 11 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (4,32) then -12 else
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (1,8) then 6 else
    if a = (-1,-2) ∧ b = (-1,1) ∧ e = (1,2) then -5 else
    if a = (-1,-2) ∧ b = (-1,1) ∧ e = (-2,32) then -7 else
    if a = (-1,-2) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (-1,-2) ∧ b = (-1,1) ∧ e = (4,8) then 5 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (1,2) then -7 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (2,4) then 3 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then -9 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,-8) then 7 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -5 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 12 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -25 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -10 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,-8) then -7 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (1,2) then -10 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then -7 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 3 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -19 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 2 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -20 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -7 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,-1) then -7 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (2,-2) then -6 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (4,2) then 3 else 0),
    ![l14,l15,l16,l21,l26,l32]⟩

lemma certify110 : valid ![(-1,-2),(-1,16),(2,4),(4,8),(-1,1),(4,2)] w110 = true := by decide +kernel

def w133 : Certificate :=
  let l15 : Line := ⟨10,![4,4,4,4,4,4],[⟨493,-533,-158,4531,32635⟩]⟩
  let l16 : Line := ⟨7,![4,4,4,4,4,4],[⟨502,-7791,1377,8975,148928⟩]⟩
  let l18 : Line := ⟨5,![4,4,4,4,4,4],[⟨852,-6160,-1871,11590,158298⟩]⟩
  let l26 : Line := ⟨20,![4,4,4,4,4,4],[⟨0,0,0,0,0⟩]⟩
  let l32 : Line := ⟨18,![4,4,4,4,4,4],[⟨3,6,2,-6,135⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l15,l16,l18,l26,l32]⟩

lemma certify133 : valid ![(-1,16),(-1,16),(2,4),(-2,-4),(-1,1),(4,2)] w133 = true := by decide +kernel

def w145 : Certificate :=
  let l15 : Line := ⟨26,![8,8,8,8,8,8],[⟨484,-1698,532,3829,69872⟩]⟩
  let l20 : Line := ⟨16,![8,8,8,8,8,8],[⟨740,-6965,1809,6412,115433⟩]⟩
  let l22 : Line := ⟨8,![8,8,8,8,8,8],[⟨1378,3226,-96,12343,119916⟩]⟩
  let l26 : Line := ⟨40,![8,8,8,8,8,8],[⟨0,0,0,0,0⟩]⟩
  let l32 : Line := ⟨36,![8,8,8,8,8,8],[⟨3,26,-29,-397,4115⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l15,l20,l22,l26,l32]⟩

lemma certify145 : valid ![(-1,16),(-1,16),(4,-1),(-4,1),(-1,1),(4,2)] w145 = true := by decide +kernel

def w152 : Certificate :=
  let l15 : Line := ⟨15,![8,9,9,9,13,8],[⟨46,0,0,-145,1747⟩,⟨2193,7055,2874,-2081,174890⟩,⟨1498,9574,2283,-5627,215138⟩,⟨1198,-410,-3985,-583,228125⟩]⟩
  let l16 : Line := ⟨18,![8,8,8,8,13,8],[⟨1556,7331,704,12191,148860⟩]⟩
  let l20 : Line := ⟨4,![8,8,8,8,15,10],[⟨1653,3223,59,10867,110454⟩]⟩
  let l26 : Line := ⟨32,![12,8,8,10,8,8],[⟨57,-474,547,-4796,57780⟩]⟩
  let l32 : Line := ⟨31,![8,11,11,11,8,8],[⟨300,-967,625,4897,70592⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then 2 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then 5 else
    if a = (-1,16) ∧ b = (4,-1) ∧ e = (-1,4) then 5 else
    if a = (-1,16) ∧ b = (4,-1) ∧ e = (2,1) then 5 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (-1,16) then -6 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -4 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,-2) then -2 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -6 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-2,-4) then 3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-4,-8) then 3 else
    if a = (2,4) ∧ b = (4,-1) ∧ e = (1,8) then -2 else
    if a = (2,4) ∧ b = (4,-1) ∧ e = (-4,16) then 2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-1,-2) then 1 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (2,4) then 2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-2,32) then -3 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (1,2) then 2 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (-1,16) then -9 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,-1) then 7 else
    if a = (4,-1) ∧ b = (-1,1) ∧ e = (4,8) then -2 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (1,2) then 2 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (-1,16) then -2 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (4,-1) then 2 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (1,-4) then -4 else 0),
    ![l15,l16,l16,l20,l26,l32]⟩

lemma certify152 : valid ![(-1,16),(2,4),(2,4),(4,-1),(-1,1),(4,2)] w152 = true := by decide +kernel

def w165 : Certificate :=
  let l15 : Line := ⟨4,![32,32,32,32,29,29],[⟨21,-234,-79,212,6925⟩,⟨383,1144,-71,-2371,88080⟩,⟨143,359,-16,-2653,88489⟩,⟨1817,-4957,-595,7230,271684⟩,⟨1681,-3757,-2130,3328,111273⟩,⟨2059,4004,1198,3013,190167⟩]⟩
  let l16 : Line := ⟨19,![32,32,32,32,29,29],[⟨26,-82,-58,205,6377⟩,⟨316,-245,-471,245,16263⟩,⟨2020,-628,447,4668,185464⟩,⟨176,1181,-148,8369,298660⟩]⟩
  let l21 : Line := ⟨20,![32,32,32,32,29,29],[⟨809,-989,-795,854,28963⟩]⟩
  let l22 : Line := ⟨-59,![32,32,32,32,29,29],[⟨630,3793,44,-2377,110916⟩,⟨661,4667,-90,3629,166048⟩,⟨764,3293,1239,-1401,54813⟩,⟨671,-6142,-2123,6422,173818⟩]⟩
  let l26 : Line := ⟨-10,![29,29,29,29,35,35],[⟨11,-261,-83,261,7437⟩,⟨655,-1921,622,-2854,85391⟩,⟨152,-3707,-1875,1460,83526⟩,⟨234,-3939,-1177,8002,244274⟩]⟩
  let l32 : Line := ⟨18,![29,29,29,29,35,35],[⟨0,10,12,-33,969⟩,⟨99,-8,-261,418,8660⟩,⟨4263,9061,-3529,862,208775⟩,⟨1005,-7592,2685,-7765,217367⟩]⟩
  ⟨1,-1,(fun _ _ _ => 0),
    ![l15,l16,l21,l22,l26,l32]⟩

lemma certify165 : valid ![(-1,16),(2,4),(4,8),(-4,1),(-1,1),(4,2)] w165 = true := by decide +kernel

def w189 : Certificate :=
  let l16 : Line := ⟨46,![38,38,38,37,19,19],[⟨422,-903,-297,-2709,116895⟩,⟨2016,11597,-4008,7727,298021⟩,⟨3180,-12275,-784,5726,255609⟩,⟨2026,-3033,8414,-4385,442622⟩]⟩
  let l21 : Line := ⟨26,![39,39,39,38,44,19],[⟨51,-909,-130,-2198,103810⟩,⟨128,987,-308,8297,256999⟩,⟨718,-12555,-3653,-7897,523626⟩]⟩
  let l26 : Line := ⟨33,![21,21,21,39,32,41],[⟨332,529,-363,2420,101035⟩,⟨2024,-5875,-1687,1445,98743⟩,⟨1930,3192,1969,8563,496937⟩]⟩
  let l32 : Line := ⟨120,![45,45,45,24,31,32],[⟨446,715,-950,3530,114108⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (-1,4) then 14 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then -1 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then -1 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-4,16) then 1 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-1,-2) then 12 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-1,16) then -1 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (2,4) then -7 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (-2,32) then -13 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 27 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 3 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,-2) then 9 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -19 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then -11 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -26 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-4,1) then 1 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (1,2) then -10 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then 30 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 7 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -20 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then -8 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-1,-2) then 7 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 3 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (1,-4) then -3 else
    if a = (-1,1) ∧ b = (4,2) ∧ e = (-1,1) then 9 else 0),
    ![l16,l16,l16,l21,l26,l32]⟩

lemma certify189 : valid ![(2,4),(2,4),(2,4),(4,8),(-1,1),(4,2)] w189 = true := by decide +kernel

def w217 : Certificate :=
  let l18 : Line := ⟨57,![36,17,17,17,21,21],[⟨956,1183,-681,4040,129666⟩]⟩
  let l21 : Line := ⟨43,![55,36,36,36,21,21],[⟨73,434,-9,2452,84633⟩,⟨22,-669,453,-2744,134651⟩,⟨2040,-4828,837,4835,236038⟩,⟨2043,-1499,609,6219,246779⟩]⟩
  let l26 : Line := ⟨33,![21,21,21,21,33,33],[⟨223,-332,381,-4830,151536⟩]⟩
  let l32 : Line := ⟨63,![21,21,21,21,33,33],[⟨179,1360,-127,1490,57384⟩,⟨19,638,-176,-2515,92081⟩]⟩
  ⟨3,-1,(fun a b e =>
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (2,1) then -19 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (-4,16) then 14 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 5 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -5 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -5 else 0),
    ![l18,l21,l21,l21,l26,l32]⟩

lemma certify217 : valid ![(-2,-4),(4,8),(4,8),(4,8),(-1,1),(4,2)] w217 = true := by decide +kernel

def easy2632_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,-4),(-2,32),(-1,1),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(4,8),(-1,1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-4,1),(-1,1),(4,2)],3,⟨35,-64,-25,0,1517⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,-1),(-1,1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-2,32),(-1,1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-1,16),(-1,1),(4,2)],0,⟨9,-145,-32,0,1319⟩⟩,
  ⟨![(1,-16),(-2,32),(4,-1),(4,8),(-1,1),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-2,32),(-1,1),(4,2)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(-1,1),(4,2)],3,⟨114,74,47,0,2707⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,-8),(-1,1),(4,2)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(-4,1),(-1,1),(4,2)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-2,32),(-1,1),(4,2)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(4,8),(-4,-8),(-1,1),(4,2)],3,⟨17,-286,47,0,2946⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,-8),(-1,1),(4,2)],1,⟨1,-1,0,0,35⟩⟩]

lemma easy2632_0OK : easy2632_0.all quick = true := by decide +kernel

def easy2632_14 : List Short := [
  ⟨![(2,4),(2,4),(-2,32),(-4,-8),(-1,1),(4,2)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(-4,1),(-4,1),(-1,1),(4,2)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(4,8),(-1,1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,-1),(-1,1),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(4,-1),(4,-1),(4,8),(4,8),(-1,1),(4,2)],0,⟨92,452,105,0,9558⟩⟩]

lemma easy2632_14OK : easy2632_14.all quick = true := by decide +kernel

def rest2632 : List (I → P) := [![(1,2),(1,2),(4,8),(4,8),(-1,1),(4,2)],
  ![(1,2),(-1,-2),(-1,16),(-1,16),(-1,1),(4,2)],
  ![(1,2),(-1,16),(2,4),(2,4),(-1,1),(4,2)],
  ![(1,2),(4,-1),(4,8),(4,8),(-1,1),(4,2)],
  ![(-1,-2),(-1,16),(2,4),(4,8),(-1,1),(4,2)],
  ![(-1,16),(-1,16),(2,4),(-2,-4),(-1,1),(4,2)],
  ![(-1,16),(-1,16),(4,-1),(-4,1),(-1,1),(4,2)],
  ![(-1,16),(2,4),(2,4),(4,-1),(-1,1),(4,2)],
  ![(-1,16),(2,4),(4,8),(-4,1),(-1,1),(4,2)],
  ![(2,4),(2,4),(2,4),(4,8),(-1,1),(4,2)],
  ![(-2,-4),(4,8),(4,8),(4,8),(-1,1),(4,2)]]

lemma r2632 : handles (-1,1) (4,2) := by
  apply combine _ _ (easy2632_0 ++ easy2632_14) rest2632
  · decide +kernel
  · simp only [List.all_append,easy2632_0OK,easy2632_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2632,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w22 certify22).elim
    · exact fun _ _ d => (validated d w31 certify31).elim
    · exact fun _ _ d => (validated d w51 certify51).elim
    · exact fun _ _ d => (validated d w84 certify84).elim
    · exact fun _ _ d => (validated d w110 certify110).elim
    · exact fun _ _ d => (validated d w133 certify133).elim
    · exact fun _ _ d => (validated d w145 certify145).elim
    · exact fun _ _ d => (validated d w152 certify152).elim
    · exact fun _ _ d => (validated d w165 certify165).elim
    · exact fun _ _ d => (validated d w189 certify189).elim
    · exact fun _ _ d => (validated d w217 certify217).elim

/- Internal labels 2 and 9. -/
def w39 : Certificate :=
  let l12 : Line := ⟨11,![4,4,4,4,4,4],[⟨2126,2059,2008,-4368,120138⟩]⟩
  let l15 : Line := ⟨10,![4,4,4,4,4,4],[⟨363,2130,913,3596,48433⟩]⟩
  let l26 : Line := ⟨20,![4,4,4,4,4,4],[⟨0,0,0,0,0⟩]⟩
  let l33 : Line := ⟨12,![4,4,4,4,4,4],[⟨80,-2410,350,1543,28986⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l15,l15,l15,l26,l33]⟩

lemma certify39 : valid ![(1,2),(-1,16),(-1,16),(-1,16),(-1,1),(4,-16)] w39 = true := by decide +kernel

def w108 : Certificate :=
  let l14 : Line := ⟨4,![4,4,4,4,4,4],[⟨1276,-6872,95,4118,107162⟩]⟩
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨229,-372,117,1557,13821⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨712,-805,-273,4781,33940⟩]⟩
  let l19 : Line := ⟨14,![4,4,4,4,4,4],[⟨0,0,-2,-19,98⟩]⟩
  let l26 : Line := ⟨11,![4,4,4,4,4,4],[⟨2576,-6221,-1085,6838,148792⟩]⟩
  let l33 : Line := ⟨18,![4,4,4,4,4,4],[⟨3,-12,4,20,190⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l16,l19,l26,l33]⟩

lemma certify108 : valid ![(-1,-2),(-1,16),(2,4),(-2,32),(-1,1),(4,-16)] w108 = true := by decide +kernel

def w129 : Certificate :=
  let l15 : Line := ⟨17,![4,4,4,12,4,4],[⟨781,-2023,242,4994,56198⟩]⟩
  let l20 : Line := ⟨-25,![4,4,4,4,4,4],[⟨859,-1555,917,840,44731⟩]⟩
  let l26 : Line := ⟨17,![4,4,4,4,4,4],[⟨56,16,-27,1440,7387⟩]⟩
  let l33 : Line := ⟨18,![4,4,4,4,4,4],[⟨0,5,-3,-22,202⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (4,-1) ∧ e = (2,1) then 10 else 0),
    ![l15,l15,l15,l20,l26,l33]⟩

lemma certify129 : valid ![(-1,16),(-1,16),(-1,16),(4,-1),(-1,1),(4,-16)] w129 = true := by decide +kernel

def w138 : Certificate :=
  let l15 : Line := ⟨40,![36,36,27,28,21,21],[⟨112,-449,-282,2511,78392⟩,⟨1700,-884,-934,1247,56695⟩,⟨808,4717,1155,4070,202940⟩,⟨949,-5076,-1721,4736,184152⟩]⟩
  let l16 : Line := ⟨72,![45,45,36,40,21,27],[⟨2302,-3522,-2593,3145,139674⟩]⟩
  let l21 : Line := ⟨54,![44,44,32,36,21,21],[⟨15,14,-15,32,881⟩,⟨210,1363,-117,2456,83300⟩,⟨380,5869,1146,6776,297647⟩,⟨992,-2554,-747,-4928,221881⟩,⟨372,-3321,618,-6992,283591⟩]⟩
  let l26 : Line := ⟨28,![21,21,21,21,33,33],[⟨192,305,-297,853,24204⟩,⟨54,186,-286,2557,84750⟩,⟨1827,4012,-1598,6790,226053⟩,⟨1271,-5430,-1113,6657,177495⟩,⟨671,2666,1245,6507,289611⟩]⟩
  let l33 : Line := ⟨100,![30,30,21,21,33,33],[⟨371,2796,381,-4964,161877⟩]⟩
  ⟨3,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (-1,4) then 14 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then -9 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (4,-4) then -5 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-1,4) then 1 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (2,1) then -8 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -1 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (2,4) then -2 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,-1) then 3 else
    if a = (-1,16) ∧ b = (-1,1) ∧ e = (4,8) then -6 else
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (1,2) then 4 else
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (-1,16) then -10 else
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (4,8) then -15 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -1 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then 4 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then -2 else
    if a = (2,4) ∧ b = (-1,1) ∧ e = (4,-1) then 8 else
    if a = (2,4) ∧ b = (4,-16) ∧ e = (2,4) then 15 else
    if a = (2,4) ∧ b = (4,-16) ∧ e = (-2,32) then -11 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then -4 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 6 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,8) then -2 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (-1,16) then -13 else
    if a = (-1,1) ∧ b = (4,-16) ∧ e = (2,16) then -20 else 0),
    ![l15,l15,l16,l21,l26,l33]⟩

lemma certify138 : valid ![(-1,16),(-1,16),(2,4),(4,8),(-1,1),(4,-16)] w138 = true := by decide +kernel

def w224 : Certificate :=
  let l21 : Line := ⟨-4,![4,4,4,4,7,5],[⟨777,6917,1064,4206,83001⟩]⟩
  let l26 : Line := ⟨26,![11,11,11,11,4,7],[⟨474,-1511,516,-2654,29372⟩]⟩
  let l33 : Line := ⟨12,![4,4,4,4,4,4],[⟨622,1753,-968,3079,46073⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (4,8) ∧ b = (-1,1) ∧ e = (-1,16) then -6 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (2,4) then -9 else
    if a = (4,8) ∧ b = (-1,1) ∧ e = (4,-1) then 3 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (-1,16) then -3 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (2,4) then 3 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (-2,32) then -6 else
    if a = (-1,1) ∧ b = (4,-16) ∧ e = (4,2) then 3 else 0),
    ![l21,l21,l21,l21,l26,l33]⟩

lemma certify224 : valid ![(4,8),(4,8),(4,8),(4,8),(-1,1),(4,-16)] w224 = true := by decide +kernel

def easy2633_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,32),(4,8),(-1,1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(-2,32),(-1,1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,8),(-1,1),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(4,-1),(-1,1),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,32),(-4,-8),(-1,1),(4,-16)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,1),(-1,1),(4,-16)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(-2,32),(-1,1),(4,-16)],3,⟨24,-11,-1,0,853⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(-2,32),(-1,1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(4,8),(-1,1),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,8),(-1,1),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2633_0OK : easy2633_0.all quick = true := by decide +kernel

def rest2633 : List (I → P) := [![(1,2),(-1,16),(-1,16),(-1,16),(-1,1),(4,-16)],
  ![(-1,-2),(-1,16),(2,4),(-2,32),(-1,1),(4,-16)],
  ![(-1,16),(-1,16),(-1,16),(4,-1),(-1,1),(4,-16)],
  ![(-1,16),(-1,16),(2,4),(4,8),(-1,1),(4,-16)],
  ![(4,8),(4,8),(4,8),(4,8),(-1,1),(4,-16)]]

lemma r2633 : handles (-1,1) (4,-16) := by
  apply combine _ _ (easy2633_0) rest2633
  · decide +kernel
  · exact easy2633_0OK
  · intro y hy
    simp only [rest2633,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w39 certify39).elim
    · exact fun _ _ d => (validated d w108 certify108).elim
    · exact fun _ _ d => (validated d w129 certify129).elim
    · exact fun _ _ d => (validated d w138 certify138).elim
    · exact fun _ _ d => (validated d w224 certify224).elim

/- Internal labels 2 and 11. -/
def easy2635_0 : List Short := [
  ⟨![(-1,-2),(-1,16),(-2,32),(-2,32),(-1,1),(-4,-32)],5,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,32),(4,8),(-1,1),(-4,-32)],5,⟨0,1,0,0,14⟩⟩,
  ⟨![(-1,16),(-2,32),(-2,32),(-4,1),(-1,1),(-4,-32)],5,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-2,32),(-1,1),(-4,-32)],5,⟨0,1,0,0,14⟩⟩]

lemma easy2635_0OK : easy2635_0.all quick = true := by decide +kernel

def rest2635 : List (I → P) := []

lemma r2635 : handles (-1,1) (-4,-32) := by
  apply combine _ _ (easy2635_0) rest2635
  · decide +kernel
  · exact easy2635_0OK
  · simp [rest2635]

/- Internal labels 3 and 3. -/
def w146 : Certificate :=
  let l15 : Line := ⟨13,![4,4,4,4,8,8],[⟨943,-148,473,3166,34288⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,10,10],[⟨2337,-815,586,6617,76275⟩]⟩
  let l27 : Line := ⟨-10,![4,4,4,4,4,4],[⟨979,-1930,671,1731,26558⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (2,4) then 6 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (1,2) then 9 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (2,4) then 6 else 0),
    ![l15,l15,l21,l21,l27,l27]⟩

lemma certify146 : valid ![(-1,16),(-1,16),(4,8),(4,8),(-1,-8),(-1,-8)] w146 = true := by decide +kernel

def easy2727_0 : List Short := [
  ⟨![(1,2),(-1,16),(2,4),(-2,32),(-1,-8),(-1,-8)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(-2,32),(-1,-8),(-1,-8)],0,⟨1,-3,1,0,60⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(4,8),(-1,-8),(-1,-8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,32),(-2,32),(-4,1),(-1,-8),(-1,-8)],4,⟨7,22,-5,0,228⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(-2,32),(-1,-8),(-1,-8)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(4,-1),(-1,-8),(-1,-8)],2,⟨1,-3,1,0,60⟩⟩,
  ⟨![(-1,16),(-2,32),(4,8),(-4,1),(-1,-8),(-1,-8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(4,8),(-1,-8),(-1,-8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(-2,32),(-4,-8),(-1,-8),(-1,-8)],3,⟨0,1,0,0,10⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,1),(-4,1),(-1,-8),(-1,-8)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2727_0OK : easy2727_0.all quick = true := by decide +kernel

def rest2727 : List (I → P) := [![(-1,16),(-1,16),(4,8),(4,8),(-1,-8),(-1,-8)]]

lemma r2727 : handles (-1,-8) (-1,-8) := by
  apply combine _ _ (easy2727_0) rest2727
  · decide +kernel
  · exact easy2727_0OK
  · intro y hy
    simp only [rest2727,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact fun _ _ d => (validated d w146 certify146).elim

/- Internal labels 3 and 6. -/
def easy2730_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,32),(4,8),(-1,-8),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(-2,32),(-1,-8),(-2,-1)],1,⟨1,-3,1,0,54⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-1,16),(-1,-8),(-2,-1)],5,⟨1,-3,1,0,36⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,8),(-1,-8),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(4,-1),(-1,-8),(-2,-1)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(-2,32),(-1,-8),(-2,-1)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(4,-1),(-1,-8),(-2,-1)],4,⟨1,-3,1,0,27⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(4,8),(-1,-8),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,32),(-4,-8),(-1,-8),(-2,-1)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,1),(-1,-8),(-2,-1)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(-2,32),(-1,-8),(-2,-1)],5,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(-2,32),(-1,-8),(-2,-1)],0,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(4,8),(-1,-8),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,8),(-1,-8),(-2,-1)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2730_0OK : easy2730_0.all quick = true := by decide +kernel

def easy2730_14 : List Short := [
  ⟨![(4,8),(4,8),(4,8),(4,8),(-1,-8),(-2,-1)],5,⟨1,-3,1,0,39⟩⟩]

lemma easy2730_14OK : easy2730_14.all quick = true := by decide +kernel

def rest2730 : List (I → P) := []

lemma r2730 : handles (-1,-8) (-2,-1) := by
  apply combine _ _ (easy2730_0 ++ easy2730_14) rest2730
  · decide +kernel
  · simp only [List.all_append,easy2730_0OK,easy2730_14OK,Bool.and_true]
  · simp [rest2730]

/- Internal labels 3 and 8. -/
def w44 : Certificate :=
  let l12 : Line := ⟨20,![8,8,8,8,15,8],[⟨1531,-4514,-1547,11739,185922⟩]⟩
  let l15 : Line := ⟨23,![11,8,8,8,13,8],[⟨841,-6644,276,9482,168910⟩]⟩
  let l16 : Line := ⟨20,![8,8,8,8,16,8],[⟨4,36,-12,49,872⟩,⟨215,-739,-56,1968,25230⟩,⟨1866,-3327,-125,8325,116220⟩,⟨468,5781,-1604,-5668,165373⟩]⟩
  let l27 : Line := ⟨29,![9,11,11,8,8,8],[⟨29,-2999,844,4781,53622⟩]⟩
  let l32 : Line := ⟨28,![10,8,8,8,8,8],[⟨241,1981,-224,4794,52375⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (1,8) then -3 else
    if a = (1,2) ∧ b = (-1,16) ∧ e = (2,1) then 1 else
    if a = (1,2) ∧ b = (-1,16) ∧ e = (4,-4) then -3 else
    if a = (1,2) ∧ b = (-1,-8) ∧ e = (1,2) then 13 else
    if a = (1,2) ∧ b = (-1,-8) ∧ e = (4,8) then -1 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 6 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -2 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (1,2) then 11 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (4,8) then -3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (1,2) then 6 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (2,4) then -4 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-2,-4) then 4 else
    if a = (2,4) ∧ b = (-1,-8) ∧ e = (1,2) then 14 else 0),
    ![l12,l15,l15,l16,l27,l32]⟩

lemma certify44 : valid ![(1,2),(-1,16),(-1,16),(2,4),(-1,-8),(4,2)] w44 = true := by decide +kernel

def w89 : Certificate :=
  let l12 : Line := ⟨66,![44,44,44,44,65,65],[⟨149,349,261,1734,108289⟩,⟨258,269,-269,-1986,126702⟩,⟨1241,-4160,1192,6665,415420⟩,⟨4274,-678,2690,-6127,535373⟩,⟨330,-5384,-2091,-6953,415984⟩]⟩
  let l21 : Line := ⟨-44,![44,44,44,44,65,65],[⟨120,360,-73,2383,159323⟩,⟨1197,-2690,-1496,-7382,430467⟩,⟨1361,-2989,-1363,6062,491538⟩,⟨3399,8022,1657,1697,182017⟩,⟨1400,11408,748,-6453,583557⟩,⟨3555,16280,-5536,-7868,481523⟩]⟩
  let l27 : Line := ⟨107,![65,65,65,65,35,35],[⟨20,123,41,-473,33883⟩,⟨478,87,-30,1904,126622⟩,⟨358,-1004,-281,-2371,143446⟩,⟨123,1074,-337,-2588,167344⟩]⟩
  let l32 : Line := ⟨200,![94,79,79,79,51,35],[⟨37,201,-23,346,23957⟩,⟨14,1238,-48,2381,160911⟩,⟨66,845,414,337,33539⟩,⟨242,520,-101,2469,165715⟩]⟩
  ⟨8,1,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then 8 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 9 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then -15 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (2,4) then 35 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -65 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (-1,16) then -26 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (2,4) then -10 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then -4 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-1,-2) then 4 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -54 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 54 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -50 else
    if a = (-1,-8) ∧ b = (4,2) ∧ e = (2,-2) then -17 else
    if a = (-1,-8) ∧ b = (4,2) ∧ e = (2,16) then 9 else 0),
    ![l12,l21,l21,l21,l27,l32]⟩

lemma certify89 : valid ![(1,2),(4,8),(4,8),(4,8),(-1,-8),(4,2)] w89 = true := by decide +kernel

def w102 : Certificate :=
  let l14 : Line := ⟨20,![8,8,8,8,8,8],[⟨932,-1879,523,4800,65300⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨841,387,21,2888,33916⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨957,-138,393,3268,41792⟩]⟩
  let l27 : Line := ⟨34,![8,8,8,8,8,8],[⟨24,-36,20,67,1016⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨201,-2256,-289,-3862,34553⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l14,l15,l15,l21,l27,l32]⟩

lemma certify102 : valid ![(-1,-2),(-1,16),(-1,16),(4,8),(-1,-8),(4,2)] w102 = true := by decide +kernel

def w137 : Certificate :=
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨377,-599,797,3535,63422⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨200,-823,25,1540,23696⟩]⟩
  let l20 : Line := ⟨10,![8,8,8,8,8,8],[⟨1117,2509,2096,-12728,230490⟩]⟩
  let l27 : Line := ⟨22,![8,8,8,8,8,8],[⟨245,-416,454,1287,16792⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨195,-244,-267,-1428,15373⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l15,l16,l20,l27,l32]⟩

lemma certify137 : valid ![(-1,16),(-1,16),(2,4),(4,-1),(-1,-8),(4,2)] w137 = true := by decide +kernel

def w157 : Certificate :=
  let l15 : Line := ⟨16,![8,9,9,8,12,8],[⟨2235,-4523,1897,7998,164946⟩]⟩
  let l16 : Line := ⟨19,![8,8,8,8,12,8],[⟨2312,4783,1964,10541,163012⟩]⟩
  let l21 : Line := ⟨9,![13,8,8,8,12,8],[⟨1134,2837,404,4549,66196⟩,⟨902,-8311,-3929,5912,316869⟩,⟨2183,9256,1598,8118,147340⟩,⟨1628,884,3380,5165,162628⟩]⟩
  let l27 : Line := ⟨24,![8,8,8,8,8,8],[⟨970,723,938,3464,43534⟩]⟩
  let l32 : Line := ⟨30,![8,10,10,11,8,8],[⟨316,-598,-790,-3685,44597⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then 5 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-2,2) then 2 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -5 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (-4,16) then 2 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (1,2) then 10 else
    if a = (-1,16) ∧ b = (-1,-8) ∧ e = (2,4) then 2 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -10 else
    if a = (2,4) ∧ b = (-1,-8) ∧ e = (1,2) then 10 else
    if a = (2,4) ∧ b = (-1,-8) ∧ e = (2,4) then 2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -2 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (1,2) then 10 else
    if a = (4,8) ∧ b = (-1,-8) ∧ e = (-1,16) then -7 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -7 else 0),
    ![l15,l16,l16,l21,l27,l32]⟩

lemma certify157 : valid ![(-1,16),(2,4),(2,4),(4,8),(-1,-8),(4,2)] w157 = true := by decide +kernel

def w221 : Certificate :=
  let l20 : Line := ⟨5,![4,4,4,4,4,4],[⟨169,929,199,1515,15566⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨845,1042,107,2278,37136⟩]⟩
  let l27 : Line := ⟨8,![4,4,4,4,4,4],[⟨135,516,276,1408,11747⟩]⟩
  let l32 : Line := ⟨9,![4,4,4,4,4,4],[⟨17,-106,-37,-453,2495⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l20,l21,l21,l21,l27,l32]⟩

lemma certify221 : valid ![(4,-1),(4,8),(4,8),(4,8),(-1,-8),(4,2)] w221 = true := by decide +kernel

def easy2732_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(-2,32),(-1,-8),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(4,-1),(-1,-8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,8),(-1,-8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(4,-1),(-1,-8),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(-2,32),(-1,-8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(4,8),(4,8),(-1,-8),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-2,32),(-1,-8),(4,2)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,1),(-1,-8),(4,2)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(-2,32),(-1,-8),(4,2)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-2,-4),(-1,-8),(4,2)],4,⟨124,-295,40,0,2634⟩⟩,
  ⟨![(-1,16),(-1,16),(4,8),(-4,1),(-1,-8),(4,2)],3,⟨21,251,86,0,6561⟩⟩,
  ⟨![(-1,16),(2,4),(-2,32),(-4,-8),(-1,-8),(4,2)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,1),(-1,-8),(4,2)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,1),(-1,-8),(4,2)],2,⟨1,-1,0,0,38⟩⟩]

lemma easy2732_0OK : easy2732_0.all quick = true := by decide +kernel

def easy2732_14 : List Short := [
  ⟨![(-2,-4),(-2,32),(4,-1),(4,8),(-1,-8),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(4,-1),(-1,-8),(4,2)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2732_14OK : easy2732_14.all quick = true := by decide +kernel

def rest2732 : List (I → P) := [![(1,2),(-1,16),(-1,16),(2,4),(-1,-8),(4,2)],
  ![(1,2),(4,8),(4,8),(4,8),(-1,-8),(4,2)],
  ![(-1,-2),(-1,16),(-1,16),(4,8),(-1,-8),(4,2)],
  ![(-1,16),(-1,16),(2,4),(4,-1),(-1,-8),(4,2)],
  ![(-1,16),(2,4),(2,4),(4,8),(-1,-8),(4,2)],
  ![(4,-1),(4,8),(4,8),(4,8),(-1,-8),(4,2)]]

lemma r2732 : handles (-1,-8) (4,2) := by
  apply combine _ _ (easy2732_0 ++ easy2732_14) rest2732
  · decide +kernel
  · simp only [List.all_append,easy2732_0OK,easy2732_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2732,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w44 certify44).elim
    · exact fun _ _ d => (validated d w89 certify89).elim
    · exact fun _ _ d => (validated d w102 certify102).elim
    · exact fun _ _ d => (validated d w137 certify137).elim
    · exact fun _ _ d => (validated d w157 certify157).elim
    · exact fun _ _ d => (validated d w221 certify221).elim

/- Internal labels 3 and 9. -/
def w130 : Certificate :=
  let l15 : Line := ⟨26,![8,8,8,8,8,8],[⟨158,-923,308,1207,30920⟩]⟩
  let l21 : Line := ⟨22,![8,8,8,8,8,8],[⟨290,561,278,1025,15188⟩]⟩
  let l27 : Line := ⟨4,![8,8,8,8,8,8],[⟨8,8,85,219,2623⟩,⟨348,590,305,2439,24338⟩,⟨399,763,-258,-706,16280⟩,⟨16,1438,116,2617,22560⟩]⟩
  let l33 : Line := ⟨36,![8,8,8,8,8,8],[⟨0,4,-5,-23,331⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l15,l15,l21,l27,l33]⟩

lemma certify130 : valid ![(-1,16),(-1,16),(-1,16),(4,8),(-1,-8),(4,-16)] w130 = true := by decide +kernel

def easy2733_0 : List Short := [
  ⟨![(1,2),(-2,-4),(-2,32),(-2,32),(-1,-8),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(4,8),(-1,-8),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(4,8),(-1,-8),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(-2,32),(-1,-8),(4,-16)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,32),(-4,1),(-1,-8),(4,-16)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(-2,32),(-1,-8),(4,-16)],3,⟨39,-131,6,0,2030⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(4,-1),(-1,-8),(4,-16)],0,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(4,8),(-1,-8),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2733_0OK : easy2733_0.all quick = true := by decide +kernel

def rest2733 : List (I → P) := [![(-1,16),(-1,16),(-1,16),(4,8),(-1,-8),(4,-16)]]

lemma r2733 : handles (-1,-8) (4,-16) := by
  apply combine _ _ (easy2733_0) rest2733
  · decide +kernel
  · exact easy2733_0OK
  · intro y hy
    simp only [rest2733,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact fun _ _ d => (validated d w130 certify130).elim

/- Internal labels 3 and 11. -/
def easy2735_0 : List Short := [
  ⟨![(-1,16),(2,4),(-2,32),(-2,32),(-1,-8),(-4,-32)],5,⟨0,0,0,0,0⟩⟩]

lemma easy2735_0OK : easy2735_0.all quick = true := by decide +kernel

def rest2735 : List (I → P) := []

lemma r2735 : handles (-1,-8) (-4,-32) := by
  apply combine _ _ (easy2735_0) rest2735
  · decide +kernel
  · exact easy2735_0OK
  · simp [rest2735]

/- Internal labels 4 and 4. -/
def w61 : Certificate :=
  let l12 : Line := ⟨16,![8,8,8,8,8,8],[⟨468,-33,2348,8495,148252⟩]⟩
  let l15 : Line := ⟨14,![8,8,8,8,8,8],[⟨656,2900,267,4933,59806⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨712,-976,370,2921,44998⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨727,1763,726,3982,60694⟩]⟩
  let l28 : Line := ⟨4,![8,8,8,8,8,8],[⟨401,-968,801,1702,35446⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l15,l16,l21,l28,l28]⟩

lemma certify61 : valid ![(1,2),(-1,16),(2,4),(4,8),(2,-2),(2,-2)] w61 = true := by decide +kernel

def w179 : Certificate :=
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨764,543,380,3535,27500⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨1580,7416,1403,277,129602⟩]⟩
  let l22 : Line := ⟨7,![4,4,4,4,4,4],[⟨1207,946,-2385,1427,123261⟩]⟩
  let l28 : Line := ⟨5,![4,4,4,4,4,4],[⟨923,-557,358,1019,20045⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l21,l21,l22,l28,l28]⟩

lemma certify179 : valid ![(-1,16),(4,8),(4,8),(-4,1),(2,-2),(2,-2)] w179 = true := by decide +kernel

def w199 : Certificate :=
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨2,0,0,17,92⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨83,166,1,450,4348⟩]⟩
  let l28 : Line := ⟨-4,![4,4,4,4,4,4],[⟨1969,-2879,-2570,-12444,107683⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l16,l16,l21,l21,l28,l28]⟩

lemma certify199 : valid ![(2,4),(2,4),(4,8),(4,8),(2,-2),(2,-2)] w199 = true := by decide +kernel

def easy2828_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(-1,16),(2,-2),(2,-2)],4,⟨32,-457,79,0,4971⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-2,32),(2,-2),(2,-2)],3,⟨6,-29,9,0,554⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(4,-1),(2,-2),(2,-2)],3,⟨9,1,5,0,242⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(-4,-8),(2,-2),(2,-2)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(-4,1),(2,-2),(2,-2)],2,⟨7,-13,4,0,272⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-2,32),(2,-2),(2,-2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(4,8),(2,-2),(2,-2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-2,32),(2,-2),(2,-2)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,8),(4,8),(2,-2),(2,-2)],4,⟨31,-90,-29,0,2217⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(4,-1),(2,-2),(2,-2)],2,⟨0,0,1,0,39⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(-4,1),(2,-2),(2,-2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(4,8),(2,-2),(2,-2)],2,⟨35,-145,29,0,1718⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(4,-1),(2,-2),(2,-2)],2,⟨0,0,1,0,48⟩⟩,
  ⟨![(-1,16),(2,4),(4,-1),(4,8),(2,-2),(2,-2)],4,⟨9,-5,9,0,392⟩⟩]

lemma easy2828_0OK : easy2828_0.all quick = true := by decide +kernel

def easy2828_14 : List Short := [
  ⟨![(-1,16),(-2,-4),(-2,32),(-4,1),(2,-2),(2,-2)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(-4,-8),(2,-2),(2,-2)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-2,32),(2,-2),(2,-2)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-2,32),(2,-2),(2,-2)],1,⟨0,1,0,0,10⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(-4,1),(2,-2),(2,-2)],1,⟨7,0,8,0,318⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(-4,-8),(2,-2),(2,-2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,-8),(-4,-8),(2,-2),(2,-2)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(-4,1),(-4,1),(2,-2),(2,-2)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2828_14OK : easy2828_14.all quick = true := by decide +kernel

def rest2828 : List (I → P) := [![(1,2),(-1,16),(2,4),(4,8),(2,-2),(2,-2)],
  ![(-1,16),(4,8),(4,8),(-4,1),(2,-2),(2,-2)],
  ![(2,4),(2,4),(4,8),(4,8),(2,-2),(2,-2)]]

lemma r2828 : handles (2,-2) (2,-2) := by
  apply combine _ _ (easy2828_0 ++ easy2828_14) rest2828
  · decide +kernel
  · simp only [List.all_append,easy2828_0OK,easy2828_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2828,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact fun _ _ d => (validated d w61 certify61).elim
    · exact fun _ _ d => (validated d w179 certify179).elim
    · exact fun _ _ d => (validated d w199 certify199).elim

/- Internal labels 4 and 5. -/
def w14 : Certificate :=
  let l12 : Line := ⟨16,![8,8,8,8,8,8],[⟨2372,3679,-432,10042,117720⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨155,385,152,1479,16641⟩]⟩
  let l28 : Line := ⟨22,![8,8,8,8,8,8],[⟨14,-34,-229,-1379,15673⟩]⟩
  let l29 : Line := ⟨-2,![8,8,8,8,8,8],[⟨632,7437,1682,9065,119944⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l12,l16,l16,l28,l29]⟩

lemma certify14 : valid ![(1,2),(1,2),(2,4),(2,4),(2,-2),(2,16)] w14 = true := by decide +kernel

def w82 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨1592,-6713,-2517,-4543,172874⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨466,-1223,966,12100,83743⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨2128,-5167,2452,5304,131482⟩]⟩
  let l22 : Line := ⟨13,![4,4,4,4,4,4],[⟨146,-1162,-581,4571,57649⟩]⟩
  let l28 : Line := ⟨14,![4,4,4,4,4,4],[⟨178,81,91,736,5464⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨944,-562,917,3197,50561⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l16,l21,l22,l28,l29]⟩

lemma certify82 : valid ![(1,2),(2,4),(4,8),(-4,1),(2,-2),(2,16)] w82 = true := by decide +kernel

def w174 : Certificate :=
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨829,-2790,-92,3116,54236⟩]⟩
  let l18 : Line := ⟨11,![4,4,4,4,4,4],[⟨338,-1239,837,3296,35168⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨745,-1061,1932,7015,81590⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨892,-2007,23,829,29248⟩]⟩
  let l28 : Line := ⟨2,![4,4,4,4,4,4],[⟨284,1459,-801,-4372,38451⟩]⟩
  let l29 : Line := ⟨-4,![4,4,4,4,4,4],[⟨758,-1213,428,10065,71616⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l18,l21,l22,l28,l29]⟩

lemma certify174 : valid ![(-1,16),(-2,-4),(4,8),(-4,1),(2,-2),(2,16)] w174 = true := by decide +kernel

def w233 : Certificate :=
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨849,1454,-2,12654,66620⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨1,62,31,-487,3619⟩]⟩
  let l28 : Line := ⟨14,![4,4,4,4,4,4],[⟨41,-110,97,1534,8038⟩]⟩
  let l29 : Line := ⟨-4,![4,4,4,4,4,4],[⟨2541,682,2280,9607,108917⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l21,l21,l22,l22,l28,l29]⟩

lemma certify233 : valid ![(4,8),(4,8),(-4,1),(-4,1),(2,-2),(2,16)] w233 = true := by decide +kernel

def easy2829_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,-2),(-1,16),(2,-2),(2,16)],2,⟨6,-148,37,0,2148⟩⟩,
  ⟨![(1,2),(1,2),(-1,16),(-4,1),(2,-2),(2,16)],3,⟨100,-109,-36,0,2904⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-1,16),(2,-2),(2,16)],4,⟨4,-19,7,0,378⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(4,-1),(2,-2),(2,16)],3,⟨9,-17,8,0,401⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(4,8),(2,-2),(2,16)],5,⟨23,-5,-126,0,7276⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(-4,-8),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(1,2),(-1,16),(2,4),(-2,-4),(2,-2),(2,16)],3,⟨57,424,-115,0,7864⟩⟩,
  ⟨![(1,2),(-1,16),(2,-32),(-2,32),(2,-2),(2,16)],2,⟨1,0,0,0,0⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(-4,1),(2,-2),(2,16)],2,⟨30,-29,38,0,1853⟩⟩,
  ⟨![(1,2),(-1,16),(4,8),(-4,-8),(2,-2),(2,16)],4,⟨38,-73,40,0,1992⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(4,-1),(2,-2),(2,16)],5,⟨7,-11,5,0,267⟩⟩,
  ⟨![(1,2),(-2,32),(-4,1),(-4,-8),(2,-2),(2,16)],3,⟨7,22,-5,0,349⟩⟩,
  ⟨![(1,-16),(-1,-2),(2,4),(-2,32),(2,-2),(2,16)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(4,-1),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩]

lemma easy2829_0OK : easy2829_0.all quick = true := by decide +kernel

def easy2829_14 : List Short := [
  ⟨![(1,-16),(-1,16),(2,4),(4,8),(2,-2),(2,16)],5,⟨30,-56,23,0,1446⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(-4,-8),(2,-2),(2,16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(-4,1),(2,-2),(2,16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,-4),(-2,32),(2,-2),(2,16)],3,⟨0,0,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,8),(4,8),(2,-2),(2,16)],4,⟨7,-9,6,0,291⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(4,8),(2,-2),(2,16)],2,⟨7,-16,6,0,242⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,-1),(4,-1),(2,-2),(2,16)],5,⟨1,-3,1,0,66⟩⟩,
  ⟨![(-1,-2),(2,4),(4,-1),(4,8),(2,-2),(2,16)],5,⟨9,-19,8,0,429⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(-4,1),(2,-2),(2,16)],2,⟨1,-1,0,0,36⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(-4,-8),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(4,8),(4,8),(-4,1),(2,-2),(2,16)],5,⟨53,374,118,0,6687⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(-2,-4),(2,-2),(2,16)],4,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-1,16),(2,4),(-2,-4),(4,-1),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(4,-1),(2,-2),(2,16)],1,⟨1,0,0,0,0⟩⟩]

lemma easy2829_14OK : easy2829_14.all quick = true := by decide +kernel

def easy2829_28 : List Short := [
  ⟨![(-1,16),(4,-1),(4,-1),(-4,1),(2,-2),(2,16)],5,⟨8,-17,6,0,408⟩⟩,
  ⟨![(-1,16),(4,-1),(4,8),(-4,-8),(2,-2),(2,16)],4,⟨1,-3,1,0,57⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(4,8),(2,-2),(2,16)],5,⟨20,11,31,0,1390⟩⟩,
  ⟨![(2,4),(2,4),(4,-1),(4,-1),(2,-2),(2,16)],2,⟨0,0,1,0,45⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(4,8),(2,-2),(2,16)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(-4,-8),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(2,4),(4,-1),(4,8),(-4,1),(2,-2),(2,16)],1,⟨13,124,15,0,2079⟩⟩,
  ⟨![(2,4),(4,8),(4,8),(-4,-8),(2,-2),(2,16)],5,⟨9,8,9,0,496⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(-4,-8),(2,-2),(2,16)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(-4,1),(-4,1),(2,-2),(2,16)],1,⟨1,-1,0,0,36⟩⟩,
  ⟨![(-2,32),(4,-1),(-4,1),(-4,-8),(2,-2),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-2,32),(4,8),(-4,-8),(-4,-8),(2,-2),(2,16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2829_28OK : easy2829_28.all quick = true := by decide +kernel

def rest2829 : List (I → P) := [![(1,2),(1,2),(2,4),(2,4),(2,-2),(2,16)],
  ![(1,2),(2,4),(4,8),(-4,1),(2,-2),(2,16)],
  ![(-1,16),(-2,-4),(4,8),(-4,1),(2,-2),(2,16)],
  ![(4,8),(4,8),(-4,1),(-4,1),(2,-2),(2,16)]]

lemma r2829 : handles (2,-2) (2,16) := by
  apply combine _ _ (easy2829_0 ++ easy2829_14 ++ easy2829_28) rest2829
  · decide +kernel
  · simp only [List.all_append,easy2829_0OK,easy2829_14OK,easy2829_28OK,Bool.and_true]
  · intro y hy
    simp only [rest2829,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w14 certify14).elim
    · exact fun _ _ d => (validated d w82 certify82).elim
    · exact fun _ _ d => (validated d w174 certify174).elim
    · exact fun _ _ d => (validated d w233 certify233).elim

/- Internal labels 4 and 7. -/
def w23 : Certificate :=
  let l12 : Line := ⟨17,![41,41,41,41,53,53],[⟨39,697,-443,1684,108105⟩,⟨1525,6337,-2107,8332,547371⟩,⟨632,-4007,1776,6586,319074⟩,⟨9298,39863,9509,2251,730537⟩]⟩
  let l21 : Line := ⟨1,![71,71,41,41,53,53],[⟨57,103,-46,2602,139941⟩,⟨1242,-2848,-1424,7925,519159⟩,⟨1336,3682,1851,5059,244370⟩,⟨1537,-2216,-1109,-5346,389553⟩,⟨2120,767,-1718,-7048,528479⟩,⟨136,3189,-244,2732,149806⟩]⟩
  let l28 : Line := ⟨8,![53,53,53,53,28,28],[⟨35,-88,42,36,1736⟩,⟨3523,-5838,3116,1859,120583⟩]⟩
  let l31 : Line := ⟨72,![53,53,53,53,28,28],[⟨9,-6,-13,-22,1004⟩,⟨454,-793,283,-1125,75019⟩,⟨462,1081,76,1543,85665⟩,⟨228,-1124,409,2242,117665⟩]⟩
  ⟨5,1,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (-1,4) then 1 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (2,1) then 6 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -42 else
    if a = (1,2) ∧ b = (2,-2) ∧ e = (1,2) then 19 else
    if a = (1,2) ∧ b = (2,-2) ∧ e = (4,8) then -2 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (4,8) then -12 else 0),
    ![l12,l12,l21,l21,l28,l31]⟩

lemma certify23 : valid ![(1,2),(1,2),(4,8),(4,8),(2,-2),(-2,8)] w23 = true := by decide +kernel

def w52 : Certificate :=
  let l12 : Line := ⟨28,![8,8,8,8,8,8],[⟨286,-90,41,502,7652⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨699,-764,933,3310,69353⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨18,0,0,-83,664⟩]⟩
  let l28 : Line := ⟨10,![8,8,8,8,8,8],[⟨938,-2099,915,1668,39842⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨114,139,-315,-1062,18207⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l15,l16,l16,l28,l31]⟩

lemma certify52 : valid ![(1,2),(-1,16),(2,4),(2,4),(2,-2),(-2,8)] w52 = true := by decide +kernel

def w166 : Certificate :=
  let l15 : Line := ⟨4,![4,4,4,4,4,4],[⟨1572,-4521,-1324,7718,145448⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨1446,-6035,817,8665,125560⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨771,-1223,-2423,-11699,122920⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨263,-1584,-188,3250,33229⟩]⟩
  let l28 : Line := ⟨14,![4,4,4,4,4,4],[⟨9,-357,134,1553,9176⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨256,-402,169,1079,10937⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l16,l21,l22,l28,l31]⟩

lemma certify166 : valid ![(-1,16),(2,4),(4,8),(-4,1),(2,-2),(-2,8)] w166 = true := by decide +kernel

def easy2831_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,-4),(-2,32),(2,-2),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(4,8),(2,-2),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-1,16),(2,-2),(-2,8)],4,⟨36,-101,25,0,1242⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-4,1),(2,-2),(-2,8)],3,⟨28,152,0,0,1788⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,-1),(2,-2),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(4,-1),(4,8),(4,8),(2,-2),(-2,8)],4,⟨5,-14,9,0,362⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-2,32),(2,-2),(-2,8)],5,⟨1,-3,1,0,57⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-1,16),(2,-2),(-2,8)],4,⟨7,-35,9,0,417⟩⟩,
  ⟨![(1,-16),(-2,32),(4,-1),(4,8),(2,-2),(-2,8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-2,32),(2,-2),(-2,8)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(2,-2),(-2,8)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(4,8),(2,-2),(-2,8)],4,⟨43,-179,44,0,2136⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,-8),(2,-2),(-2,8)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(-4,1),(2,-2),(-2,8)],2,⟨1,-1,0,0,38⟩⟩]

lemma easy2831_0OK : easy2831_0.all quick = true := by decide +kernel

def easy2831_14 : List Short := [
  ⟨![(-1,16),(-1,16),(2,4),(-2,-4),(2,-2),(-2,8)],5,⟨19,-110,27,0,1355⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-2,32),(2,-2),(-2,8)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(-4,1),(2,-2),(-2,8)],2,⟨8,-14,4,0,206⟩⟩,
  ⟨![(-1,16),(-1,16),(4,8),(-4,-8),(2,-2),(-2,8)],5,⟨37,-148,40,0,2401⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(4,-1),(2,-2),(-2,8)],3,⟨8,-3,3,0,147⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,-8),(2,-2),(-2,8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(4,8),(2,-2),(-2,8)],4,⟨82,302,129,0,8749⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,-8),(2,-2),(-2,8)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(2,4),(-2,32),(-4,1),(-4,1),(2,-2),(-2,8)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(4,8),(2,-2),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,-1),(2,-2),(-2,8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(4,8),(4,8),(4,8),(2,-2),(-2,8)],4,⟨22,-52,35,0,1405⟩⟩,
  ⟨![(4,-1),(4,-1),(4,8),(4,8),(2,-2),(-2,8)],4,⟨1,-3,1,0,39⟩⟩]

lemma easy2831_14OK : easy2831_14.all quick = true := by decide +kernel

def rest2831 : List (I → P) := [![(1,2),(1,2),(4,8),(4,8),(2,-2),(-2,8)],
  ![(1,2),(-1,16),(2,4),(2,4),(2,-2),(-2,8)],
  ![(-1,16),(2,4),(4,8),(-4,1),(2,-2),(-2,8)]]

lemma r2831 : handles (2,-2) (-2,8) := by
  apply combine _ _ (easy2831_0 ++ easy2831_14) rest2831
  · decide +kernel
  · simp only [List.all_append,easy2831_0OK,easy2831_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2831,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact fun _ _ d => (validated d w23 certify23).elim
    · exact fun _ _ d => (validated d w52 certify52).elim
    · exact fun _ _ d => (validated d w166 certify166).elim

/- Internal labels 4 and 8. -/
def w24 : Certificate :=
  let l12 : Line := ⟨11,![8,8,8,8,8,8],[⟨806,-610,1942,7359,107876⟩,⟨268,1532,1111,4186,67888⟩,⟨2095,-1912,1917,-6742,147360⟩]⟩
  let l21 : Line := ⟨9,![8,8,8,8,8,8],[⟨1715,4412,535,8575,113248⟩]⟩
  let l28 : Line := ⟨28,![8,8,16,16,8,8],[⟨72,-570,-278,-1511,25592⟩]⟩
  let l32 : Line := ⟨28,![12,12,16,16,8,8],[⟨530,-761,-142,-3985,56730⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then -1 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then -1 else
    if a = (1,2) ∧ b = (2,-2) ∧ e = (2,4) then 2 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -4 else
    if a = (4,8) ∧ b = (2,-2) ∧ e = (4,8) then -8 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -8 else 0),
    ![l12,l12,l21,l21,l28,l32]⟩

lemma certify24 : valid ![(1,2),(1,2),(4,8),(4,8),(2,-2),(4,2)] w24 = true := by decide +kernel

def w49 : Certificate :=
  let l12 : Line := ⟨28,![8,8,8,8,8,8],[⟨127,-641,-189,1220,22073⟩]⟩
  let l15 : Line := ⟨26,![8,8,8,8,8,8],[⟨453,-538,607,3498,55368⟩]⟩
  let l22 : Line := ⟨8,![8,8,8,8,8,8],[⟨1847,-4919,-134,385,52797⟩]⟩
  let l28 : Line := ⟨28,![8,8,8,8,8,8],[⟨144,-676,203,619,10535⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨526,1611,526,4650,54558⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l15,l15,l22,l28,l32]⟩

lemma certify49 : valid ![(1,2),(-1,16),(-1,16),(-4,1),(2,-2),(4,2)] w49 = true := by decide +kernel

def w53 : Certificate :=
  let l12 : Line := ⟨66,![45,45,45,45,69,69],[⟨50,-87,7,-515,35943⟩,⟨1384,2899,1781,7076,461248⟩,⟨943,4852,1967,-7491,654888⟩]⟩
  let l15 : Line := ⟨52,![45,45,51,51,69,72],[⟨337,-280,389,-2239,170621⟩,⟨1011,674,-251,8400,593570⟩,⟨2315,4019,2114,8436,557946⟩]⟩
  let l16 : Line := ⟨58,![45,45,45,45,69,69],[⟨157,528,53,2384,164535⟩,⟨1899,6691,-50,8074,591967⟩,⟨3203,-5435,-2675,-7667,479289⟩,⟨2268,10894,751,8317,588205⟩,⟨5809,6839,5319,2832,281250⟩]⟩
  let l28 : Line := ⟨21,![69,69,69,69,39,39],[⟨308,196,443,362,21327⟩,⟨297,-116,-82,2079,149596⟩,⟨790,5141,-1087,-8210,580158⟩,⟨636,-3189,-1143,7874,626310⟩]⟩
  let l32 : Line := ⟨138,![69,118,69,69,39,39],[⟨31,48,82,425,32012⟩,⟨450,1045,327,1808,137096⟩,⟨214,26,353,2639,196293⟩,⟨277,673,11,-2461,295347⟩,⟨121,521,420,385,33854⟩,⟨289,-158,449,-2627,325915⟩,⟨441,-928,243,1652,122124⟩]⟩
  ⟨9,1,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (1,8) then -21 else
    if a = (1,2) ∧ b = (2,4) ∧ e = (1,8) then -21 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 70 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (-1,16) then 3 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -23 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (4,-4) then 6 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (-4,16) then 6 else
    if a = (-1,16) ∧ b = (2,-2) ∧ e = (1,2) then 15 else
    if a = (-1,16) ∧ b = (2,-2) ∧ e = (2,4) then 3 else
    if a = (-1,16) ∧ b = (2,-2) ∧ e = (4,8) then -9 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (1,2) then 22 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,-2) then 69 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -42 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (4,-1) then -49 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (1,2) then 47 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (-1,16) then -3 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (2,4) then 6 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (-2,32) then -14 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 45 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then -18 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-2,-4) then 23 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -23 else
    if a = (2,-2) ∧ b = (4,2) ∧ e = (-1,1) then -23 else 0),
    ![l12,l15,l16,l16,l28,l32]⟩

lemma certify53 : valid ![(1,2),(-1,16),(2,4),(2,4),(2,-2),(4,2)] w53 = true := by decide +kernel

def w111 : Certificate :=
  let l14 : Line := ⟨4,![4,4,4,4,4,4],[⟨1029,2982,1433,9382,82910⟩]⟩
  let l15 : Line := ⟨7,![5,4,4,4,4,4],[⟨1698,-7687,2250,1992,139567⟩]⟩
  let l16 : Line := ⟨13,![7,4,4,4,4,5],[⟨838,-148,163,9273,48921⟩]⟩
  let l21 : Line := ⟨8,![7,4,4,4,4,4],[⟨37,-2182,-341,-4069,34418⟩]⟩
  let l28 : Line := ⟨2,![4,4,4,4,4,4],[⟨521,-450,696,2218,30443⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨98,105,124,1393,9352⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (2,1) then -3 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (4,32) then -3 else
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (-1,-2) ∧ b = (2,-2) ∧ e = (-1,16) then 3 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 3 else 0),
    ![l14,l15,l16,l21,l28,l32]⟩

lemma certify111 : valid ![(-1,-2),(-1,16),(2,4),(4,8),(2,-2),(4,2)] w111 = true := by decide +kernel

def w134 : Certificate :=
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨617,-323,245,3573,29220⟩]⟩
  let l16 : Line := ⟨7,![4,4,4,4,4,4],[⟨1900,6114,1583,4829,104629⟩]⟩
  let l18 : Line := ⟨8,![4,4,4,4,4,4],[⟨93,2614,-870,-1012,56595⟩]⟩
  let l28 : Line := ⟨5,![4,4,4,4,4,4],[⟨54,-303,274,1492,12014⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨115,335,75,1453,8767⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l15,l16,l18,l28,l32]⟩

lemma certify134 : valid ![(-1,16),(-1,16),(2,4),(-2,-4),(2,-2),(4,2)] w134 = true := by decide +kernel

def w148 : Certificate :=
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨848,403,780,4539,44712⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨826,-203,-153,2535,22045⟩]⟩
  let l23 : Line := ⟨7,![4,4,4,4,4,4],[⟨467,-2133,948,-353,38036⟩]⟩
  let l28 : Line := ⟨5,![4,4,4,4,4,4],[⟨27,-166,93,374,3803⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨230,-227,-255,-2272,16123⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l15,l21,l23,l28,l32]⟩

lemma certify148 : valid ![(-1,16),(-1,16),(4,8),(-4,-8),(2,-2),(4,2)] w148 = true := by decide +kernel

def w167 : Certificate :=
  let l15 : Line := ⟨99,![46,46,46,46,35,35],[⟨36,-220,-33,-526,26497⟩,⟨397,-125,-389,1722,87442⟩,⟨789,3969,1695,6790,378062⟩,⟨715,5897,-2043,7363,373939⟩]⟩
  let l16 : Line := ⟨128,![46,46,46,46,35,35],[⟨377,-1077,385,-4456,204532⟩]⟩
  let l21 : Line := ⟨101,![46,46,46,71,35,35],[⟨374,-1273,21,2559,137919⟩,⟨158,1275,-379,2606,123982⟩,⟨1496,-4131,633,6000,344346⟩,⟨259,1550,193,-5367,398690⟩,⟨758,-966,251,6957,344625⟩]⟩
  let l22 : Line := ⟨53,![46,46,46,46,35,35],[⟨70,1420,460,-2767,130072⟩,⟨2483,-19945,-4127,-3001,386458⟩,⟨6043,21944,-6818,3965,437459⟩]⟩
  let l28 : Line := ⟨152,![35,35,35,60,47,47],[⟨763,-1702,-818,-3781,200123⟩]⟩
  let l32 : Line := ⟨144,![35,35,35,35,47,47],[⟨19,286,-99,409,17067⟩]⟩
  ⟨8,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,-8) then 14 else
    if a = (-1,16) ∧ b = (-4,1) ∧ e = (1,8) then -9 else
    if a = (-1,16) ∧ b = (-4,1) ∧ e = (2,-8) then 23 else
    if a = (-1,16) ∧ b = (2,-2) ∧ e = (1,2) then 5 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -5 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then 5 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,-8) then -14 else
    if a = (2,4) ∧ b = (-4,1) ∧ e = (4,32) then 14 else
    if a = (4,8) ∧ b = (-4,1) ∧ e = (-1,4) then 28 else
    if a = (4,8) ∧ b = (-4,1) ∧ e = (2,-8) then 61 else
    if a = (-4,1) ∧ b = (2,-2) ∧ e = (4,-1) then -61 else 0),
    ![l15,l16,l21,l22,l28,l32]⟩

lemma certify167 : valid ![(-1,16),(2,4),(4,8),(-4,1),(2,-2),(4,2)] w167 = true := by decide +kernel

def w190 : Certificate :=
  let l16 : Line := ⟨46,![43,43,43,43,61,61],[⟨4,13,7,7,346⟩,⟨1637,-5581,1762,4880,276161⟩,⟨1029,-3506,1387,-7663,519759⟩,⟨593,-5429,1461,-7321,499689⟩,⟨1616,-4711,-218,-7275,435657⟩]⟩
  let l21 : Line := ⟨-15,![43,43,43,43,61,61],[⟨77,-1357,-208,-226,18606⟩,⟨1096,4128,-1711,-8458,486985⟩,⟨563,16986,3045,-2762,388748⟩,⟨7172,601,7437,4993,353362⟩,⟨2694,6807,856,-7967,550460⟩]⟩
  let l28 : Line := ⟨-17,![61,61,61,61,32,32],[⟨276,-806,-53,2122,173916⟩,⟨1991,115,-1010,3850,356595⟩,⟨426,-6069,-343,4517,389962⟩,⟨381,5026,1088,-8373,605306⟩,⟨1259,-6126,-894,2618,264604⟩]⟩
  let l32 : Line := ⟨50,![61,61,61,61,32,32],[⟨228,1213,24,2595,158619⟩,⟨241,-3379,-236,-4238,259983⟩,⟨2056,4503,-410,-8363,508040⟩,⟨2139,6248,945,5572,335028⟩]⟩
  ⟨7,1,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then 1 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-1,4) then 6 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then -4 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (1,2) then 45 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (-2,32) then -10 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 12 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -4 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then -4 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-2,-4) then 1 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (4,8) ∧ b = (2,-2) ∧ e = (1,2) then 25 else
    if a = (4,8) ∧ b = (2,-2) ∧ e = (2,4) then 8 else
    if a = (4,8) ∧ b = (2,-2) ∧ e = (4,8) then -26 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-1,-2) then -7 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then 20 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 31 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -14 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-4,-8) then 24 else
    if a = (2,-2) ∧ b = (4,2) ∧ e = (-1,1) then -37 else 0),
    ![l16,l16,l16,l21,l28,l32]⟩

lemma certify190 : valid ![(2,4),(2,4),(2,4),(4,8),(2,-2),(4,2)] w190 = true := by decide +kernel

def easy2832_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,-4),(-2,32),(2,-2),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(4,8),(2,-2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-1,16),(2,-2),(4,2)],4,⟨67,-439,129,0,5313⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,-1),(2,-2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(4,-1),(4,8),(4,8),(2,-2),(4,2)],4,⟨9,31,40,0,2025⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-2,32),(2,-2),(4,2)],4,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-1,16),(2,-2),(4,2)],4,⟨28,-100,29,0,1245⟩⟩,
  ⟨![(1,-16),(-2,32),(4,-1),(4,8),(2,-2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-2,32),(2,-2),(4,2)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(2,-2),(4,2)],3,⟨7,4,3,0,170⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,-8),(2,-2),(4,2)],3,⟨7,22,-5,0,424⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(-4,1),(2,-2),(4,2)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-2,32),(2,-2),(4,2)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(-4,1),(2,-2),(4,2)],2,⟨68,-33,30,0,1473⟩⟩]

lemma easy2832_0OK : easy2832_0.all quick = true := by decide +kernel

def easy2832_14 : List Short := [
  ⟨![(-1,16),(2,4),(2,4),(4,-1),(2,-2),(4,2)],3,⟨6,139,-38,0,2134⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,-8),(2,-2),(4,2)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,-8),(2,-2),(4,2)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(-4,1),(-4,1),(2,-2),(4,2)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(4,8),(2,-2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,-1),(2,-2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(4,8),(4,8),(4,8),(2,-2),(4,2)],4,⟨32,121,29,0,1953⟩⟩,
  ⟨![(4,-1),(4,-1),(4,8),(4,8),(2,-2),(4,2)],4,⟨3,-13,8,0,325⟩⟩]

lemma easy2832_14OK : easy2832_14.all quick = true := by decide +kernel

def rest2832 : List (I → P) := [![(1,2),(1,2),(4,8),(4,8),(2,-2),(4,2)],
  ![(1,2),(-1,16),(-1,16),(-4,1),(2,-2),(4,2)],
  ![(1,2),(-1,16),(2,4),(2,4),(2,-2),(4,2)],
  ![(-1,-2),(-1,16),(2,4),(4,8),(2,-2),(4,2)],
  ![(-1,16),(-1,16),(2,4),(-2,-4),(2,-2),(4,2)],
  ![(-1,16),(-1,16),(4,8),(-4,-8),(2,-2),(4,2)],
  ![(-1,16),(2,4),(4,8),(-4,1),(2,-2),(4,2)],
  ![(2,4),(2,4),(2,4),(4,8),(2,-2),(4,2)]]

lemma r2832 : handles (2,-2) (4,2) := by
  apply combine _ _ (easy2832_0 ++ easy2832_14) rest2832
  · decide +kernel
  · simp only [List.all_append,easy2832_0OK,easy2832_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2832,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w24 certify24).elim
    · exact fun _ _ d => (validated d w49 certify49).elim
    · exact fun _ _ d => (validated d w53 certify53).elim
    · exact fun _ _ d => (validated d w111 certify111).elim
    · exact fun _ _ d => (validated d w134 certify134).elim
    · exact fun _ _ d => (validated d w148 certify148).elim
    · exact fun _ _ d => (validated d w167 certify167).elim
    · exact fun _ _ d => (validated d w190 certify190).elim

/- Internal labels 4 and 10. -/
def w62 : Certificate :=
  let l12 : Line := ⟨14,![4,4,4,4,4,4],[⟨215,-9,-474,4661,36425⟩]⟩
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨97,-7,25,497,3566⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨987,3197,-1305,12987,130337⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨643,1195,-815,-3953,42707⟩]⟩
  let l28 : Line := ⟨5,![4,4,4,4,4,4],[⟨542,-5240,1426,1781,75130⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨305,-698,217,1275,14344⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l15,l16,l21,l28,l34]⟩

lemma certify62 : valid ![(1,2),(-1,16),(2,4),(4,8),(2,-2),(-4,4)] w62 = true := by decide +kernel

def w180 : Certificate :=
  let l15 : Line := ⟨4,![4,4,4,4,4,4],[⟨2444,-4691,1392,5391,102988⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨225,-1053,158,2858,26366⟩]⟩
  let l22 : Line := ⟨7,![4,4,4,4,4,4],[⟨643,-1514,697,1488,30286⟩]⟩
  let l28 : Line := ⟨14,![4,4,4,4,4,4],[⟨82,-139,54,349,3492⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨263,-938,315,1223,17368⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l21,l21,l22,l28,l34]⟩

lemma certify180 : valid ![(-1,16),(4,8),(4,8),(-4,1),(2,-2),(-4,4)] w180 = true := by decide +kernel

def w200 : Certificate :=
  let l16 : Line := ⟨26,![8,8,8,8,11,8],[⟨2580,-190,-1396,12887,177084⟩]⟩
  let l21 : Line := ⟨22,![8,8,8,8,12,8],[⟨533,2624,557,3577,50195⟩]⟩
  let l28 : Line := ⟨-45,![8,8,8,8,8,8],[⟨1589,-1963,-2121,-5325,84444⟩,⟨1867,-527,971,-6614,92616⟩,⟨1425,-6127,1250,3307,92572⟩,⟨1542,4366,-1309,5921,244789⟩]⟩
  let l34 : Line := ⟨24,![8,8,8,8,14,8],[⟨782,1610,-575,-4084,53165⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (-2,2) then 6 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (-2,32) then -2 else
    if a = (2,4) ∧ b = (2,-2) ∧ e = (-4,1) then 19 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (2,4) then 2 else
    if a = (4,8) ∧ b = (2,-2) ∧ e = (-4,1) then 20 else
    if a = (2,-2) ∧ b = (-4,4) ∧ e = (2,-2) then 4 else
    if a = (2,-2) ∧ b = (-4,4) ∧ e = (2,16) then -10 else 0),
    ![l16,l16,l21,l21,l28,l34]⟩

lemma certify200 : valid ![(2,4),(2,4),(4,8),(4,8),(2,-2),(-4,4)] w200 = true := by decide +kernel

def easy2834_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(-1,16),(2,-2),(-4,4)],5,⟨87,18,124,0,5163⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-2,32),(2,-2),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(4,-1),(2,-2),(-4,4)],3,⟨5,-6,2,0,102⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(-4,-8),(2,-2),(-4,4)],3,⟨7,22,-5,0,424⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(-4,1),(2,-2),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-2,32),(2,-2),(-4,4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(4,8),(2,-2),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-2,32),(2,-2),(-4,4)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,8),(4,8),(2,-2),(-4,4)],4,⟨23,-38,34,0,1385⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(4,-1),(2,-2),(-4,4)],2,⟨1,-3,1,0,60⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(-4,1),(2,-2),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(4,8),(2,-2),(-4,4)],2,⟨77,203,-120,0,5621⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(4,-1),(2,-2),(-4,4)],2,⟨0,0,1,0,48⟩⟩,
  ⟨![(-1,16),(2,4),(4,-1),(4,8),(2,-2),(-4,4)],4,⟨14,-62,7,0,664⟩⟩]

lemma easy2834_0OK : easy2834_0.all quick = true := by decide +kernel

def easy2834_14 : List Short := [
  ⟨![(-1,16),(-2,-4),(-2,32),(-4,1),(2,-2),(-4,4)],2,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(-4,-8),(2,-2),(-4,4)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-2,32),(2,-2),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-2,32),(2,-2),(-4,4)],1,⟨0,1,0,0,10⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(-4,1),(2,-2),(-4,4)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(-4,-8),(2,-2),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,-8),(-4,-8),(2,-2),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(-4,1),(-4,1),(2,-2),(-4,4)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2834_14OK : easy2834_14.all quick = true := by decide +kernel

def rest2834 : List (I → P) := [![(1,2),(-1,16),(2,4),(4,8),(2,-2),(-4,4)],
  ![(-1,16),(4,8),(4,8),(-4,1),(2,-2),(-4,4)],
  ![(2,4),(2,4),(4,8),(4,8),(2,-2),(-4,4)]]

lemma r2834 : handles (2,-2) (-4,4) := by
  apply combine _ _ (easy2834_0 ++ easy2834_14) rest2834
  · decide +kernel
  · simp only [List.all_append,easy2834_0OK,easy2834_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2834,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact fun _ _ d => (validated d w62 certify62).elim
    · exact fun _ _ d => (validated d w180 certify180).elim
    · exact fun _ _ d => (validated d w200 certify200).elim

/- Internal labels 5 and 5. -/
def w6 : Certificate :=
  let l12 : Line := ⟨2,![4,4,4,4,4,4],[⟨1844,-2231,-851,8800,103246⟩]⟩
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨320,-771,231,1497,14220⟩]⟩
  let l22 : Line := ⟨10,![4,4,4,4,4,4],[⟨66,-376,-165,1501,17487⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨213,490,123,1597,14171⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l12,l14,l22,l29,l29]⟩

lemma certify6 : valid ![(1,2),(1,2),(-1,-2),(-4,1),(2,16),(2,16)] w6 = true := by decide +kernel

def w78 : Certificate :=
  let l12 : Line := ⟨14,![4,4,4,4,4,4],[⟨145,231,34,1175,7154⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨98,5440,-998,-12875,124766⟩]⟩
  let l18 : Line := ⟨14,![4,4,4,4,4,4],[⟨240,-698,132,1399,14060⟩]⟩
  let l22 : Line := ⟨10,![4,4,4,4,4,4],[⟨900,-1173,-240,4507,43444⟩]⟩
  let l29 : Line := ⟨8,![4,4,4,4,4,4],[⟨90,-43,55,315,4959⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l16,l18,l22,l29,l29]⟩

lemma certify78 : valid ![(1,2),(2,4),(-2,-4),(-4,1),(2,16),(2,16)] w78 = true := by decide +kernel

def easy2929_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,-2),(-1,-2),(2,16),(2,16)],2,⟨33,-61,40,0,1539⟩⟩,
  ⟨![(1,2),(1,2),(2,4),(-4,-8),(2,16),(2,16)],3,⟨25,-154,21,0,1200⟩⟩,
  ⟨![(1,2),(1,2),(-4,1),(-4,1),(2,16),(2,16)],2,⟨9,-32,-3,0,519⟩⟩,
  ⟨![(1,2),(1,-16),(-1,-2),(-1,16),(2,16),(2,16)],4,⟨87,-64,122,0,4653⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-4,1),(2,16),(2,16)],2,⟨15,152,26,0,2164⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(2,4),(2,16),(2,16)],4,⟨57,505,29,0,7107⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,-2),(4,-1),(2,16),(2,16)],1,⟨5,-22,7,0,276⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-2,-4),(2,16),(2,16)],3,⟨19,-142,31,0,1364⟩⟩,
  ⟨![(1,2),(-1,-2),(2,-32),(-2,32),(2,16),(2,16)],2,⟨1,0,0,0,0⟩⟩,
  ⟨![(1,2),(-1,-2),(4,-1),(-4,1),(2,16),(2,16)],2,⟨5,-2,3,0,123⟩⟩,
  ⟨![(1,2),(-1,-2),(4,8),(-4,-8),(2,16),(2,16)],4,⟨8,-14,5,0,360⟩⟩,
  ⟨![(1,2),(-1,16),(2,-32),(4,8),(2,16),(2,16)],2,⟨1,3,-1,0,30⟩⟩,
  ⟨![(1,2),(-1,16),(-2,-4),(-4,-8),(2,16),(2,16)],2,⟨2,-25,3,0,248⟩⟩,
  ⟨![(1,2),(2,4),(4,-1),(-4,-8),(2,16),(2,16)],3,⟨4,-27,6,0,237⟩⟩]

lemma easy2929_0OK : easy2929_0.all quick = true := by decide +kernel

def easy2929_14 : List Short := [
  ⟨![(1,2),(2,-32),(-2,32),(-4,1),(2,16),(2,16)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(1,2),(4,-1),(-4,1),(-4,1),(2,16),(2,16)],1,⟨37,13,40,0,1706⟩⟩,
  ⟨![(1,2),(4,8),(-4,1),(-4,-8),(2,16),(2,16)],3,⟨21,-67,11,0,561⟩⟩,
  ⟨![(1,-16),(1,-16),(-1,16),(-1,16),(2,16),(2,16)],4,⟨7,-11,6,0,324⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,16),(4,-1),(2,16),(2,16)],0,⟨2,-14,8,0,216⟩⟩,
  ⟨![(1,-16),(-1,-2),(2,4),(4,8),(2,16),(2,16)],0,⟨15,-104,36,0,1092⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(-4,-8),(2,16),(2,16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-2,-4),(2,16),(2,16)],4,⟨23,-13,26,0,1075⟩⟩,
  ⟨![(1,-16),(-1,16),(2,-32),(-2,32),(2,16),(2,16)],2,⟨1,3,-1,0,60⟩⟩,
  ⟨![(1,-16),(-1,16),(4,-1),(-4,1),(2,16),(2,16)],4,⟨28,-24,14,0,1164⟩⟩,
  ⟨![(1,-16),(-1,16),(4,8),(-4,-8),(2,16),(2,16)],4,⟨8,-13,9,0,424⟩⟩,
  ⟨![(1,-16),(2,4),(2,4),(4,-1),(2,16),(2,16)],3,⟨7,-11,9,0,347⟩⟩,
  ⟨![(1,-16),(2,4),(4,8),(-4,1),(2,16),(2,16)],4,⟨403,888,610,0,35067⟩⟩,
  ⟨![(1,-16),(-2,32),(-4,1),(-4,-8),(2,16),(2,16)],3,⟨7,22,-5,0,349⟩⟩]

lemma easy2929_14OK : easy2929_14.all quick = true := by decide +kernel

def easy2929_28 : List Short := [
  ⟨![(-1,-2),(-1,-2),(-2,-4),(4,8),(2,16),(2,16)],2,⟨5,-27,9,0,336⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,-1),(4,-1),(2,16),(2,16)],0,⟨1,-3,1,0,39⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-2,-4),(2,16),(2,16)],1,⟨1,-1,0,0,27⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,-4),(4,-1),(2,16),(2,16)],2,⟨4,-25,6,0,248⟩⟩,
  ⟨![(-1,-2),(2,-32),(-2,32),(4,-1),(2,16),(2,16)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(-1,-2),(-2,-4),(4,8),(-4,1),(2,16),(2,16)],4,⟨33,-76,27,0,1669⟩⟩,
  ⟨![(-1,-2),(4,-1),(4,-1),(-4,1),(2,16),(2,16)],0,⟨5,-9,3,0,123⟩⟩,
  ⟨![(-1,-2),(4,-1),(4,8),(-4,-8),(2,16),(2,16)],3,⟨2,26,-4,0,386⟩⟩,
  ⟨![(-1,16),(2,-32),(4,-1),(4,8),(2,16),(2,16)],1,⟨0,0,1,0,12⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,-4),(-4,1),(2,16),(2,16)],0,⟨1,-1,0,0,27⟩⟩,
  ⟨![(-1,16),(-2,-4),(4,-1),(-4,-8),(2,16),(2,16)],1,⟨1,-3,1,0,42⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-2,-4),(2,16),(2,16)],4,⟨27,-10,10,0,1062⟩⟩,
  ⟨![(2,4),(2,-32),(-2,-4),(-2,32),(2,16),(2,16)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,4),(2,-32),(4,8),(4,8),(2,16),(2,16)],1,⟨7,22,-5,0,210⟩⟩]

lemma easy2929_28OK : easy2929_28.all quick = true := by decide +kernel

def easy2929_42 : List Short := [
  ⟨![(2,4),(-2,-4),(4,-1),(-4,1),(2,16),(2,16)],1,⟨26,-47,25,0,953⟩⟩,
  ⟨![(2,4),(-2,-4),(4,8),(-4,-8),(2,16),(2,16)],3,⟨0,34,-7,0,571⟩⟩,
  ⟨![(2,4),(4,-1),(4,-1),(-4,-8),(2,16),(2,16)],3,⟨1,-3,1,0,27⟩⟩,
  ⟨![(2,-32),(2,-32),(-2,32),(-2,32),(2,16),(2,16)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(2,-32),(-2,32),(4,-1),(-4,1),(2,16),(2,16)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,-32),(-2,32),(4,8),(-4,-8),(2,16),(2,16)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(-4,-8),(-4,-8),(2,16),(2,16)],0,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-2,-4),(4,8),(-4,1),(-4,1),(2,16),(2,16)],2,⟨29,-115,-16,0,2043⟩⟩,
  ⟨![(4,-1),(4,-1),(-4,1),(-4,1),(2,16),(2,16)],0,⟨24,-3,15,0,624⟩⟩,
  ⟨![(4,-1),(4,8),(-4,1),(-4,-8),(2,16),(2,16)],3,⟨23,-143,26,0,1176⟩⟩,
  ⟨![(4,8),(4,8),(-4,-8),(-4,-8),(2,16),(2,16)],4,⟨3,-4,1,0,126⟩⟩]

lemma easy2929_42OK : easy2929_42.all quick = true := by decide +kernel

def rest2929 : List (I → P) := [![(1,2),(1,2),(-1,-2),(-4,1),(2,16),(2,16)],
  ![(1,2),(2,4),(-2,-4),(-4,1),(2,16),(2,16)]]

lemma r2929 : handles (2,16) (2,16) := by
  apply combine _ _ (easy2929_0 ++ easy2929_14 ++ easy2929_28 ++ easy2929_42) rest2929
  · decide +kernel
  · simp only [List.all_append,easy2929_0OK,easy2929_14OK,easy2929_28OK,easy2929_42OK,Bool.and_true]
  · intro y hy
    simp only [rest2929,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl
    · exact fun _ _ d => (validated d w6 certify6).elim
    · exact fun _ _ d => (validated d w78 certify78).elim

/- Internal labels 5 and 7. -/
def w19 : Certificate :=
  let l12 : Line := ⟨5,![4,4,4,4,4,4],[⟨1698,6981,1117,6130,100262⟩]⟩
  let l18 : Line := ⟨23,![13,13,4,4,4,4],[⟨46,370,-129,-883,10950⟩]⟩
  let l21 : Line := ⟨8,![7,7,4,4,4,4],[⟨1976,595,2383,3064,141106⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,10],[⟨1708,2902,-2138,-12357,176136⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨3,78,-39,-500,3251⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (-2,-4) ∧ e = (4,32) then -9 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (1,2) ∧ b = (2,16) ∧ e = (1,2) then 3 else
    if a = (2,16) ∧ b = (-2,8) ∧ e = (4,-16) then 6 else 0),
    ![l12,l12,l18,l21,l29,l31]⟩

lemma certify19 : valid ![(1,2),(1,2),(-2,-4),(4,8),(2,16),(-2,8)] w19 = true := by decide +kernel

def w28 : Certificate :=
  let l12 : Line := ⟨34,![8,8,8,8,8,8],[⟨41,-15,78,479,5962⟩]⟩
  let l13 : Line := ⟨16,![8,8,8,8,8,8],[⟨175,-775,360,2661,24638⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,9,8],[⟨665,2479,673,4782,68314⟩]⟩
  let l29 : Line := ⟨0,![8,8,8,8,8,8],[⟨218,678,206,575,11542⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨165,355,130,1408,16224⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (4,8) ∧ b = (2,16) ∧ e = (2,4) then 5 else 0),
    ![l12,l13,l21,l21,l29,l31]⟩

lemma certify28 : valid ![(1,2),(1,-16),(4,8),(4,8),(2,16),(-2,8)] w28 = true := by decide +kernel

def w92 : Certificate :=
  let l13 : Line := ⟨8,![4,4,4,4,4,4],[⟨61,245,-223,-1178,11982⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨316,-361,87,897,13278⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨678,-540,479,4993,44341⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,4],[⟨249,386,311,982,14155⟩]⟩
  let l31 : Line := ⟨9,![4,4,4,4,4,4],[⟨63,-37,70,483,4158⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l13,l15,l16,l16,l29,l31]⟩

lemma certify92 : valid ![(1,-16),(-1,16),(2,4),(2,4),(2,16),(-2,8)] w92 = true := by decide +kernel

def w123 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,4,4],[⟨678,277,-114,4143,27184⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨766,-5657,2572,-1059,130172⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨797,1669,-14,1780,37040⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨775,-2643,-61,2398,45829⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨678,626,528,3953,36326⟩]⟩
  let l31 : Line := ⟨6,![4,4,4,4,4,4],[⟨1678,-1508,271,7791,63364⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l16,l21,l22,l29,l31]⟩

lemma certify123 : valid ![(-1,-2),(2,4),(4,8),(-4,1),(2,16),(-2,8)] w123 = true := by decide +kernel

def w182 : Certificate :=
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨296,-136,81,1076,10946⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨881,2202,33,4906,39400⟩]⟩
  let l22 : Line := ⟨13,![4,4,4,4,4,4],[⟨31,877,77,-1519,19741⟩]⟩
  let l23 : Line := ⟨16,![4,4,4,4,4,4],[⟨2,15,-1,-25,274⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨817,-1479,56,194,29336⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨149,-374,166,1365,12395⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l21,l22,l23,l29,l31]⟩

lemma certify182 : valid ![(-1,16),(4,8),(-4,1),(-4,-8),(2,16),(-2,8)] w182 = true := by decide +kernel

def w213 : Certificate :=
  let l16 : Line := ⟨32,![8,8,8,8,8,8],[⟨688,-1921,732,4300,68183⟩]⟩
  let l21 : Line := ⟨10,![8,8,8,8,8,8],[⟨48,-16,72,-271,5544⟩,⟨210,3062,-387,6175,59524⟩]⟩
  let l22 : Line := ⟨26,![8,8,8,8,8,8],[⟨281,-527,-216,1238,25694⟩]⟩
  let l29 : Line := ⟨10,![8,8,8,8,8,8],[⟨1783,-3899,1918,12072,181455⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨486,-2277,633,4252,62125⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l16,l21,l22,l22,l29,l31]⟩

lemma certify213 : valid ![(2,4),(4,8),(-4,1),(-4,1),(2,16),(-2,8)] w213 = true := by decide +kernel

def easy2931_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(1,2),(2,16),(-2,8)],4,⟨5,356,124,0,7297⟩⟩,
  ⟨![(1,2),(1,2),(1,2),(4,-1),(2,16),(-2,8)],3,⟨18,115,32,0,2478⟩⟩,
  ⟨![(1,2),(1,2),(4,-1),(4,-1),(2,16),(-2,8)],2,⟨8,-2,8,0,422⟩⟩,
  ⟨![(1,2),(1,-16),(-2,-4),(-2,32),(2,16),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,-2),(-1,16),(2,16),(-2,8)],5,⟨8,-12,3,0,243⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-4,1),(2,16),(-2,8)],3,⟨125,-422,-10,0,5799⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(2,4),(2,16),(-2,8)],1,⟨56,-347,107,0,4572⟩⟩,
  ⟨![(1,2),(-1,16),(2,4),(-4,-8),(2,16),(-2,8)],3,⟨72,418,18,0,5178⟩⟩,
  ⟨![(1,2),(-1,16),(-4,1),(-4,1),(2,16),(-2,8)],2,⟨6,-23,-2,0,366⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(-4,1),(2,16),(-2,8)],3,⟨79,-496,20,0,5469⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(4,8),(2,16),(-2,8)],2,⟨8,-2,7,0,416⟩⟩,
  ⟨![(1,2),(4,-1),(4,-1),(4,-1),(2,16),(-2,8)],4,⟨1,-3,1,0,66⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(4,8),(2,16),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,16),(-1,16),(2,16),(-2,8)],0,⟨33,-61,40,0,1080⟩⟩]

lemma easy2931_0OK : easy2931_0.all quick = true := by decide +kernel

def easy2931_14 : List Short := [
  ⟨![(1,-16),(-1,16),(-1,16),(-4,1),(2,16),(-2,8)],0,⟨29,-154,37,0,1190⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(4,-1),(2,16),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(4,-1),(4,8),(4,8),(2,16),(-2,8)],4,⟨7,-5,7,0,302⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(4,-1),(2,16),(-2,8)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(4,8),(2,16),(-2,8)],5,⟨35,-31,9,0,767⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(-4,-8),(2,16),(-2,8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(-2,-4),(2,16),(-2,8)],4,⟨29,-31,8,0,864⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,-32),(-2,32),(2,16),(-2,8)],2,⟨1,1,0,0,7⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,-1),(-4,1),(2,16),(-2,8)],2,⟨7,-4,6,0,301⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,8),(-4,-8),(2,16),(-2,8)],0,⟨12,-145,26,0,1908⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(4,-1),(2,16),(-2,8)],3,⟨9,-5,9,0,461⟩⟩,
  ⟨![(-1,-2),(-2,32),(-4,1),(-4,-8),(2,16),(-2,8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(4,8),(2,16),(-2,8)],2,⟨0,0,1,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(-4,-8),(2,16),(-2,8)],2,⟨6,-19,5,0,248⟩⟩]

lemma easy2931_14OK : easy2931_14.all quick = true := by decide +kernel

def easy2931_28 : List Short := [
  ⟨![(-1,16),(2,4),(-2,-4),(-4,1),(2,16),(-2,8)],0,⟨107,-191,-21,0,3495⟩⟩,
  ⟨![(-1,16),(2,4),(4,-1),(-4,-8),(2,16),(-2,8)],3,⟨1,-26,6,0,276⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(-4,1),(2,16),(-2,8)],1,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(4,-1),(-4,1),(-4,1),(2,16),(-2,8)],2,⟨20,-157,-13,0,2412⟩⟩,
  ⟨![(2,4),(2,4),(2,4),(-2,-4),(2,16),(-2,8)],4,⟨116,65,66,0,4136⟩⟩,
  ⟨![(2,4),(2,4),(2,-32),(-2,32),(2,16),(-2,8)],2,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,4),(2,4),(4,-1),(-4,1),(2,16),(-2,8)],2,⟨32,-41,33,0,1580⟩⟩,
  ⟨![(2,4),(2,4),(4,8),(-4,-8),(2,16),(-2,8)],3,⟨15,-157,25,0,1413⟩⟩,
  ⟨![(2,4),(-2,32),(-4,-8),(-4,-8),(2,16),(-2,8)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,-4),(-2,32),(2,16),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,-4),(4,8),(4,8),(2,16),(-2,8)],4,⟨33,5,29,0,1231⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(4,8),(2,16),(-2,8)],4,⟨1,-3,1,0,66⟩⟩,
  ⟨![(-2,32),(-4,1),(-4,1),(-4,-8),(2,16),(-2,8)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(4,-1),(4,-1),(4,-1),(4,-1),(2,16),(-2,8)],4,⟨0,0,1,0,36⟩⟩]

lemma easy2931_28OK : easy2931_28.all quick = true := by decide +kernel

def rest2931 : List (I → P) := [![(1,2),(1,2),(-2,-4),(4,8),(2,16),(-2,8)],
  ![(1,2),(1,-16),(4,8),(4,8),(2,16),(-2,8)],
  ![(1,-16),(-1,16),(2,4),(2,4),(2,16),(-2,8)],
  ![(-1,-2),(2,4),(4,8),(-4,1),(2,16),(-2,8)],
  ![(-1,16),(4,8),(-4,1),(-4,-8),(2,16),(-2,8)],
  ![(2,4),(4,8),(-4,1),(-4,1),(2,16),(-2,8)]]

lemma r2931 : handles (2,16) (-2,8) := by
  apply combine _ _ (easy2931_0 ++ easy2931_14 ++ easy2931_28) rest2931
  · decide +kernel
  · simp only [List.all_append,easy2931_0OK,easy2931_14OK,easy2931_28OK,Bool.and_true]
  · intro y hy
    simp only [rest2931,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w19 certify19).elim
    · exact fun _ _ d => (validated d w28 certify28).elim
    · exact fun _ _ d => (validated d w92 certify92).elim
    · exact fun _ _ d => (validated d w123 certify123).elim
    · exact fun _ _ d => (validated d w182 certify182).elim
    · exact fun _ _ d => (validated d w213 certify213).elim

/- Internal labels 5 and 8. -/
def w0 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨2374,-1033,-2344,12974,169862⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,4],[⟨955,459,-232,3946,28414⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨308,393,136,1585,9368⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l12,l12,l12,l29,l32]⟩

lemma certify0 : valid ![(1,2),(1,2),(1,2),(1,2),(2,16),(4,2)] w0 = true := by decide +kernel

def w20 : Certificate :=
  let l12 : Line := ⟨28,![8,8,8,8,8,8],[⟨51,-419,-662,-4835,51801⟩]⟩
  let l18 : Line := ⟨34,![8,8,8,8,8,8],[⟨14,137,-54,-395,5128⟩]⟩
  let l21 : Line := ⟨10,![8,8,8,8,8,8],[⟨330,934,383,2611,35796⟩,⟨52,5287,1367,8470,122028⟩,⟨1072,3341,931,7845,104900⟩]⟩
  let l29 : Line := ⟨-2,![8,8,8,8,8,8],[⟨1379,3090,2018,5615,103846⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨88,691,203,1562,18752⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (-1,4) then 1 else
    if a = (1,2) ∧ b = (2,16) ∧ e = (1,-16) then -1 else 0),
    ![l12,l12,l18,l21,l29,l32]⟩

lemma certify20 : valid ![(1,2),(1,2),(-2,-4),(4,8),(2,16),(4,2)] w20 = true := by decide +kernel

def w29 : Certificate :=
  let l12 : Line := ⟨5,![4,4,4,4,4,4],[⟨1819,6329,-2174,-11290,152155⟩]⟩
  let l14 : Line := ⟨4,![4,4,4,4,4,4],[⟨2158,-2984,1220,4247,64508⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨902,604,47,2399,27738⟩]⟩
  let l29 : Line := ⟨5,![4,4,4,4,4,4],[⟨5,-5,4,25,292⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨319,-45,97,866,9329⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l14,l14,l15,l29,l32]⟩

lemma certify29 : valid ![(1,2),(-1,-2),(-1,-2),(-1,16),(2,16),(4,2)] w29 = true := by decide +kernel

def w34 : Certificate :=
  let l12 : Line := ⟨4,![8,8,8,8,8,8],[⟨46,-256,60,37,3062⟩,⟨19,252,-360,-798,17535⟩,⟨207,-526,-368,1983,38253⟩]⟩
  let l14 : Line := ⟨26,![8,8,8,8,8,8],[⟨689,-334,432,4140,47328⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨960,-2189,187,864,48066⟩]⟩
  let l22 : Line := ⟨32,![8,8,8,8,8,8],[⟨14,191,21,-497,7108⟩]⟩
  let l29 : Line := ⟨16,![8,8,8,8,8,8],[⟨279,427,316,1228,19808⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨392,-1688,-77,-4362,40755⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l14,l15,l22,l29,l32]⟩

lemma certify34 : valid ![(1,2),(-1,-2),(-1,16),(-4,1),(2,16),(4,2)] w34 = true := by decide +kernel

def w35 : Certificate :=
  let l12 : Line := ⟨5,![4,4,4,4,4,4],[⟨2523,-430,1446,8136,93186⟩]⟩
  let l14 : Line := ⟨10,![4,4,4,4,5,4],[⟨507,-1108,688,4113,34094⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨1404,680,2477,12971,133571⟩]⟩
  let l29 : Line := ⟨2,![7,4,4,4,4,4],[⟨714,925,1788,6020,78149⟩]⟩
  let l32 : Line := ⟨18,![4,4,4,4,4,4],[⟨3,3,-2,-3,81⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,-2) ∧ e = (1,8) then -3 else
    if a = (1,2) ∧ b = (2,16) ∧ e = (4,-1) then -3 else
    if a = (-1,-2) ∧ b = (2,16) ∧ e = (2,4) then 3 else 0),
    ![l12,l14,l16,l16,l29,l32]⟩

lemma certify35 : valid ![(1,2),(-1,-2),(2,4),(2,4),(2,16),(4,2)] w35 = true := by decide +kernel

def w64 : Certificate :=
  let l12 : Line := ⟨34,![8,8,8,16,8,8],[⟨1787,641,1470,7772,121408⟩]⟩
  let l15 : Line := ⟨26,![8,8,8,11,11,8],[⟨1901,-524,978,8416,118448⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨807,1445,936,2853,59835⟩]⟩
  let l23 : Line := ⟨19,![8,8,8,8,8,8],[⟨984,-2277,115,3839,47764⟩]⟩
  let l29 : Line := ⟨0,![8,8,8,8,8,8],[⟨2441,-3135,2300,6385,159392⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨91,171,44,440,5536⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (-4,-8) ∧ e = (4,-4) then 8 else
    if a = (1,2) ∧ b = (2,16) ∧ e = (2,4) then 1 else
    if a = (-1,16) ∧ b = (-4,-8) ∧ e = (2,1) then 7 else
    if a = (-1,16) ∧ b = (2,16) ∧ e = (1,2) then 9 else 0),
    ![l12,l15,l16,l23,l29,l32]⟩

lemma certify64 : valid ![(1,2),(-1,16),(2,4),(-4,-8),(2,16),(4,2)] w64 = true := by decide +kernel

def w77 : Certificate :=
  let l12 : Line := ⟨22,![8,10,10,8,14,8],[⟨1874,-5084,-1194,12849,219570⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨2288,-1326,323,6985,99248⟩]⟩
  let l22 : Line := ⟨-4,![8,8,8,8,8,8],[⟨1646,-3452,-1689,553,122895⟩]⟩
  let l29 : Line := ⟨16,![8,8,8,10,8,8],[⟨2559,-348,1360,6650,121672⟩]⟩
  let l32 : Line := ⟨36,![8,8,8,8,8,8],[⟨84,-1,23,319,3629⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (2,4) ∧ e = (4,-4) then 2 else
    if a = (1,2) ∧ b = (2,16) ∧ e = (1,2) then 12 else
    if a = (2,4) ∧ b = (-4,1) ∧ e = (1,-1) then 6 else
    if a = (2,4) ∧ b = (2,16) ∧ e = (1,-16) then -2 else
    if a = (-4,1) ∧ b = (2,16) ∧ e = (-1,-2) then -12 else 0),
    ![l12,l16,l16,l22,l29,l32]⟩

lemma certify77 : valid ![(1,2),(2,4),(2,4),(-4,1),(2,16),(4,2)] w77 = true := by decide +kernel

def w91 : Certificate :=
  let l13 : Line := ⟨11,![4,4,4,4,4,4],[⟨179,714,-162,-1461,15180⟩]⟩
  let l15 : Line := ⟨4,![4,4,4,4,4,4],[⟨398,-6705,661,9431,140402⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨186,81,218,-1580,15890⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,4],[⟨893,-1970,321,2357,49562⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨341,751,-561,-4660,33658⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l13,l15,l15,l22,l29,l32]⟩

lemma certify91 : valid ![(1,-16),(-1,16),(-1,16),(-4,1),(2,16),(4,2)] w91 = true := by decide +kernel

def w93 : Certificate :=
  let l13 : Line := ⟨11,![4,4,4,4,4,4],[⟨733,451,-928,-3091,39117⟩]⟩
  let l15 : Line := ⟨7,![4,4,5,5,4,4],[⟨932,983,556,3677,39035⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨1228,-7471,1886,11153,164264⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨40,-140,773,4252,38779⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨294,7,185,1089,11769⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,-8) then 3 else 0),
    ![l13,l15,l16,l16,l29,l32]⟩

lemma certify93 : valid ![(1,-16),(-1,16),(2,4),(2,4),(2,16),(4,2)] w93 = true := by decide +kernel

def w98 : Certificate :=
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨905,375,500,2888,25787⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨904,1865,936,3782,51440⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨58,59,20,356,2596⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,4],[⟨73,108,43,233,2804⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨115,-503,-119,-1519,9241⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l14,l16,l21,l29,l32]⟩

lemma certify98 : valid ![(-1,-2),(-1,-2),(2,4),(4,8),(2,16),(4,2)] w98 = true := by decide +kernel

def w107 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,4,4],[⟨688,-1608,453,3000,30465⟩]⟩
  let l15 : Line := ⟨1,![4,4,4,4,4,4],[⟨1373,-979,966,-10136,75117⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨15,-1970,-1343,-12282,72778⟩]⟩
  let l18 : Line := ⟨14,![4,4,4,4,4,4],[⟨173,-757,288,1582,16878⟩]⟩
  let l29 : Line := ⟨-4,![4,4,4,4,4,4],[⟨761,4738,1179,4829,60337⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨230,28,68,1335,9528⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l16,l18,l29,l32]⟩

lemma certify107 : valid ![(-1,-2),(-1,16),(2,4),(-2,-4),(2,16),(4,2)] w107 = true := by decide +kernel

def w124 : Certificate :=
  let l14 : Line := ⟨25,![8,8,8,8,8,8],[⟨870,-2957,658,4681,74220⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,10],[⟨874,7749,237,-12494,194362⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨2472,-3132,2286,5783,136534⟩]⟩
  let l22 : Line := ⟨32,![8,8,8,8,8,8],[⟨382,222,139,-2516,27484⟩]⟩
  let l29 : Line := ⟨4,![8,8,8,8,8,8],[⟨2180,5984,2093,12378,163743⟩]⟩
  let l32 : Line := ⟨28,![8,8,8,8,8,8],[⟨235,257,186,1265,16200⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (2,1) then -1 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then 2 else
    if a = (2,16) ∧ b = (4,2) ∧ e = (-1,1) then -6 else 0),
    ![l14,l16,l21,l22,l29,l32]⟩

lemma certify124 : valid ![(-1,-2),(2,4),(4,8),(-4,1),(2,16),(4,2)] w124 = true := by decide +kernel

def w160 : Certificate :=
  let l15 : Line := ⟨8,![8,8,8,8,8,8],[⟨2403,4575,-347,10550,117118⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨1873,-4716,887,9494,155020⟩]⟩
  let l18 : Line := ⟨34,![8,8,8,8,8,8],[⟨277,-523,65,1063,16012⟩]⟩
  let l22 : Line := ⟨32,![8,8,8,8,8,8],[⟨28,-591,-75,1391,21004⟩]⟩
  let l29 : Line := ⟨16,![8,8,8,8,8,8],[⟨743,1064,940,3598,59888⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨380,822,-589,4468,61745⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l16,l18,l22,l29,l32]⟩

lemma certify160 : valid ![(-1,16),(2,4),(-2,-4),(-4,1),(2,16),(4,2)] w160 = true := by decide +kernel

def w176 : Certificate :=
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨11,-1810,-632,-4655,54095⟩]⟩
  let l20 : Line := ⟨16,![8,8,8,8,8,8],[⟨154,-4,116,701,10360⟩]⟩
  let l22 : Line := ⟨32,![8,8,8,8,8,8],[⟨11,-228,-20,493,7433⟩]⟩
  let l29 : Line := ⟨16,![8,8,8,8,8,8],[⟨195,-328,215,824,16738⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨220,176,172,1005,14292⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l20,l22,l22,l29,l32]⟩

lemma certify176 : valid ![(-1,16),(4,-1),(-4,1),(-4,1),(2,16),(4,2)] w176 = true := by decide +kernel

def w183 : Certificate :=
  let l15 : Line := ⟨10,![4,4,4,4,4,4],[⟨987,-1227,79,2897,39578⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨1451,-599,-1479,12435,134314⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨5,0,0,17,128⟩]⟩
  let l23 : Line := ⟨16,![4,4,4,4,4,4],[⟨72,166,-31,-323,3485⟩]⟩
  let l29 : Line := ⟨-1,![4,4,4,4,4,4],[⟨2213,6597,1270,12772,106816⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨168,257,36,1598,9868⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l21,l22,l23,l29,l32]⟩

lemma certify183 : valid ![(-1,16),(4,8),(-4,1),(-4,-8),(2,16),(4,2)] w183 = true := by decide +kernel

def w187 : Certificate :=
  let l16 : Line := ⟨20,![8,8,8,8,8,8],[⟨1000,-412,375,3063,47865⟩]⟩
  let l18 : Line := ⟨4,![8,8,8,8,8,8],[⟨1788,-6955,2448,8373,144080⟩]⟩
  let l29 : Line := ⟨4,![8,8,8,8,8,8],[⟨935,-229,583,1134,36720⟩]⟩
  let l32 : Line := ⟨36,![8,8,8,8,8,8],[⟨10,-51,0,-107,976⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l16,l16,l16,l18,l29,l32]⟩

lemma certify187 : valid ![(2,4),(2,4),(2,4),(-2,-4),(2,16),(4,2)] w187 = true := by decide +kernel

def w195 : Certificate :=
  let l16 : Line := ⟨10,![4,4,4,7,4,4],[⟨1966,6345,2013,7051,140639⟩]⟩
  let l20 : Line := ⟨8,![4,4,4,4,4,4],[⟨87,192,35,499,3775⟩]⟩
  let l22 : Line := ⟨13,![4,4,4,4,5,7],[⟨934,-1658,-336,3761,49838⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨538,284,899,3239,42833⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,7,4,4],[⟨152,96,148,995,7522⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (2,4) ∧ b = (-4,1) ∧ e = (4,-4) then 3 else
    if a = (-4,1) ∧ b = (2,16) ∧ e = (2,4) then 3 else
    if a = (-4,1) ∧ b = (4,2) ∧ e = (4,-1) then -3 else
    if a = (-4,1) ∧ b = (4,2) ∧ e = (4,8) then 3 else 0),
    ![l16,l16,l20,l22,l29,l32]⟩

lemma certify195 : valid ![(2,4),(2,4),(4,-1),(-4,1),(2,16),(4,2)] w195 = true := by decide +kernel

def w203 : Certificate :=
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨1575,901,634,-8422,71502⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨68,806,-15,1522,9948⟩]⟩
  let l23 : Line := ⟨7,![4,4,4,4,4,4],[⟨861,-2203,-833,2477,43663⟩]⟩
  let l29 : Line := ⟨5,![4,4,4,4,4,4],[⟨159,38,166,934,10012⟩]⟩
  let l32 : Line := ⟨18,![4,4,4,4,4,4],[⟨0,3,-5,6,255⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l16,l16,l21,l23,l29,l32]⟩

lemma certify203 : valid ![(2,4),(2,4),(4,8),(-4,-8),(2,16),(4,2)] w203 = true := by decide +kernel

def w214 : Certificate :=
  let l16 : Line := ⟨16,![4,4,4,4,4,4],[⟨557,-1784,-127,4945,47872⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨1860,3847,-2008,8775,112312⟩]⟩
  let l22 : Line := ⟨10,![4,4,4,4,4,4],[⟨948,-1655,-666,3018,61153⟩]⟩
  let l29 : Line := ⟨8,![4,4,4,4,4,4],[⟨792,-40,249,3734,31283⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨603,-1019,-426,-1710,24847⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l16,l21,l22,l22,l29,l32]⟩

lemma certify214 : valid ![(2,4),(4,8),(-4,1),(-4,1),(2,16),(4,2)] w214 = true := by decide +kernel

def w215 : Certificate :=
  let l18 : Line := ⟨17,![8,8,8,8,21,17],[⟨2564,2386,-1997,-9158,185995⟩]⟩
  let l21 : Line := ⟨12,![13,13,8,8,8,8],[⟨45,226,12,222,3475⟩,⟨371,-4267,-443,-6237,95916⟩,⟨2025,5144,1341,940,112453⟩,⟨2878,-6946,-3306,2551,253216⟩]⟩
  let l29 : Line := ⟨-58,![8,8,8,8,8,8],[⟨2405,6350,872,-7843,167022⟩]⟩
  let l32 : Line := ⟨18,![8,8,8,8,8,8],[⟨98,177,31,299,4648⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (1,8) then 2 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (2,1) then -9 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (-2,-4) ∧ b = (2,16) ∧ e = (4,8) then 13 else
    if a = (-2,-4) ∧ b = (4,2) ∧ e = (4,8) then 9 else
    if a = (4,8) ∧ b = (2,16) ∧ e = (-4,1) then 15 else 0),
    ![l18,l18,l21,l21,l29,l32]⟩

lemma certify215 : valid ![(-2,-4),(-2,-4),(4,8),(4,8),(2,16),(4,2)] w215 = true := by decide +kernel

def easy2932_0 : List Short := [
  ⟨![(1,2),(1,2),(1,2),(4,-1),(2,16),(4,2)],4,⟨8,-41,-33,0,1902⟩⟩,
  ⟨![(1,2),(1,2),(4,-1),(4,-1),(2,16),(4,2)],4,⟨9,-7,7,0,328⟩⟩,
  ⟨![(1,2),(1,-16),(-2,-4),(-2,32),(2,16),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(4,8),(4,8),(2,16),(4,2)],4,⟨27,43,33,0,1821⟩⟩,
  ⟨![(1,2),(-1,16),(-4,1),(-4,1),(2,16),(4,2)],0,⟨19,-236,-65,0,5619⟩⟩,
  ⟨![(1,2),(-2,-4),(4,-1),(4,8),(2,16),(4,2)],4,⟨64,-22,38,0,1964⟩⟩,
  ⟨![(1,2),(4,-1),(4,-1),(4,-1),(2,16),(4,2)],1,⟨0,0,1,0,57⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(4,8),(2,16),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-1,16),(-1,16),(2,16),(4,2)],4,⟨55,415,-94,0,6928⟩⟩,
  ⟨![(1,-16),(-2,-4),(-2,32),(4,-1),(2,16),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(4,-1),(4,8),(4,8),(2,16),(4,2)],4,⟨3,21,7,0,537⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(4,-1),(2,16),(4,2)],3,⟨9,-1,7,0,367⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(-4,-8),(2,16),(4,2)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,-32),(-2,32),(2,16),(4,2)],2,⟨1,3,-1,0,60⟩⟩]

lemma easy2932_0OK : easy2932_0.all quick = true := by decide +kernel

def easy2932_14 : List Short := [
  ⟨![(-1,-2),(-1,16),(4,-1),(-4,1),(2,16),(4,2)],2,⟨32,-34,36,0,1786⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,8),(-4,-8),(2,16),(4,2)],4,⟨65,146,104,0,6277⟩⟩,
  ⟨![(-1,-2),(2,4),(2,4),(4,-1),(2,16),(4,2)],3,⟨7,1,2,0,144⟩⟩,
  ⟨![(-1,-2),(-2,32),(-4,1),(-4,-8),(2,16),(4,2)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(4,8),(2,16),(4,2)],2,⟨1,3,-1,0,30⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(-4,-8),(2,16),(4,2)],3,⟨24,-98,35,0,1449⟩⟩,
  ⟨![(-1,16),(2,4),(4,-1),(-4,-8),(2,16),(4,2)],4,⟨25,-344,-77,0,7437⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(-4,1),(2,16),(4,2)],1,⟨7,22,-5,0,364⟩⟩,
  ⟨![(2,4),(2,4),(2,-32),(-2,32),(2,16),(4,2)],2,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,4),(-2,32),(-4,-8),(-4,-8),(2,16),(4,2)],2,⟨7,22,-5,0,349⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,-4),(-2,32),(2,16),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(4,-1),(4,-1),(4,8),(2,16),(4,2)],4,⟨9,-10,6,0,325⟩⟩,
  ⟨![(-2,32),(-4,1),(-4,1),(-4,-8),(2,16),(4,2)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(4,-1),(4,-1),(4,-1),(4,-1),(2,16),(4,2)],4,⟨0,0,1,0,36⟩⟩]

lemma easy2932_14OK : easy2932_14.all quick = true := by decide +kernel

def rest2932 : List (I → P) := [![(1,2),(1,2),(1,2),(1,2),(2,16),(4,2)],
  ![(1,2),(1,2),(-2,-4),(4,8),(2,16),(4,2)],
  ![(1,2),(-1,-2),(-1,-2),(-1,16),(2,16),(4,2)],
  ![(1,2),(-1,-2),(-1,16),(-4,1),(2,16),(4,2)],
  ![(1,2),(-1,-2),(2,4),(2,4),(2,16),(4,2)],
  ![(1,2),(-1,16),(2,4),(-4,-8),(2,16),(4,2)],
  ![(1,2),(2,4),(2,4),(-4,1),(2,16),(4,2)],
  ![(1,-16),(-1,16),(-1,16),(-4,1),(2,16),(4,2)],
  ![(1,-16),(-1,16),(2,4),(2,4),(2,16),(4,2)],
  ![(-1,-2),(-1,-2),(2,4),(4,8),(2,16),(4,2)],
  ![(-1,-2),(-1,16),(2,4),(-2,-4),(2,16),(4,2)],
  ![(-1,-2),(2,4),(4,8),(-4,1),(2,16),(4,2)],
  ![(-1,16),(2,4),(-2,-4),(-4,1),(2,16),(4,2)],
  ![(-1,16),(4,-1),(-4,1),(-4,1),(2,16),(4,2)],
  ![(-1,16),(4,8),(-4,1),(-4,-8),(2,16),(4,2)],
  ![(2,4),(2,4),(2,4),(-2,-4),(2,16),(4,2)],
  ![(2,4),(2,4),(4,-1),(-4,1),(2,16),(4,2)],
  ![(2,4),(2,4),(4,8),(-4,-8),(2,16),(4,2)],
  ![(2,4),(4,8),(-4,1),(-4,1),(2,16),(4,2)],
  ![(-2,-4),(-2,-4),(4,8),(4,8),(2,16),(4,2)]]

lemma r2932 : handles (2,16) (4,2) := by
  apply combine _ _ (easy2932_0 ++ easy2932_14) rest2932
  · decide +kernel
  · simp only [List.all_append,easy2932_0OK,easy2932_14OK,Bool.and_true]
  · intro y hy
    simp only [rest2932,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w0 certify0).elim
    · exact fun _ _ d => (validated d w20 certify20).elim
    · exact fun _ _ d => (validated d w29 certify29).elim
    · exact fun _ _ d => (validated d w34 certify34).elim
    · exact fun _ _ d => (validated d w35 certify35).elim
    · exact fun _ _ d => (validated d w64 certify64).elim
    · exact fun _ _ d => (validated d w77 certify77).elim
    · exact fun _ _ d => (validated d w91 certify91).elim
    · exact fun _ _ d => (validated d w93 certify93).elim
    · exact fun _ _ d => (validated d w98 certify98).elim
    · exact fun _ _ d => (validated d w107 certify107).elim
    · exact fun _ _ d => (validated d w124 certify124).elim
    · exact fun _ _ d => (validated d w160 certify160).elim
    · exact fun _ _ d => (validated d w176 certify176).elim
    · exact fun _ _ d => (validated d w183 certify183).elim
    · exact fun _ _ d => (validated d w187 certify187).elim
    · exact fun _ _ d => (validated d w195 certify195).elim
    · exact fun _ _ d => (validated d w203 certify203).elim
    · exact fun _ _ d => (validated d w214 certify214).elim
    · exact fun _ _ d => (validated d w215 certify215).elim

/- Internal labels 5 and 10. -/
def w15 : Certificate :=
  let l12 : Line := ⟨22,![8,8,8,8,9,8],[⟨199,395,9,1497,14858⟩]⟩
  let l16 : Line := ⟨18,![8,8,8,8,8,8],[⟨2463,1515,-530,8410,106169⟩]⟩
  let l29 : Line := ⟨14,![8,8,8,8,8,8],[⟨0,-147,-63,-398,3961⟩]⟩
  let l34 : Line := ⟨34,![8,8,8,8,8,8],[⟨8,755,-193,-1425,17763⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (2,16) ∧ e = (1,2) then 7 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (2,4) then -2 else 0),
    ![l12,l12,l16,l16,l29,l34]⟩

lemma certify15 : valid ![(1,2),(1,2),(2,4),(2,4),(2,16),(-4,4)] w15 = true := by decide +kernel

def w37 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨2551,3434,-1933,9193,127749⟩]⟩
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨250,-492,193,1598,14144⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨205,-5905,189,8935,109060⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨312,-666,185,1343,16109⟩]⟩
  let l29 : Line := ⟨5,![4,4,4,4,4,4],[⟨112,-73,93,588,6426⟩]⟩
  let l34 : Line := ⟨20,![4,4,4,4,4,4],[⟨0,0,0,0,0⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l14,l16,l21,l29,l34]⟩

lemma certify37 : valid ![(1,2),(-1,-2),(2,4),(4,8),(2,16),(-4,4)] w37 = true := by decide +kernel

def w94 : Certificate :=
  let l13 : Line := ⟨5,![4,4,4,4,4,4],[⟨928,-2792,579,1431,23386⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨855,-2253,775,4675,69946⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨36,12,-8,-371,1822⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨834,-2234,661,4994,56733⟩]⟩
  let l29 : Line := ⟨5,![4,4,4,4,4,4],[⟨162,297,296,1242,14013⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨52,-162,57,390,3960⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l13,l15,l16,l21,l29,l34]⟩

lemma certify94 : valid ![(1,-16),(-1,16),(2,4),(4,8),(2,16),(-4,4)] w94 = true := by decide +kernel

def w127 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,4,4],[⟨66,-809,189,1071,13420⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨163,7083,953,884,105748⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨273,-499,-251,1318,22893⟩]⟩
  let l29 : Line := ⟨-4,![4,4,4,4,4,4],[⟨2488,-3496,515,-256,82144⟩]⟩
  let l34 : Line := ⟨20,![4,4,4,4,4,4],[⟨0,0,0,0,0⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l21,l21,l22,l29,l34]⟩

lemma certify127 : valid ![(-1,-2),(4,8),(4,8),(-4,1),(2,16),(-4,4)] w127 = true := by decide +kernel

def w234 : Certificate :=
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨2215,-1083,-342,2876,69416⟩]⟩
  let l22 : Line := ⟨10,![4,4,4,4,4,4],[⟨153,-947,-223,1537,25999⟩]⟩
  let l29 : Line := ⟨2,![4,4,4,4,4,4],[⟨2573,-3070,740,3630,77796⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨233,-545,8,1044,11332⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l21,l21,l22,l22,l29,l34]⟩

lemma certify234 : valid ![(4,8),(4,8),(-4,1),(-4,1),(2,16),(-4,4)] w234 = true := by decide +kernel

def easy2934_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,-2),(-1,16),(2,16),(-4,4)],2,⟨42,-484,69,0,6132⟩⟩,
  ⟨![(1,2),(1,2),(-1,16),(-4,1),(2,16),(-4,4)],3,⟨2,-21,-7,0,510⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-1,16),(2,16),(-4,4)],5,⟨30,160,-1,0,1887⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(4,-1),(2,16),(-4,4)],3,⟨7,-12,6,0,300⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(-4,-8),(2,16),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-1,16),(2,4),(-2,-4),(2,16),(-4,4)],3,⟨39,-116,18,0,1396⟩⟩,
  ⟨![(1,2),(-1,16),(2,-32),(-2,32),(2,16),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(-4,1),(2,16),(-4,4)],2,⟨39,140,37,0,3117⟩⟩,
  ⟨![(1,2),(-1,16),(4,8),(-4,-8),(2,16),(-4,4)],1,⟨19,-374,-42,0,6057⟩⟩,
  ⟨![(1,2),(2,4),(2,4),(4,-1),(2,16),(-4,4)],3,⟨88,242,76,0,5832⟩⟩,
  ⟨![(1,2),(2,4),(4,8),(-4,1),(2,16),(-4,4)],3,⟨58,-365,-27,0,5526⟩⟩,
  ⟨![(1,2),(-2,32),(-4,1),(-4,-8),(2,16),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,-16),(-1,-2),(2,4),(-2,32),(2,16),(-4,4)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(4,-1),(2,16),(-4,4)],3,⟨3,-5,6,0,293⟩⟩]

lemma easy2934_0OK : easy2934_0.all quick = true := by decide +kernel

def easy2934_14 : List Short := [
  ⟨![(1,-16),(-1,16),(-2,32),(-4,-8),(2,16),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(-4,1),(2,16),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,-4),(-2,32),(2,16),(-4,4)],3,⟨1,-1,0,0,36⟩⟩,
  ⟨![(-1,-2),(-1,-2),(4,8),(4,8),(2,16),(-4,4)],4,⟨22,-40,18,0,954⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(4,8),(2,16),(-4,4)],2,⟨5,-34,9,0,410⟩⟩,
  ⟨![(-1,-2),(-1,16),(4,-1),(4,-1),(2,16),(-4,4)],2,⟨0,0,1,0,48⟩⟩,
  ⟨![(-1,-2),(2,4),(4,-1),(4,8),(2,16),(-4,4)],2,⟨8,-4,9,0,532⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(-4,1),(2,16),(-4,4)],2,⟨1,-1,0,0,36⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(-4,-8),(2,16),(-4,4)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(-2,-4),(2,16),(-4,4)],2,⟨4,-26,5,0,292⟩⟩,
  ⟨![(-1,16),(2,4),(-2,-4),(4,-1),(2,16),(-4,4)],3,⟨2,-17,9,0,449⟩⟩,
  ⟨![(-1,16),(2,-32),(-2,32),(4,-1),(2,16),(-4,4)],1,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-2,-4),(4,8),(-4,1),(2,16),(-4,4)],4,⟨35,-2,65,0,2816⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(-4,1),(2,16),(-4,4)],1,⟨8,0,5,0,240⟩⟩]

lemma easy2934_14OK : easy2934_14.all quick = true := by decide +kernel

def easy2934_28 : List Short := [
  ⟨![(-1,16),(4,-1),(4,8),(-4,-8),(2,16),(-4,4)],5,⟨8,-32,9,0,540⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(4,8),(2,16),(-4,4)],4,⟨35,-266,90,0,4941⟩⟩,
  ⟨![(2,4),(2,4),(4,-1),(4,-1),(2,16),(-4,4)],4,⟨5,-14,9,0,423⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(4,8),(2,16),(-4,4)],1,⟨1,0,0,0,0⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(-4,-8),(2,16),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(2,4),(4,-1),(4,8),(-4,1),(2,16),(-4,4)],1,⟨18,-69,23,0,1242⟩⟩,
  ⟨![(2,4),(4,8),(4,8),(-4,-8),(2,16),(-4,4)],3,⟨28,-137,-1,0,987⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(-4,-8),(2,16),(-4,4)],0,⟨0,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(-4,1),(-4,1),(2,16),(-4,4)],1,⟨1,-1,0,0,36⟩⟩,
  ⟨![(-2,32),(4,-1),(-4,1),(-4,-8),(2,16),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(-4,-8),(-4,-8),(2,16),(-4,4)],0,⟨1,0,0,0,33⟩⟩]

lemma easy2934_28OK : easy2934_28.all quick = true := by decide +kernel

def rest2934 : List (I → P) := [![(1,2),(1,2),(2,4),(2,4),(2,16),(-4,4)],
  ![(1,2),(-1,-2),(2,4),(4,8),(2,16),(-4,4)],
  ![(1,-16),(-1,16),(2,4),(4,8),(2,16),(-4,4)],
  ![(-1,-2),(4,8),(4,8),(-4,1),(2,16),(-4,4)],
  ![(4,8),(4,8),(-4,1),(-4,1),(2,16),(-4,4)]]

lemma r2934 : handles (2,16) (-4,4) := by
  apply combine _ _ (easy2934_0 ++ easy2934_14 ++ easy2934_28) rest2934
  · decide +kernel
  · simp only [List.all_append,easy2934_0OK,easy2934_14OK,easy2934_28OK,Bool.and_true]
  · intro y hy
    simp only [rest2934,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w15 certify15).elim
    · exact fun _ _ d => (validated d w37 certify37).elim
    · exact fun _ _ d => (validated d w94 certify94).elim
    · exact fun _ _ d => (validated d w127 certify127).elim
    · exact fun _ _ d => (validated d w234 certify234).elim

/- Internal labels 6 and 6. -/
def easy3030_0 : List Short := [
  ⟨![(1,2),(1,2),(2,4),(-2,32),(-2,-1),(-2,-1)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,8),(-2,-1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,-4),(-2,32),(-2,-1),(-2,-1)],2,⟨1,-3,1,0,72⟩⟩,
  ⟨![(1,2),(-1,16),(4,8),(4,8),(-2,-1),(-2,-1)],4,⟨1,-3,1,0,39⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,-1),(-2,-1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,1),(-2,-1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(-2,32),(-2,-1),(-2,-1)],1,⟨0,0,1,0,39⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,8),(-2,-1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,1),(-2,-1),(-2,-1)],0,⟨1,-3,1,0,54⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(-1,16),(-2,-1),(-2,-1)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,8),(-2,-1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-4,1),(-2,-1),(-2,-1)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(2,4),(-2,-1),(-2,-1)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,-1),(-2,-1),(-2,-1)],1,⟨0,0,1,0,51⟩⟩]

lemma easy3030_0OK : easy3030_0.all quick = true := by decide +kernel

def easy3030_14 : List Short := [
  ⟨![(-1,16),(4,-1),(4,8),(4,8),(-2,-1),(-2,-1)],4,⟨0,0,1,0,57⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(4,8),(-2,-1),(-2,-1)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,-1),(-2,-1),(-2,-1)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,8),(4,8),(4,8),(-2,-1),(-2,-1)],4,⟨1,-3,1,0,39⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,8),(-2,-1),(-2,-1)],0,⟨0,1,0,0,10⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,-8),(-2,-1),(-2,-1)],0,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,1),(-2,-1),(-2,-1)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(-4,-8),(-2,-1),(-2,-1)],0,⟨1,0,0,0,33⟩⟩]

lemma easy3030_14OK : easy3030_14.all quick = true := by decide +kernel

def rest3030 : List (I → P) := []

lemma r3030 : handles (-2,-1) (-2,-1) := by
  apply combine _ _ (easy3030_0 ++ easy3030_14) rest3030
  · decide +kernel
  · simp only [List.all_append,easy3030_0OK,easy3030_14OK,Bool.and_true]
  · simp [rest3030]

/- Internal labels 6 and 8. -/
def easy3032_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,-2),(-2,32),(-2,-1),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,2),(-1,16),(4,8),(-2,-1),(4,2)],4,⟨18,208,-108,0,5160⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(-4,1),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-1,16),(-2,32),(-2,-1),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,-1),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(4,8),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(1,2),(2,4),(-2,-4),(-2,32),(-2,-1),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(4,8),(4,8),(-2,-1),(4,2)],4,⟨126,-322,118,0,4948⟩⟩,
  ⟨![(1,2),(2,-32),(-2,32),(-2,32),(-2,-1),(4,2)],1,⟨0,1,0,0,12⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(-4,1),(-2,-1),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,-8),(-2,-1),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,-1),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(4,8),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,-8),(-2,-1),(4,2)],3,⟨1,-3,1,0,51⟩⟩]

lemma easy3032_0OK : easy3032_0.all quick = true := by decide +kernel

def easy3032_14 : List Short := [
  ⟨![(-1,-2),(-1,16),(-1,16),(2,4),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(4,8),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,-1),(-2,-1),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(4,8),(4,8),(4,8),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-4,-8),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-4,1),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(2,4),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,-4),(-2,32),(-2,-1),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-2,-4),(4,8),(4,8),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(4,8),(-2,-1),(4,2)],4,⟨0,0,1,0,57⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(4,-1),(-2,-1),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,-1),(4,8),(4,8),(-2,-1),(4,2)],4,⟨1,-3,1,0,42⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,-1),(-2,-1),(4,2)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(-4,1),(-2,-1),(4,2)],1,⟨1,0,0,0,33⟩⟩]

lemma easy3032_14OK : easy3032_14.all quick = true := by decide +kernel

def easy3032_28 : List Short := [
  ⟨![(-2,32),(4,-1),(4,-1),(-4,1),(-2,-1),(4,2)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,-8),(-2,-1),(4,2)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(4,8),(4,8),(4,8),(-4,1),(-2,-1),(4,2)],4,⟨37,-154,56,0,2311⟩⟩]

lemma easy3032_28OK : easy3032_28.all quick = true := by decide +kernel

def rest3032 : List (I → P) := []

lemma r3032 : handles (-2,-1) (4,2) := by
  apply combine _ _ (easy3032_0 ++ easy3032_14 ++ easy3032_28) rest3032
  · decide +kernel
  · simp only [List.all_append,easy3032_0OK,easy3032_14OK,easy3032_28OK,Bool.and_true]
  · simp [rest3032]

/- Internal labels 6 and 9. -/
def easy3033_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(-2,32),(-2,-1),(4,-16)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(4,-1),(-2,-1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,8),(-2,-1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(-2,32),(-4,-8),(-2,-1),(4,-16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(-2,32),(-2,-1),(4,-16)],5,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(-2,32),(-2,-1),(4,-16)],1,⟨1,-3,1,0,72⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(4,8),(-2,-1),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(2,4),(-2,-1),(4,-16)],4,⟨1,-3,1,0,36⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,8),(-2,-1),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(4,-1),(-2,-1),(4,-16)],5,⟨0,0,1,0,48⟩⟩,
  ⟨![(-1,16),(4,8),(4,8),(4,8),(-2,-1),(4,-16)],4,⟨1,-3,1,0,39⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,8),(-2,-1),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,1),(-2,-1),(4,-16)],5,⟨1,-3,1,0,57⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(-4,-8),(-2,-1),(4,-16)],3,⟨0,0,1,0,48⟩⟩]

lemma easy3033_0OK : easy3033_0.all quick = true := by decide +kernel

def easy3033_14 : List Short := [
  ⟨![(-2,32),(4,8),(4,8),(-4,1),(-2,-1),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy3033_14OK : easy3033_14.all quick = true := by decide +kernel

def rest3033 : List (I → P) := []

lemma r3033 : handles (-2,-1) (4,-16) := by
  apply combine _ _ (easy3033_0 ++ easy3033_14) rest3033
  · decide +kernel
  · simp only [List.all_append,easy3033_0OK,easy3033_14OK,Bool.and_true]
  · simp [rest3033]

/- Internal labels 6 and 11. -/
def easy3035_0 : List Short := [
  ⟨![(1,2),(-2,32),(-2,32),(4,8),(-2,-1),(-4,-32)],5,⟨0,1,0,0,14⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-2,32),(-2,-1),(-4,-32)],5,⟨0,0,0,0,0⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-2,32),(-2,-1),(-4,-32)],5,⟨0,1,0,0,15⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(4,8),(-2,-1),(-4,-32)],5,⟨0,1,0,0,13⟩⟩]

lemma easy3035_0OK : easy3035_0.all quick = true := by decide +kernel

def rest3035 : List (I → P) := []

lemma r3035 : handles (-2,-1) (-4,-32) := by
  apply combine _ _ (easy3035_0) rest3035
  · decide +kernel
  · exact easy3035_0OK
  · simp [rest3035]

/- Internal labels 7 and 7. -/
def w1 : Certificate :=
  let l12 : Line := ⟨22,![8,8,8,8,8,8],[⟨506,-4817,-749,207,61287⟩]⟩
  let l15 : Line := ⟨20,![8,8,8,8,8,8],[⟨484,-479,408,1435,27848⟩]⟩
  let l31 : Line := ⟨18,![8,8,8,8,8,8],[⟨631,-2811,552,3808,60139⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l12,l12,l15,l31,l31]⟩

lemma certify1 : valid ![(1,2),(1,2),(1,2),(-1,16),(-2,8),(-2,8)] w1 = true := by decide +kernel

def w16 : Certificate :=
  let l12 : Line := ⟨22,![8,8,8,8,8,8],[⟨1890,6266,555,8935,121204⟩]⟩
  let l16 : Line := ⟨18,![8,8,8,8,8,8],[⟨872,5465,2059,-11140,206484⟩]⟩
  let l21 : Line := ⟨16,![8,8,8,8,8,8],[⟨1516,-5803,1065,11234,143371⟩]⟩
  let l31 : Line := ⟨36,![11,11,10,11,8,8],[⟨832,-1023,664,4460,57215⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (-2,8) ∧ e = (-1,16) then -1 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (4,8) then -3 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (4,8) then -2 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (4,8) then -3 else 0),
    ![l12,l12,l16,l21,l31,l31]⟩

lemma certify16 : valid ![(1,2),(1,2),(2,4),(4,8),(-2,8),(-2,8)] w16 = true := by decide +kernel

def w65 : Certificate :=
  let l12 : Line := ⟨34,![8,8,8,8,8,8],[⟨181,-618,42,1501,17252⟩]⟩
  let l15 : Line := ⟨14,![8,8,8,8,8,8],[⟨800,2387,1969,8155,135017⟩]⟩
  let l18 : Line := ⟨22,![8,8,8,8,8,8],[⟨1519,6935,-1619,-12782,195190⟩]⟩
  let l21 : Line := ⟨22,![8,8,8,8,8,8],[⟨747,-429,198,4456,47720⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨809,-108,689,2765,50801⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l15,l18,l21,l31,l31]⟩

lemma certify65 : valid ![(1,2),(-1,16),(-2,-4),(4,8),(-2,8),(-2,8)] w65 = true := by decide +kernel

def w184 : Certificate :=
  let l16 : Line := ⟨20,![8,8,8,8,8,8],[⟨2391,-6499,-358,1888,95788⟩]⟩
  let l31 : Line := ⟨30,![11,11,11,11,8,8],[⟨121,391,-173,-1016,16348⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (2,4) ∧ b = (-2,8) ∧ e = (1,2) then 3 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (-1,16) then -2 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (4,8) then -3 else 0),
    ![l16,l16,l16,l16,l31,l31]⟩

lemma certify184 : valid ![(2,4),(2,4),(2,4),(2,4),(-2,8),(-2,8)] w184 = true := by decide +kernel

def w204 : Certificate :=
  let l16 : Line := ⟨10,![4,4,4,4,5,5],[⟨1142,2703,-276,10477,66424⟩]⟩
  let l18 : Line := ⟨5,![4,4,4,4,10,10],[⟨529,6880,-744,-583,92931⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨856,5818,577,10659,83104⟩]⟩
  let l31 : Line := ⟨9,![4,4,4,4,4,4],[⟨967,-1527,477,4256,40844⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (2,4) ∧ b = (-2,8) ∧ e = (2,4) then 3 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (-4,16) then 3 else
    if a = (-2,-4) ∧ b = (-2,8) ∧ e = (4,8) then 6 else 0),
    ![l16,l18,l21,l21,l31,l31]⟩

lemma certify204 : valid ![(2,4),(-2,-4),(4,8),(4,8),(-2,8),(-2,8)] w204 = true := by decide +kernel

def w229 : Certificate :=
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨694,341,979,4304,46790⟩]⟩
  let l23 : Line := ⟨7,![4,4,4,4,4,4],[⟨64,-199,23,195,662⟩]⟩
  let l31 : Line := ⟨9,![4,4,4,4,4,4],[⟨795,-1538,386,4345,36877⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l21,l21,l21,l23,l31,l31]⟩

lemma certify229 : valid ![(4,8),(4,8),(4,8),(-4,-8),(-2,8),(-2,8)] w229 = true := by decide +kernel

def easy3131_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(4,-1),(-2,8),(-2,8)],3,⟨4,77,-38,0,1818⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(-4,-8),(-2,8),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(-2,32),(-2,8),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,-4),(-2,32),(-2,8),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(4,8),(4,8),(-2,8),(-2,8)],1,⟨33,-46,5,0,626⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(4,-1),(-2,8),(-2,8)],1,⟨9,-19,8,0,403⟩⟩,
  ⟨![(1,2),(2,4),(4,-1),(4,8),(-2,8),(-2,8)],2,⟨99,-442,-110,0,7239⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(-4,1),(-2,8),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(-4,-8),(-2,8),(-2,8)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(1,2),(4,8),(4,8),(-4,1),(-2,8),(-2,8)],3,⟨1,-1,0,0,14⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(4,8),(-2,8),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,-4),(-2,32),(-2,8),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(4,8),(4,8),(-2,8),(-2,8)],0,⟨76,422,65,0,5066⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(4,-1),(-2,8),(-2,8)],2,⟨1,0,0,0,33⟩⟩]

lemma easy3131_0OK : easy3131_0.all quick = true := by decide +kernel

def easy3131_14 : List Short := [
  ⟨![(1,-16),(-2,32),(4,8),(-4,1),(-2,8),(-2,8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-1,16),(-1,16),(-2,8),(-2,8)],4,⟨6,-27,5,0,423⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(-4,1),(-2,8),(-2,8)],4,⟨17,-70,6,0,913⟩⟩,
  ⟨![(-1,-2),(-1,16),(2,4),(2,4),(-2,8),(-2,8)],1,⟨101,-206,113,0,5631⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(4,-1),(-2,8),(-2,8)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(4,-1),(4,8),(4,8),(-2,8),(-2,8)],0,⟨11,-107,39,0,1390⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-4,-8),(-2,8),(-2,8)],3,⟨5,-16,0,0,132⟩⟩,
  ⟨![(-1,16),(-1,16),(-4,1),(-4,1),(-2,8),(-2,8)],2,⟨0,-31,-7,0,500⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(-4,1),(-2,8),(-2,8)],3,⟨8,-35,0,0,324⟩⟩,
  ⟨![(-1,16),(-2,-4),(4,-1),(4,8),(-2,8),(-2,8)],2,⟨4,-35,8,0,509⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(4,-1),(-2,8),(-2,8)],1,⟨0,0,1,0,57⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,-4),(-2,32),(-2,8),(-2,8)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,-1),(4,-1),(4,8),(-2,8),(-2,8)],1,⟨6,-2,9,0,536⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,32),(-2,32),(-2,8),(-2,8)],0,⟨0,1,0,0,12⟩⟩]

lemma easy3131_14OK : easy3131_14.all quick = true := by decide +kernel

def easy3131_28 : List Short := [
  ⟨![(2,-32),(-2,32),(4,8),(4,8),(-2,8),(-2,8)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(-4,1),(-2,8),(-2,8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(-4,-8),(-2,8),(-2,8)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(-4,-8),(-2,8),(-2,8)],3,⟨0,0,1,0,48⟩⟩,
  ⟨![(4,-1),(4,8),(4,8),(-4,1),(-2,8),(-2,8)],3,⟨96,439,-1,0,5385⟩⟩]

lemma easy3131_28OK : easy3131_28.all quick = true := by decide +kernel

def rest3131 : List (I → P) := [![(1,2),(1,2),(1,2),(-1,16),(-2,8),(-2,8)],
  ![(1,2),(1,2),(2,4),(4,8),(-2,8),(-2,8)],
  ![(1,2),(-1,16),(-2,-4),(4,8),(-2,8),(-2,8)],
  ![(2,4),(2,4),(2,4),(2,4),(-2,8),(-2,8)],
  ![(2,4),(-2,-4),(4,8),(4,8),(-2,8),(-2,8)],
  ![(4,8),(4,8),(4,8),(-4,-8),(-2,8),(-2,8)]]

lemma r3131 : handles (-2,8) (-2,8) := by
  apply combine _ _ (easy3131_0 ++ easy3131_14 ++ easy3131_28) rest3131
  · decide +kernel
  · simp only [List.all_append,easy3131_0OK,easy3131_14OK,easy3131_28OK,Bool.and_true]
  · intro y hy
    simp only [rest3131,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w1 certify1).elim
    · exact fun _ _ d => (validated d w16 certify16).elim
    · exact fun _ _ d => (validated d w65 certify65).elim
    · exact fun _ _ d => (validated d w184 certify184).elim
    · exact fun _ _ d => (validated d w204 certify204).elim
    · exact fun _ _ d => (validated d w229 certify229).elim

/- Internal labels 7 and 8. -/
def w2 : Certificate :=
  let l12 : Line := ⟨57,![36,36,36,36,21,21],[⟨507,2383,-889,3620,122238⟩]⟩
  let l15 : Line := ⟨15,![36,36,36,36,21,21],[⟨10,-45,-14,28,999⟩,⟨6,-12,-1,-64,2397⟩,⟨189,623,414,-2864,95093⟩]⟩
  let l31 : Line := ⟨57,![21,21,21,21,33,33],[⟨611,-6639,-391,4508,219954⟩]⟩
  let l32 : Line := ⟨84,![21,21,21,21,33,33],[⟨91,-37,-90,284,10068⟩]⟩
  ⟨3,-1,(fun _ _ _ => 0),
    ![l12,l12,l12,l15,l31,l32]⟩

lemma certify2 : valid ![(1,2),(1,2),(1,2),(-1,16),(-2,8),(4,2)] w2 = true := by decide +kernel

def w17 : Certificate :=
  let l12 : Line := ⟨100,![50,50,50,76,32,34],[⟨393,-469,-306,2515,141192⟩,⟨1415,-1222,1421,2793,191321⟩,⟨1888,-2369,2075,-7594,534130⟩,⟨6411,-25847,7150,8435,794967⟩,⟨1992,9541,4969,-7663,515593⟩]⟩
  let l16 : Line := ⟨132,![50,50,50,50,36,50],[⟨599,-650,383,-4139,205803⟩]⟩
  let l21 : Line := ⟨59,![40,40,50,50,33,37],[⟨396,845,426,2721,180276⟩,⟨259,-1908,419,-4051,196880⟩,⟨620,-4501,1200,-7973,376996⟩,⟨798,4735,372,-7704,392818⟩,⟨709,-653,-186,6968,473152⟩,⟨2413,-7232,1253,-7055,340036⟩,⟨4391,6567,-3597,-5353,367073⟩]⟩
  let l31 : Line := ⟨181,![66,66,50,53,55,55],[⟨338,1603,-469,-2233,152352⟩]⟩
  let l32 : Line := ⟨179,![66,66,50,49,55,55],[⟨477,1028,-432,-2506,166644⟩]⟩
  ⟨10,-1,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then -2 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (2,1) then 26 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -2 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 31 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (1,2) then 10 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (-1,16) then -12 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (4,-1) then 5 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (4,8) then -23 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 12 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -23 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (1,2) then 3 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (-1,-2) then 1 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (4,8) then -7 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 28 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -7 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (1,2) then 5 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (2,4) then -21 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (4,8) then -10 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -18 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 1 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -6 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (-1,1) then 6 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (2,-2) then -2 else 0),
    ![l12,l12,l16,l21,l31,l32]⟩

lemma certify17 : valid ![(1,2),(1,2),(2,4),(4,8),(-2,8),(4,2)] w17 = true := by decide +kernel

def w66 : Certificate :=
  let l12 : Line := ⟨33,![8,8,8,8,8,8],[⟨322,2542,-161,-1653,41796⟩]⟩
  let l15 : Line := ⟨8,![9,8,8,8,8,8],[⟨2598,-5732,1566,12309,192802⟩]⟩
  let l18 : Line := ⟨34,![8,10,8,8,8,8],[⟨157,-546,313,1552,21482⟩]⟩
  let l21 : Line := ⟨21,![8,8,8,8,8,8],[⟨931,-850,654,4658,63384⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨1883,577,2064,10273,157620⟩]⟩
  let l32 : Line := ⟨30,![8,8,8,8,8,8],[⟨324,-2145,-149,-4218,40380⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (4,-4) then -1 else
    if a = (-1,16) ∧ b = (-2,-4) ∧ e = (1,8) then -8 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (2,1) then -1 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (1,8) then 1 else 0),
    ![l12,l15,l18,l21,l31,l32]⟩

lemma certify66 : valid ![(1,2),(-1,16),(-2,-4),(4,8),(-2,8),(4,2)] w66 = true := by decide +kernel

def w95 : Certificate :=
  let l13 : Line := ⟨11,![4,4,4,4,4,4],[⟨278,-806,281,1425,8359⟩]⟩
  let l15 : Line := ⟨1,![4,4,4,4,4,4],[⟨254,2861,747,2351,41087⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨2288,-4034,924,8879,103196⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨145,122,56,863,6368⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨205,311,83,1383,10232⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l13,l15,l21,l21,l31,l32]⟩

lemma certify95 : valid ![(1,-16),(-1,16),(4,8),(4,8),(-2,8),(4,2)] w95 = true := by decide +kernel

def w103 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,4,4],[⟨181,-665,100,1113,11460⟩]⟩
  let l15 : Line := ⟨4,![4,4,4,4,4,4],[⟨944,175,-974,1286,47367⟩]⟩
  let l22 : Line := ⟨16,![4,4,4,4,4,4],[⟨263,-756,-2,1140,11469⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨172,-376,167,1072,12054⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨943,-14,130,3606,28470⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l15,l22,l31,l32]⟩

lemma certify103 : valid ![(-1,-2),(-1,16),(-1,16),(-4,1),(-2,8),(4,2)] w103 = true := by decide +kernel

def w105 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,4,4],[⟨127,2567,-345,-3245,47304⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨2037,4503,2035,-595,133000⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨1384,584,1709,10230,114123⟩]⟩
  let l31 : Line := ⟨9,![4,4,4,4,4,4],[⟨2281,-7667,1275,3829,125596⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨541,-566,585,4054,41887⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l16,l16,l31,l32]⟩

lemma certify105 : valid ![(-1,-2),(-1,16),(2,4),(2,4),(-2,8),(4,2)] w105 = true := by decide +kernel

def w185 : Certificate :=
  let l16 : Line := ⟨14,![8,8,8,8,8,13],[⟨98,-512,-137,1860,23899⟩,⟨5124,-23481,5587,8540,355648⟩]⟩
  let l31 : Line := ⟨34,![15,15,15,15,8,8],[⟨735,2902,172,4036,110192⟩]⟩
  let l32 : Line := ⟨30,![13,13,13,13,33,8],[⟨42,153,-17,494,7831⟩,⟨130,149,86,2331,35598⟩,⟨24,943,176,-1988,75096⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (2,4) ∧ b = (-2,8) ∧ e = (1,2) then 5 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (-1,16) then -7 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (2,4) then -2 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (-2,-4) then 7 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (4,8) then -7 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (-4,1) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 7 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-2,-4) then 10 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,-1) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -5 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (1,-4) then -2 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (-1,-8) then 2 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (4,-16) then -25 else 0),
    ![l16,l16,l16,l16,l31,l32]⟩

lemma certify185 : valid ![(2,4),(2,4),(2,4),(2,4),(-2,8),(4,2)] w185 = true := by decide +kernel

def w205 : Certificate :=
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨750,1332,161,4855,33748⟩]⟩
  let l18 : Line := ⟨8,![4,4,4,4,4,4],[⟨765,-2557,926,3389,36487⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨719,962,288,4828,35244⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨899,-1538,427,3729,38008⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,10,4],[⟨2278,2297,1229,6001,82995⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (2,4) ∧ b = (-2,-4) ∧ e = (1,8) then 3 else
    if a = (-2,8) ∧ b = (4,2) ∧ e = (4,-16) then -6 else 0),
    ![l16,l18,l21,l21,l31,l32]⟩

lemma certify205 : valid ![(2,4),(-2,-4),(4,8),(4,8),(-2,8),(4,2)] w205 = true := by decide +kernel

def w230 : Certificate :=
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨507,100,102,1635,18760⟩]⟩
  let l23 : Line := ⟨1,![4,4,4,4,4,4],[⟨889,-1427,109,4227,11740⟩]⟩
  let l31 : Line := ⟨12,![4,4,4,4,4,4],[⟨4,-226,-47,-1113,5332⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨27,299,103,1402,8364⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l21,l21,l21,l23,l31,l32]⟩

lemma certify230 : valid ![(4,8),(4,8),(4,8),(-4,-8),(-2,8),(4,2)] w230 = true := by decide +kernel

def easy3132_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(4,-1),(-2,8),(4,2)],3,⟨97,-476,-11,0,4224⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(-4,-8),(-2,8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(-2,32),(-2,8),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,-4),(-2,32),(-2,8),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(4,8),(4,8),(-2,8),(4,2)],1,⟨1,-160,123,0,4095⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(4,-1),(-2,8),(4,2)],2,⟨14,-38,40,0,2048⟩⟩,
  ⟨![(1,2),(2,4),(4,-1),(4,8),(-2,8),(4,2)],2,⟨71,403,109,0,8547⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(-4,1),(-2,8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(-4,-8),(-2,8),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(4,8),(4,8),(-4,1),(-2,8),(4,2)],3,⟨21,-87,-29,0,1803⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(4,8),(-2,8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,-4),(-2,32),(-2,8),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(4,-1),(-2,8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(4,8),(-4,1),(-2,8),(4,2)],1,⟨1,0,0,0,33⟩⟩]

lemma easy3132_0OK : easy3132_0.all quick = true := by decide +kernel

def easy3132_14 : List Short := [
  ⟨![(-1,-2),(-1,-2),(-1,16),(-1,16),(-2,8),(4,2)],0,⟨16,-481,-67,0,6308⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(4,-1),(-2,8),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(4,-1),(4,8),(4,8),(-2,8),(4,2)],1,⟨3,0,1,0,60⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-4,-8),(-2,8),(4,2)],3,⟨40,56,-17,0,1205⟩⟩,
  ⟨![(-1,16),(-1,16),(-4,1),(-4,1),(-2,8),(4,2)],2,⟨28,-71,-38,0,2020⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(-4,1),(-2,8),(4,2)],3,⟨79,-383,-22,0,4093⟩⟩,
  ⟨![(-1,16),(-2,-4),(4,-1),(4,8),(-2,8),(4,2)],2,⟨112,83,-120,0,5258⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(4,-1),(-2,8),(4,2)],1,⟨0,0,1,0,57⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,-4),(-2,32),(-2,8),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,-1),(4,-1),(4,8),(-2,8),(4,2)],1,⟨2,2,2,0,124⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,32),(-2,32),(-2,8),(4,2)],0,⟨1,1,0,0,7⟩⟩,
  ⟨![(2,-32),(-2,32),(4,8),(4,8),(-2,8),(4,2)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(-4,1),(-2,8),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(-4,-8),(-2,8),(4,2)],1,⟨1,0,0,0,33⟩⟩]

lemma easy3132_14OK : easy3132_14.all quick = true := by decide +kernel

def easy3132_28 : List Short := [
  ⟨![(-2,32),(4,-1),(4,-1),(-4,-8),(-2,8),(4,2)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(4,-1),(4,8),(4,8),(-4,1),(-2,8),(4,2)],3,⟨48,241,124,0,7956⟩⟩]

lemma easy3132_28OK : easy3132_28.all quick = true := by decide +kernel

def rest3132 : List (I → P) := [![(1,2),(1,2),(1,2),(-1,16),(-2,8),(4,2)],
  ![(1,2),(1,2),(2,4),(4,8),(-2,8),(4,2)],
  ![(1,2),(-1,16),(-2,-4),(4,8),(-2,8),(4,2)],
  ![(1,-16),(-1,16),(4,8),(4,8),(-2,8),(4,2)],
  ![(-1,-2),(-1,16),(-1,16),(-4,1),(-2,8),(4,2)],
  ![(-1,-2),(-1,16),(2,4),(2,4),(-2,8),(4,2)],
  ![(2,4),(2,4),(2,4),(2,4),(-2,8),(4,2)],
  ![(2,4),(-2,-4),(4,8),(4,8),(-2,8),(4,2)],
  ![(4,8),(4,8),(4,8),(-4,-8),(-2,8),(4,2)]]

lemma r3132 : handles (-2,8) (4,2) := by
  apply combine _ _ (easy3132_0 ++ easy3132_14 ++ easy3132_28) rest3132
  · decide +kernel
  · simp only [List.all_append,easy3132_0OK,easy3132_14OK,easy3132_28OK,Bool.and_true]
  · intro y hy
    simp only [rest3132,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w2 certify2).elim
    · exact fun _ _ d => (validated d w17 certify17).elim
    · exact fun _ _ d => (validated d w66 certify66).elim
    · exact fun _ _ d => (validated d w95 certify95).elim
    · exact fun _ _ d => (validated d w103 certify103).elim
    · exact fun _ _ d => (validated d w105 certify105).elim
    · exact fun _ _ d => (validated d w185 certify185).elim
    · exact fun _ _ d => (validated d w205 certify205).elim
    · exact fun _ _ d => (validated d w230 certify230).elim

/- Internal labels 7 and 10. -/
def w26 : Certificate :=
  let l12 : Line := ⟨18,![8,8,8,8,8,8],[⟨630,-1567,-444,-4045,38736⟩]⟩
  let l21 : Line := ⟨22,![8,8,8,8,8,8],[⟨837,112,551,3569,48115⟩]⟩
  let l31 : Line := ⟨31,![9,9,8,8,8,8],[⟨209,-792,140,1429,18272⟩]⟩
  let l34 : Line := ⟨30,![14,14,8,8,8,8],[⟨127,373,273,4832,41672⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then -3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 3 else
    if a = (1,2) ∧ b = (-2,8) ∧ e = (4,8) then -1 else
    if a = (1,2) ∧ b = (-4,4) ∧ e = (1,2) then 4 else
    if a = (1,2) ∧ b = (-4,4) ∧ e = (4,8) then -6 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (1,2) then 3 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (-1,16) then -3 else 0),
    ![l12,l12,l21,l21,l31,l34]⟩

lemma certify26 : valid ![(1,2),(1,2),(4,8),(4,8),(-2,8),(-4,4)] w26 = true := by decide +kernel

def w55 : Certificate :=
  let l12 : Line := ⟨16,![8,8,8,8,8,8],[⟨182,-5282,-823,6982,128286⟩]⟩
  let l15 : Line := ⟨26,![8,8,8,8,8,8],[⟨267,-94,154,1412,19186⟩]⟩
  let l16 : Line := ⟨26,![8,8,8,8,8,8],[⟨846,603,-44,1919,27916⟩]⟩
  let l31 : Line := ⟨24,![8,8,8,8,8,8],[⟨637,-913,231,4495,50908⟩]⟩
  let l34 : Line := ⟨28,![8,8,8,8,8,8],[⟨120,-881,181,814,12224⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l12,l15,l16,l16,l31,l34]⟩

lemma certify55 : valid ![(1,2),(-1,16),(2,4),(2,4),(-2,8),(-4,4)] w55 = true := by decide +kernel

def w113 : Certificate :=
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨622,-1848,721,3263,40220⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨1062,-586,1235,11195,101075⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨692,-609,505,2531,35798⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨299,3,-11,1567,9889⟩]⟩
  let l31 : Line := ⟨9,![4,4,4,4,4,4],[⟨176,-504,150,1177,10852⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨15,-32,11,96,820⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l16,l21,l31,l34]⟩

lemma certify113 : valid ![(-1,-2),(-1,16),(2,4),(4,8),(-2,8),(-4,4)] w113 = true := by decide +kernel

def w192 : Certificate :=
  let l16 : Line := ⟨7,![4,4,4,4,4,5],[⟨400,-4718,-1940,12833,163422⟩]⟩
  let l21 : Line := ⟨14,![4,4,4,4,4,4],[⟨187,603,71,1469,10532⟩]⟩
  let l31 : Line := ⟨18,![7,7,7,10,4,4],[⟨181,-1705,909,4162,38809⟩]⟩
  let l34 : Line := ⟨8,![4,4,4,4,4,4],[⟨987,-2388,656,3938,53722⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -3 else
    if a = (2,4) ∧ b = (-2,8) ∧ e = (4,8) then -3 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (1,2) then 3 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (2,4) then 3 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,-4) then 6 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,32) then -3 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (4,8) then -6 else
    if a = (4,8) ∧ b = (-2,8) ∧ e = (-4,-8) then 3 else
    if a = (-2,8) ∧ b = (-4,4) ∧ e = (1,-4) then -3 else 0),
    ![l16,l16,l16,l21,l31,l34]⟩

lemma certify192 : valid ![(2,4),(2,4),(2,4),(4,8),(-2,8),(-4,4)] w192 = true := by decide +kernel

def w218 : Certificate :=
  let l18 : Line := ⟨16,![8,8,8,8,8,8],[⟨626,-1934,113,4857,52960⟩]⟩
  let l21 : Line := ⟨22,![8,8,8,8,8,8],[⟨222,1298,664,4309,50296⟩]⟩
  let l31 : Line := ⟨30,![8,8,8,8,8,8],[⟨71,-337,-144,-1496,16294⟩]⟩
  let l34 : Line := ⟨28,![8,8,8,8,8,8],[⟨3,-233,177,995,9860⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l18,l21,l21,l21,l31,l34]⟩

lemma certify218 : valid ![(-2,-4),(4,8),(4,8),(4,8),(-2,8),(-4,4)] w218 = true := by decide +kernel

def easy3134_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,-4),(-2,32),(-2,8),(-4,4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(4,8),(-2,8),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-1,16),(-2,8),(-4,4)],4,⟨37,-44,1,0,658⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-4,1),(-2,8),(-4,4)],3,⟨5,32,0,0,369⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,-1),(-2,8),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(4,-1),(4,8),(4,8),(-2,8),(-4,4)],1,⟨85,-137,125,0,7226⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-2,32),(-2,8),(-4,4)],4,⟨1,-1,0,0,30⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-1,16),(-2,8),(-4,4)],0,⟨1,-36,7,0,414⟩⟩,
  ⟨![(1,-16),(-2,32),(4,-1),(4,8),(-2,8),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-2,32),(-2,8),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(-2,8),(-4,4)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,-8),(-2,8),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(-4,1),(-2,8),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-2,-4),(-2,8),(-4,4)],5,⟨9,-35,7,0,405⟩⟩]

lemma easy3134_0OK : easy3134_0.all quick = true := by decide +kernel

def easy3134_14 : List Short := [
  ⟨![(-1,16),(-1,16),(2,-32),(-2,32),(-2,8),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(-4,1),(-2,8),(-4,4)],3,⟨6,-32,0,0,312⟩⟩,
  ⟨![(-1,16),(-1,16),(4,8),(-4,-8),(-2,8),(-4,4)],3,⟨8,-34,9,0,399⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(4,-1),(-2,8),(-4,4)],5,⟨32,-154,19,0,1653⟩⟩,
  ⟨![(-1,16),(2,4),(4,8),(-4,1),(-2,8),(-4,4)],3,⟨33,74,35,0,2260⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,-8),(-2,8),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,-8),(-2,8),(-4,4)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(2,4),(-2,32),(-4,1),(-4,1),(-2,8),(-4,4)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(4,8),(-2,8),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,-1),(-2,8),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(4,-1),(4,-1),(4,8),(4,8),(-2,8),(-4,4)],0,⟨7,2,7,0,424⟩⟩]

lemma easy3134_14OK : easy3134_14.all quick = true := by decide +kernel

def rest3134 : List (I → P) := [![(1,2),(1,2),(4,8),(4,8),(-2,8),(-4,4)],
  ![(1,2),(-1,16),(2,4),(2,4),(-2,8),(-4,4)],
  ![(-1,-2),(-1,16),(2,4),(4,8),(-2,8),(-4,4)],
  ![(2,4),(2,4),(2,4),(4,8),(-2,8),(-4,4)],
  ![(-2,-4),(4,8),(4,8),(4,8),(-2,8),(-4,4)]]

lemma r3134 : handles (-2,8) (-4,4) := by
  apply combine _ _ (easy3134_0 ++ easy3134_14) rest3134
  · decide +kernel
  · simp only [List.all_append,easy3134_0OK,easy3134_14OK,Bool.and_true]
  · intro y hy
    simp only [rest3134,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w26 certify26).elim
    · exact fun _ _ d => (validated d w55 certify55).elim
    · exact fun _ _ d => (validated d w113 certify113).elim
    · exact fun _ _ d => (validated d w192 certify192).elim
    · exact fun _ _ d => (validated d w218 certify218).elim

/- Internal labels 8 and 8. -/
def w3 : Certificate :=
  let l12 : Line := ⟨33,![38,38,38,38,17,17],[⟨453,-384,-305,2743,88756⟩,⟨1803,3905,-886,8058,274395⟩,⟨865,5336,1515,4047,212896⟩]⟩
  let l15 : Line := ⟨14,![38,38,38,38,19,19],[⟨44,1337,-423,2612,77293⟩,⟨2013,2600,-1286,5485,173055⟩,⟨957,-1030,-1664,-3112,186461⟩]⟩
  let l32 : Line := ⟨110,![33,33,33,26,32,32],[⟨149,117,-146,635,23350⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (-4,16) then 2 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -14 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (2,4) then -12 else 0),
    ![l12,l12,l12,l15,l32,l32]⟩

lemma certify3 : valid ![(1,2),(1,2),(1,2),(-1,16),(4,2),(4,2)] w3 = true := by decide +kernel

def w18 : Certificate :=
  let l12 : Line := ⟨63,![42,42,42,29,39,39],[⟨469,1050,-249,2137,87369⟩,⟨1425,-2204,864,-4413,173792⟩,⟨865,-6088,840,-8099,343282⟩,⟨349,6387,-1977,-7202,410931⟩]⟩
  let l16 : Line := ⟨54,![42,42,42,42,27,27],[⟨224,-5787,2370,-5728,216829⟩]⟩
  let l21 : Line := ⟨48,![64,64,42,42,29,29],[⟨1546,3508,934,-7555,472594⟩,⟨313,-3867,-103,-8147,533147⟩,⟨940,-2568,-2731,6938,280869⟩,⟨1098,11112,-3281,6973,249006⟩]⟩
  let l32 : Line := ⟨94,![30,30,27,30,39,39],[⟨18,-2325,506,-2786,117846⟩]⟩
  ⟨6,-1,(fun a b e =>
    if a = (1,2) ∧ b = (2,4) ∧ e = (-1,4) then 9 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-1,4) then 9 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (2,1) then -22 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 23 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -34 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 21 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (-1,16) then -3 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (2,4) then 11 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-1,4) then -9 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 9 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 11 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-1,-2) then -9 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-4,1) then 11 else 0),
    ![l12,l12,l16,l21,l32,l32]⟩

lemma certify18 : valid ![(1,2),(1,2),(2,4),(4,8),(4,2),(4,2)] w18 = true := by decide +kernel

def w38 : Certificate :=
  let l12 : Line := ⟨14,![8,8,8,8,8,8],[⟨2290,6709,-30,12792,142192⟩]⟩
  let l14 : Line := ⟨9,![8,8,8,8,11,11],[⟨2516,6877,582,8770,121630⟩]⟩
  let l21 : Line := ⟨3,![14,8,8,8,8,8],[⟨65,-472,188,1381,19346⟩,⟨2821,3430,1971,3831,118852⟩,⟨3094,9494,4355,6910,267601⟩,⟨3959,6242,-302,6543,188333⟩]⟩
  let l32 : Line := ⟨32,![12,11,12,12,8,8],[⟨1492,-2558,-1790,-7743,104859⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 1 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -6 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -4 else
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (1,8) then -1 else
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (2,1) then -1 else
    if a = (-1,-2) ∧ b = (4,8) ∧ e = (-4,16) then 2 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (2,4) then 7 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -7 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -4 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-4,-8) then 3 else 0),
    ![l12,l14,l21,l21,l32,l32]⟩

lemma certify38 : valid ![(1,2),(-1,-2),(4,8),(4,8),(4,2),(4,2)] w38 = true := by decide +kernel

def w67 : Certificate :=
  let l12 : Line := ⟨68,![38,38,38,38,19,19],[⟨29,-46,-50,247,7911⟩,⟨23,-195,-46,-157,8861⟩,⟨338,-947,366,-2622,92034⟩,⟨1771,1616,-1400,-8553,383669⟩]⟩
  let l15 : Line := ⟨19,![38,38,38,44,34,34],[⟨457,-1104,172,-1419,54141⟩,⟨467,413,-400,1985,62311⟩,⟨1570,2200,1175,6521,281347⟩]⟩
  let l18 : Line := ⟨62,![38,38,38,38,19,19],[⟨391,-1309,334,-2622,86601⟩,⟨264,1411,-248,2163,76707⟩,⟨437,-671,-320,2649,86269⟩,⟨23,750,-408,2003,62278⟩]⟩
  let l21 : Line := ⟨68,![38,32,38,38,19,19],[⟨980,3511,-1850,4723,143885⟩]⟩
  let l32 : Line := ⟨78,![19,20,19,19,32,32],[⟨809,-892,-790,4393,167297⟩]⟩
  ⟨4,-1,(fun a b e =>
    if a = (-1,16) ∧ b = (4,8) ∧ e = (2,1) then 6 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (1,2) then 18 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -18 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (-1,4) then -6 else 0),
    ![l12,l15,l18,l21,l32,l32]⟩

lemma certify67 : valid ![(1,2),(-1,16),(-2,-4),(4,8),(4,2),(4,2)] w67 = true := by decide +kernel

def w79 : Certificate :=
  let l12 : Line := ⟨16,![8,8,8,8,9,9],[⟨1693,-4303,1801,7872,129170⟩,⟨1275,913,1665,5868,100727⟩,⟨323,-360,2014,8423,145785⟩]⟩
  let l16 : Line := ⟨12,![8,8,8,8,8,8],[⟨355,7541,-90,11853,129248⟩]⟩
  let l20 : Line := ⟨11,![16,8,8,8,10,10],[⟨53,53,30,90,1970⟩,⟨3157,-6821,1321,4647,126538⟩,⟨4375,10898,4368,-197,295036⟩]⟩
  let l21 : Line := ⟨8,![14,8,8,8,8,8],[⟨104,-1386,-363,-1937,35380⟩,⟨3778,1218,2430,895,146446⟩,⟨7762,-14525,-3331,3862,340263⟩]⟩
  let l32 : Line := ⟨22,![8,19,8,9,8,8],[⟨597,-2952,773,12523,130964⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,-1) ∧ e = (1,8) then -14 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (4,-4) then -6 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 7 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (2,4) then 1 else
    if a = (2,4) ∧ b = (4,-1) ∧ e = (1,8) then 1 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then 2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,-2) then 1 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 2 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -11 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (2,1) then -4 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (1,2) then 7 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (2,4) then 6 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 1 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -5 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -1 else 0),
    ![l12,l16,l20,l21,l32,l32]⟩

lemma certify79 : valid ![(1,2),(2,4),(4,-1),(4,8),(4,2),(4,2)] w79 = true := by decide +kernel

def w90 : Certificate :=
  let l12 : Line := ⟨14,![4,4,4,4,4,4],[⟨67,-2,-10,117,1410⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨2413,-2736,18,12020,93398⟩]⟩
  let l22 : Line := ⟨1,![4,4,4,4,4,4],[⟨259,173,-306,1122,16973⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨298,502,-75,1338,11059⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l21,l21,l22,l32,l32]⟩

lemma certify90 : valid ![(1,2),(4,8),(4,8),(-4,1),(4,2),(4,2)] w90 = true := by decide +kernel

def w96 : Certificate :=
  let l13 : Line := ⟨11,![4,4,4,4,4,4],[⟨84,139,124,1308,8152⟩]⟩
  let l15 : Line := ⟨-5,![4,4,4,4,4,4],[⟨12,-225,-288,2426,24536⟩,⟨100,1137,78,2542,14408⟩,⟨1548,-2605,-643,3663,77562⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨639,2212,-193,4788,41938⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨7,194,23,701,3940⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l13,l15,l21,l21,l32,l32]⟩

lemma certify96 : valid ![(1,-16),(-1,16),(4,8),(4,8),(4,2),(4,2)] w96 = true := by decide +kernel

def w97 : Certificate :=
  let l14 : Line := ⟨13,![4,4,4,4,13,13],[⟨646,-1742,945,4411,46591⟩]⟩
  let l15 : Line := ⟨4,![4,4,4,4,4,4],[⟨2011,1535,1415,10122,94335⟩]⟩
  let l32 : Line := ⟨6,![4,4,4,4,4,4],[⟨739,-1186,398,3297,31489⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (1,8) then 3 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (4,8) then 9 else 0),
    ![l14,l14,l15,l15,l32,l32]⟩

lemma certify97 : valid ![(-1,-2),(-1,-2),(-1,16),(-1,16),(4,2),(4,2)] w97 = true := by decide +kernel

def w104 : Certificate :=
  let l14 : Line := ⟨87,![36,36,36,36,21,21],[⟨1693,-6929,-1530,5225,139890⟩]⟩
  let l15 : Line := ⟨42,![36,36,36,36,21,21],[⟨7,-33,2,-74,2775⟩,⟨264,-794,-375,1413,40330⟩,⟨22,-502,192,-1351,45912⟩]⟩
  let l22 : Line := ⟨42,![36,36,36,36,21,21],[⟨1244,-1615,-2215,2397,65723⟩]⟩
  let l32 : Line := ⟨57,![21,21,21,21,33,33],[⟨2501,5419,-2562,3333,95862⟩]⟩
  ⟨3,-1,(fun _ _ _ => 0),
    ![l14,l15,l15,l22,l32,l32]⟩

lemma certify104 : valid ![(-1,-2),(-1,16),(-1,16),(-4,1),(4,2),(4,2)] w104 = true := by decide +kernel

def w106 : Certificate :=
  let l14 : Line := ⟨157,![50,71,50,50,48,48],[⟨84,-20,-79,-503,39707⟩,⟨97,1358,355,1809,105509⟩,⟨419,1063,289,1460,87066⟩,⟨259,-1345,42,-2423,177940⟩]⟩
  let l15 : Line := ⟨-5,![47,50,82,82,43,43],[⟨290,-11,-358,2289,130912⟩,⟨1366,2588,255,-8298,669746⟩,⟨2101,-5918,-1741,-8517,753714⟩,⟨735,4040,589,4142,258982⟩,⟨3242,-10429,-168,6280,487984⟩]⟩
  let l16 : Line := ⟨156,![68,63,50,50,43,43],[⟨67,855,355,-2656,192998⟩,⟨19,719,-232,2334,131360⟩,⟨275,-1131,-338,-2870,193132⟩]⟩
  let l32 : Line := ⟨168,![38,43,43,43,55,55],[⟨93,837,-274,1135,53269⟩]⟩
  ⟨10,-1,(fun a b e =>
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (2,1) then 21 else
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (4,-4) then -16 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (1,8) then 8 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (4,-4) then -37 else
    if a = (-1,-2) ∧ b = (2,4) ∧ e = (-4,16) then 3 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (4,-1) then 3 else
    if a = (-1,-2) ∧ b = (4,2) ∧ e = (4,8) then 5 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (1,8) then -53 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,1) then 32 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (2,-8) then 11 else
    if a = (-1,16) ∧ b = (2,4) ∧ e = (4,-4) then -13 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -27 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (4,-1) then 3 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,2) then 5 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (1,-16) then -3 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,-2) then -3 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,-1) then 3 else 0),
    ![l14,l15,l16,l16,l32,l32]⟩

lemma certify106 : valid ![(-1,-2),(-1,16),(2,4),(2,4),(4,2),(4,2)] w106 = true := by decide +kernel

def w158 : Certificate :=
  let l15 : Line := ⟨24,![36,36,36,36,21,21],[⟨8,-13,-10,12,527⟩,⟨5,-24,-8,34,1140⟩,⟨965,4146,278,6825,260967⟩,⟨1002,5069,-1722,649,72200⟩]⟩
  let l16 : Line := ⟨60,![36,36,36,36,21,21],[⟨686,1404,-2198,3013,98229⟩]⟩
  let l22 : Line := ⟨-30,![36,36,36,36,21,21],[⟨14,15,7,41,1806⟩,⟨23,160,53,-83,3088⟩,⟨200,-409,383,2193,91006⟩,⟨29,535,212,-2606,94062⟩,⟨168,-625,-457,1727,46023⟩]⟩
  let l32 : Line := ⟨57,![21,21,21,21,33,33],[⟨1959,2038,-2558,2719,83239⟩]⟩
  ⟨3,-1,(fun _ _ _ => 0),
    ![l15,l16,l16,l22,l32,l32]⟩

lemma certify158 : valid ![(-1,16),(2,4),(2,4),(-4,1),(4,2),(4,2)] w158 = true := by decide +kernel

def w170 : Certificate :=
  let l15 : Line := ⟨14,![8,8,8,8,8,8],[⟨929,637,-85,-4875,45114⟩]⟩
  let l18 : Line := ⟨22,![8,8,8,8,8,8],[⟨1172,-5036,181,-12260,103074⟩]⟩
  let l20 : Line := ⟨10,![8,8,8,8,8,8],[⟨316,-6281,-2405,-9781,169657⟩]⟩
  let l21 : Line := ⟨10,![8,8,8,8,8,8],[⟨52,2486,569,3355,50752⟩]⟩
  let l32 : Line := ⟨24,![8,8,8,8,8,8],[⟨51,-230,-55,-451,4310⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l18,l20,l21,l32,l32]⟩

lemma certify170 : valid ![(-1,16),(-2,-4),(4,-1),(4,8),(4,2),(4,2)] w170 = true := by decide +kernel

def w206 : Certificate :=
  let l16 : Line := ⟨136,![54,54,79,79,45,45],[⟨15,-3,2,70,4566⟩,⟨237,-637,161,-1985,153647⟩,⟨407,207,458,2399,168693⟩,⟨303,-56,-365,758,48757⟩]⟩
  let l18 : Line := ⟨112,![54,54,54,54,65,65],[⟨5,36,3,65,3963⟩,⟨66,-1126,362,1823,123047⟩,⟨475,821,307,2666,168545⟩,⟨15,-1012,354,-1988,124882⟩]⟩
  let l21 : Line := ⟨35,![48,54,54,54,24,24],[⟨251,925,34,153,16033⟩,⟨648,1707,77,7105,454044⟩,⟨1468,-2030,-439,6298,423139⟩,⟨250,4028,811,-8265,468809⟩,⟨1241,3830,590,6119,412413⟩]⟩
  let l32 : Line := ⟨232,![71,51,78,78,63,63],[⟨60,-2726,112,-1217,100850⟩]⟩
  ⟨12,-1,(fun a b e =>
    if a = (2,4) ∧ b = (-2,-4) ∧ e = (1,8) then 35 else
    if a = (2,4) ∧ b = (-2,-4) ∧ e = (-4,16) then -5 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -20 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then 25 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-2,2) then 15 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (2,4) then 15 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-2,-4) then 12 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -20 else
    if a = (-2,-4) ∧ b = (4,8) ∧ e = (-4,16) then 20 else
    if a = (-2,-4) ∧ b = (4,2) ∧ e = (2,4) then 35 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -40 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 5 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -27 else 0),
    ![l16,l18,l21,l21,l32,l32]⟩

lemma certify206 : valid ![(2,4),(-2,-4),(4,8),(4,8),(4,2),(4,2)] w206 = true := by decide +kernel

def w222 : Certificate :=
  let l20 : Line := ⟨2,![4,4,4,4,4,4],[⟨734,1494,59,2194,20572⟩]⟩
  let l21 : Line := ⟨5,![5,4,4,4,4,4],[⟨11,33,11,-30,822⟩,⟨1432,5360,338,4507,88560⟩]⟩
  let l22 : Line := ⟨4,![4,4,4,4,4,4],[⟨857,617,-762,3733,47403⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨816,1276,311,4694,37404⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (4,-1) ∧ b = (4,8) ∧ e = (1,8) then 3 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (2,1) then -3 else 0),
    ![l20,l21,l21,l22,l32,l32]⟩

lemma certify222 : valid ![(4,-1),(4,8),(4,8),(-4,1),(4,2),(4,2)] w222 = true := by decide +kernel

def w231 : Certificate :=
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨961,2960,276,2071,55116⟩]⟩
  let l23 : Line := ⟨1,![4,4,4,4,4,4],[⟨860,-2426,-15,4164,18691⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨0,-149,-45,-490,2685⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l21,l21,l21,l23,l32,l32]⟩

lemma certify231 : valid ![(4,8),(4,8),(4,8),(-4,-8),(4,2),(4,2)] w231 = true := by decide +kernel

def easy3232_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(4,-1),(4,2),(4,2)],3,⟨19,-131,121,0,6185⟩⟩,
  ⟨![(1,2),(1,2),(-2,32),(-4,-8),(4,2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(2,4),(-2,32),(4,2),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,-4),(-2,32),(4,2),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(4,-1),(4,-1),(4,2),(4,2)],2,⟨9,-3,5,0,243⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(-4,1),(4,2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,-1),(-4,-8),(4,2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(4,8),(4,2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,-4),(-2,32),(4,2),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(2,4),(-2,32),(4,-1),(4,2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(4,8),(-4,1),(4,2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,-4),(-2,32),(4,-1),(4,2),(4,2)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(4,-1),(4,8),(4,8),(4,2),(4,2)],1,⟨38,16,16,0,992⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-4,-8),(4,2),(4,2)],3,⟨77,-478,113,0,5163⟩⟩]

lemma easy3232_0OK : easy3232_0.all quick = true := by decide +kernel

def easy3232_14 : List Short := [
  ⟨![(-1,16),(-1,16),(-4,1),(-4,1),(4,2),(4,2)],2,⟨29,11,-34,0,1760⟩⟩,
  ⟨![(-1,16),(4,-1),(4,-1),(4,-1),(4,2),(4,2)],1,⟨0,0,1,0,57⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,-4),(-2,32),(4,2),(4,2)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(4,-1),(4,-1),(4,8),(4,2),(4,2)],1,⟨8,-5,7,0,410⟩⟩,
  ⟨![(2,-32),(-2,-4),(-2,32),(-2,32),(4,2),(4,2)],0,⟨7,22,-5,0,364⟩⟩,
  ⟨![(2,-32),(-2,32),(4,8),(4,8),(4,2),(4,2)],0,⟨1,0,0,0,0⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(-4,1),(4,2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,8),(-4,-8),(4,2),(4,2)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,-1),(4,-1),(-4,-8),(4,2),(4,2)],3,⟨1,-3,1,0,51⟩⟩]

lemma easy3232_14OK : easy3232_14.all quick = true := by decide +kernel

def rest3232 : List (I → P) := [![(1,2),(1,2),(1,2),(-1,16),(4,2),(4,2)],
  ![(1,2),(1,2),(2,4),(4,8),(4,2),(4,2)],
  ![(1,2),(-1,-2),(4,8),(4,8),(4,2),(4,2)],
  ![(1,2),(-1,16),(-2,-4),(4,8),(4,2),(4,2)],
  ![(1,2),(2,4),(4,-1),(4,8),(4,2),(4,2)],
  ![(1,2),(4,8),(4,8),(-4,1),(4,2),(4,2)],
  ![(1,-16),(-1,16),(4,8),(4,8),(4,2),(4,2)],
  ![(-1,-2),(-1,-2),(-1,16),(-1,16),(4,2),(4,2)],
  ![(-1,-2),(-1,16),(-1,16),(-4,1),(4,2),(4,2)],
  ![(-1,-2),(-1,16),(2,4),(2,4),(4,2),(4,2)],
  ![(-1,16),(2,4),(2,4),(-4,1),(4,2),(4,2)],
  ![(-1,16),(-2,-4),(4,-1),(4,8),(4,2),(4,2)],
  ![(2,4),(-2,-4),(4,8),(4,8),(4,2),(4,2)],
  ![(4,-1),(4,8),(4,8),(-4,1),(4,2),(4,2)],
  ![(4,8),(4,8),(4,8),(-4,-8),(4,2),(4,2)],
  ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]]

lemma r3232 : handles (4,2) (4,2) := by
  apply combine _ _ (easy3232_0 ++ easy3232_14) rest3232
  · decide +kernel
  · simp only [List.all_append,easy3232_0OK,easy3232_14OK,Bool.and_true]
  · intro y hy
    simp only [rest3232,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w3 certify3).elim
    · exact fun _ _ d => (validated d w18 certify18).elim
    · exact fun _ _ d => (validated d w38 certify38).elim
    · exact fun _ _ d => (validated d w67 certify67).elim
    · exact fun _ _ d => (validated d w79 certify79).elim
    · exact fun _ _ d => (validated d w90 certify90).elim
    · exact fun _ _ d => (validated d w96 certify96).elim
    · exact fun _ _ d => (validated d w97 certify97).elim
    · exact fun _ _ d => (validated d w104 certify104).elim
    · exact fun _ _ d => (validated d w106 certify106).elim
    · exact fun _ _ d => (validated d w158 certify158).elim
    · exact fun _ _ d => (validated d w170 certify170).elim
    · exact fun _ _ d => (validated d w206 certify206).elim
    · exact fun _ _ d => (validated d w222 certify222).elim
    · exact fun _ _ d => (validated d w231 certify231).elim
    · exact fun _ _ _ => rfl

/- Internal labels 8 and 9. -/
def w72 : Certificate :=
  let l12 : Line := ⟨5,![4,4,4,4,4,4],[⟨1682,1973,-282,8218,55116⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨864,-41,597,3909,40521⟩]⟩
  let l21 : Line := ⟨8,![4,7,4,4,4,4],[⟨358,2142,264,3083,29384⟩]⟩
  let l32 : Line := ⟨6,![4,4,7,7,4,4],[⟨2499,-2421,1625,11836,111457⟩]⟩
  let l33 : Line := ⟨12,![4,4,4,4,4,4],[⟨219,-2244,-805,-4628,32789⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (-2,2) then 3 else
    if a = (1,2) ∧ b = (4,-16) ∧ e = (-2,32) then -3 else
    if a = (-1,16) ∧ b = (4,8) ∧ e = (4,-4) then -3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,-2) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (4,2) ∧ b = (4,-16) ∧ e = (-1,1) then 3 else 0),
    ![l12,l15,l21,l21,l32,l33]⟩

lemma certify72 : valid ![(1,2),(-1,16),(4,8),(4,8),(4,2),(4,-16)] w72 = true := by decide +kernel

def w100 : Certificate :=
  let l14 : Line := ⟨4,![4,4,4,4,4,4],[⟨888,-488,2089,10626,99740⟩]⟩
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨255,111,91,1282,10099⟩]⟩
  let l32 : Line := ⟨6,![4,4,4,4,4,4],[⟨333,-2788,973,4778,43541⟩]⟩
  let l33 : Line := ⟨18,![4,4,4,4,4,4],[⟨5,6,-1,15,135⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l15,l15,l32,l33]⟩

lemma certify100 : valid ![(-1,-2),(-1,16),(-1,16),(-1,16),(4,2),(4,-16)] w100 = true := by decide +kernel

def w132 : Certificate :=
  let l15 : Line := ⟨7,![4,4,4,4,10,8],[⟨2494,7062,1272,6217,113831⟩]⟩
  let l16 : Line := ⟨10,![7,7,4,4,4,4],[⟨414,-890,405,2683,31681⟩,⟨1399,605,1103,6462,75444⟩,⟨606,5611,1672,-7139,130033⟩]⟩
  let l32 : Line := ⟨9,![5,5,7,7,4,4],[⟨1229,2488,1351,9654,164360⟩]⟩
  let l33 : Line := ⟨12,![4,4,4,4,4,4],[⟨148,-363,-463,-3413,22298⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (2,4) ∧ e = (4,-4) then -3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (2,4) then -3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-2,-4) then 12 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-4,-8) then 3 else
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (2,4) then 6 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -3 else
    if a = (2,4) ∧ b = (4,-16) ∧ e = (-2,32) then -3 else
    if a = (4,2) ∧ b = (4,-16) ∧ e = (-2,8) then -3 else 0),
    ![l15,l15,l16,l16,l32,l33]⟩

lemma certify132 : valid ![(-1,16),(-1,16),(2,4),(2,4),(4,2),(4,-16)] w132 = true := by decide +kernel

def w175 : Certificate :=
  let l15 : Line := ⟨14,![8,8,8,8,8,8],[⟨306,811,291,964,19151⟩]⟩
  let l20 : Line := ⟨4,![8,8,8,8,8,8],[⟨156,659,191,681,13604⟩]⟩
  let l21 : Line := ⟨10,![8,8,8,8,8,8],[⟨301,-2259,-803,-4760,61199⟩]⟩
  let l32 : Line := ⟨12,![8,8,8,8,8,8],[⟨889,-2969,-618,-4605,48200⟩]⟩
  let l33 : Line := ⟨6,![8,8,8,8,8,8],[⟨2438,-7681,-2240,-9066,98030⟩]⟩
  ⟨2,0,(fun _ _ _ => 0),
    ![l15,l20,l21,l21,l32,l33]⟩

lemma certify175 : valid ![(-1,16),(4,-1),(4,8),(4,8),(4,2),(4,-16)] w175 = true := by decide +kernel

def w211 : Certificate :=
  let l16 : Line := ⟨7,![4,4,4,4,10,4],[⟨2333,1998,435,-11356,146071⟩]⟩
  let l21 : Line := ⟨-7,![4,4,4,4,4,13],[⟨965,-6158,-709,-4709,71122⟩,⟨3589,-5102,4204,-4600,254718⟩]⟩
  let l32 : Line := ⟨6,![4,18,18,18,4,4],[⟨2357,7051,421,7062,161631⟩]⟩
  let l33 : Line := ⟨21,![4,7,7,7,17,4],[⟨2531,-4453,-586,-3786,39326⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (2,4) ∧ b = (4,2) ∧ e = (-2,-4) then 12 else
    if a = (2,4) ∧ b = (4,-16) ∧ e = (-2,32) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -9 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-2,-4) then 3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (4,8) then -14 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (-4,-8) then 3 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (1,2) then 12 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (2,4) then 2 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (-2,32) then -9 else
    if a = (4,8) ∧ b = (4,-16) ∧ e = (4,8) then -3 else
    if a = (4,2) ∧ b = (4,-16) ∧ e = (-1,1) then 3 else
    if a = (4,2) ∧ b = (4,-16) ∧ e = (2,16) then -15 else 0),
    ![l16,l21,l21,l21,l32,l33]⟩

lemma certify211 : valid ![(2,4),(4,8),(4,8),(4,8),(4,2),(4,-16)] w211 = true := by decide +kernel

def easy3233_0 : List Short := [
  ⟨![(1,2),(1,2),(2,4),(-2,32),(4,2),(4,-16)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-2,32),(4,8),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,-4),(-2,32),(4,2),(4,-16)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(4,-1),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(4,8),(-4,1),(4,2),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,-2),(-2,32),(-2,32),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(4,8),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-2,32),(-2,32),(-4,1),(4,2),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,-1),(4,8),(4,2),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-1,16),(-4,1),(4,2),(4,-16)],3,⟨37,-29,-6,0,559⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(4,-1),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(4,8),(4,2),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(4,-1),(4,2),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(4,8),(4,2),(4,-16)],0,⟨7,22,-5,0,364⟩⟩]

lemma easy3233_0OK : easy3233_0.all quick = true := by decide +kernel

def easy3233_14 : List Short := [
  ⟨![(-2,-4),(-2,32),(-2,32),(-4,-8),(4,2),(4,-16)],3,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-2,32),(4,-1),(4,8),(-4,1),(4,2),(4,-16)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(-4,-8),(4,2),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy3233_14OK : easy3233_14.all quick = true := by decide +kernel

def rest3233 : List (I → P) := [![(1,2),(-1,16),(4,8),(4,8),(4,2),(4,-16)],
  ![(-1,-2),(-1,16),(-1,16),(-1,16),(4,2),(4,-16)],
  ![(-1,16),(-1,16),(2,4),(2,4),(4,2),(4,-16)],
  ![(-1,16),(4,-1),(4,8),(4,8),(4,2),(4,-16)],
  ![(2,4),(4,8),(4,8),(4,8),(4,2),(4,-16)]]

lemma r3233 : handles (4,2) (4,-16) := by
  apply combine _ _ (easy3233_0 ++ easy3233_14) rest3233
  · decide +kernel
  · simp only [List.all_append,easy3233_0OK,easy3233_14OK,Bool.and_true]
  · intro y hy
    simp only [rest3233,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w72 certify72).elim
    · exact fun _ _ d => (validated d w100 certify100).elim
    · exact fun _ _ d => (validated d w132 certify132).elim
    · exact fun _ _ d => (validated d w175 certify175).elim
    · exact fun _ _ d => (validated d w211 certify211).elim

/- Internal labels 8 and 10. -/
def w27 : Certificate :=
  let l12 : Line := ⟨18,![8,8,8,8,8,12],[⟨1641,-6286,-603,9834,155591⟩]⟩
  let l21 : Line := ⟨10,![8,8,8,8,8,8],[⟨2584,-394,1939,6659,123493⟩]⟩
  let l32 : Line := ⟨30,![12,12,8,8,8,8],[⟨480,1342,943,4586,64613⟩]⟩
  let l34 : Line := ⟨39,![11,11,8,8,8,8],[⟨278,530,-79,-1369,16352⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then -3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-1,4) then 3 else
    if a = (1,2) ∧ b = (4,8) ∧ e = (-4,16) then 6 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (1,2) then 1 else
    if a = (1,2) ∧ b = (4,2) ∧ e = (4,8) then -4 else
    if a = (1,2) ∧ b = (-4,4) ∧ e = (4,-1) then 4 else
    if a = (1,2) ∧ b = (-4,4) ∧ e = (4,8) then -3 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then 1 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (-1,16) then -9 else 0),
    ![l12,l12,l21,l21,l32,l34]⟩

lemma certify27 : valid ![(1,2),(1,2),(4,8),(4,8),(4,2),(-4,4)] w27 = true := by decide +kernel

def w56 : Certificate :=
  let l12 : Line := ⟨5,![4,4,4,4,4,4],[⟨2162,-1231,-453,10753,77829⟩]⟩
  let l15 : Line := ⟨10,![4,4,4,4,4,4],[⟨889,-1744,313,4517,48086⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨840,1921,2210,-7693,156330⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨808,243,532,3746,35852⟩]⟩
  let l34 : Line := ⟨17,![4,4,4,4,4,4],[⟨269,-466,139,666,8541⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (-1,16) ∧ e = (1,8) then -3 else
    if a = (-1,16) ∧ b = (4,2) ∧ e = (-1,16) then -3 else 0),
    ![l12,l15,l16,l16,l32,l34]⟩

lemma certify56 : valid ![(1,2),(-1,16),(2,4),(2,4),(4,2),(-4,4)] w56 = true := by decide +kernel

def w85 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨2135,-4296,488,10166,84836⟩]⟩
  let l20 : Line := ⟨-27,![4,4,4,4,4,4],[⟨27,998,1157,-2931,82582⟩,⟨1381,-4431,-1334,7859,235649⟩,⟨963,5304,-175,-5479,86614⟩]⟩
  let l21 : Line := ⟨14,![4,4,4,4,4,4],[⟨94,86,21,451,4092⟩]⟩
  let l32 : Line := ⟨18,![4,11,4,4,4,6],[⟨188,697,266,1417,17954⟩]⟩
  let l34 : Line := ⟨30,![4,23,4,4,4,4],[⟨45,-214,73,403,3864⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (1,2) ∧ b = (4,8) ∧ e = (1,8) then -2 else
    if a = (4,-1) ∧ b = (4,8) ∧ e = (2,1) then -2 else
    if a = (4,-1) ∧ b = (4,2) ∧ e = (4,8) then -7 else
    if a = (4,-1) ∧ b = (-4,4) ∧ e = (-1,16) then -24 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then -1 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (2,4) then -1 else
    if a = (4,2) ∧ b = (-4,4) ∧ e = (4,2) then 2 else 0),
    ![l12,l20,l21,l21,l32,l34]⟩

lemma certify85 : valid ![(1,2),(4,-1),(4,8),(4,8),(4,2),(-4,4)] w85 = true := by decide +kernel

def w114 : Certificate :=
  let l14 : Line := ⟨10,![4,4,4,4,4,4],[⟨92,-1243,790,4338,40644⟩]⟩
  let l15 : Line := ⟨10,![4,4,4,4,4,4],[⟨879,-895,-81,4049,32975⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨647,-3322,838,7769,84878⟩]⟩
  let l21 : Line := ⟨8,![4,4,4,4,4,4],[⟨2047,1061,130,5223,61964⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨304,-1530,649,4774,36373⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨506,-2759,686,2182,36872⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,-2) ∧ b = (-1,16) ∧ e = (1,8) then 3 else 0),
    ![l14,l15,l16,l21,l32,l34]⟩

lemma certify114 : valid ![(-1,-2),(-1,16),(2,4),(4,8),(4,2),(-4,4)] w114 = true := by decide +kernel

def w136 : Certificate :=
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨77,-194,45,376,5644⟩]⟩
  let l16 : Line := ⟨13,![4,4,4,4,4,4],[⟨572,-1984,23,2568,37788⟩]⟩
  let l18 : Line := ⟨5,![4,4,4,4,4,4],[⟨797,-1439,-96,3486,29086⟩]⟩
  let l32 : Line := ⟨15,![4,4,4,4,4,4],[⟨113,-627,98,1445,12152⟩]⟩
  let l34 : Line := ⟨5,![4,4,4,4,4,4],[⟨747,-2599,540,1666,32158⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l15,l15,l16,l18,l32,l34]⟩

lemma certify136 : valid ![(-1,16),(-1,16),(2,4),(-2,-4),(4,2),(-4,4)] w136 = true := by decide +kernel

def w169 : Certificate :=
  let l15 : Line := ⟨99,![42,42,42,42,27,27],[⟨388,288,-169,-3523,156216⟩]⟩
  let l16 : Line := ⟨99,![42,42,42,42,27,27],[⟨163,-3404,-929,2159,114879⟩]⟩
  let l21 : Line := ⟨81,![42,42,42,42,27,27],[⟨8,6,14,-11,537⟩,⟨63,-50,-88,95,4222⟩,⟨24,-152,8,-289,12666⟩,⟨16,15,-15,-537,23196⟩,⟨99,-427,-205,2827,114741⟩]⟩
  let l22 : Line := ⟨36,![42,42,42,42,27,27],[⟨1,0,6,-29,1179⟩,⟨87,1412,-467,-2201,127316⟩,⟨476,-745,-99,113,12035⟩]⟩
  let l32 : Line := ⟨93,![27,27,27,27,39,39],[⟨317,-2379,-729,3949,158829⟩]⟩
  let l34 : Line := ⟨129,![27,27,27,27,39,39],[⟨20,26,25,-78,2977⟩]⟩
  ⟨6,-1,(fun _ _ _ => 0),
    ![l15,l16,l21,l22,l32,l34]⟩

lemma certify169 : valid ![(-1,16),(2,4),(4,8),(-4,1),(4,2),(-4,4)] w169 = true := by decide +kernel

def w193 : Certificate :=
  let l16 : Line := ⟨101,![73,73,73,81,110,97],[⟨70,-680,433,-2832,329435⟩,⟨644,-2880,-146,-6361,695588⟩,⟨1495,4693,656,-5362,638320⟩,⟨535,-1473,-215,6043,604816⟩,⟨1711,6411,191,4009,410482⟩,⟨1696,-1109,37,4868,481164⟩]⟩
  let l21 : Line := ⟨35,![65,65,65,73,97,97],[⟨115,-1039,-87,-961,92852⟩,⟨1088,3241,1649,2651,235676⟩,⟨1309,-3023,1977,3884,357296⟩,⟨576,920,-871,-4814,452165⟩]⟩
  let l32 : Line := ⟨275,![84,84,84,97,67,67],[⟨66,203,5,350,34073⟩,⟨13,257,88,460,43339⟩,⟨84,123,-65,-346,31924⟩,⟨195,244,454,2356,222307⟩]⟩
  let l34 : Line := ⟨255,![97,97,97,97,91,67],[⟨0,-129,89,286,26407⟩,⟨89,-220,-449,-2749,264442⟩,⟨407,-983,-423,1871,206658⟩,⟨337,290,-144,2782,278937⟩]⟩
  ⟨16,1,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (-1,4) then 30 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (-2,2) then 2 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then 8 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (-1,16) then -17 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,-1) then 13 else
    if a = (2,4) ∧ b = (4,2) ∧ e = (4,8) then -21 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (1,2) then 80 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-1,16) then -21 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,-4) then 38 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,32) then -59 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (4,8) then -21 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (1,2) then -47 else
    if a = (4,8) ∧ b = (4,2) ∧ e = (2,4) then 8 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (1,2) then 25 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (-2,-4) then 59 else
    if a = (4,2) ∧ b = (-4,4) ∧ e = (4,2) then -42 else 0),
    ![l16,l16,l16,l21,l32,l34]⟩

lemma certify193 : valid ![(2,4),(2,4),(2,4),(4,8),(4,2),(-4,4)] w193 = true := by decide +kernel

def w219 : Certificate :=
  let l18 : Line := ⟨11,![4,4,4,4,4,4],[⟨907,207,816,4184,30896⟩]⟩
  let l21 : Line := ⟨5,![4,4,4,4,4,4],[⟨1473,3669,40,-12334,105668⟩]⟩
  let l32 : Line := ⟨12,![4,4,4,4,4,4],[⟨913,-649,965,3908,44296⟩]⟩
  let l34 : Line := ⟨17,![4,4,4,4,4,4],[⟨12,-85,91,448,3971⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l18,l21,l21,l21,l32,l34]⟩

lemma certify219 : valid ![(-2,-4),(4,8),(4,8),(4,8),(4,2),(-4,4)] w219 = true := by decide +kernel

def easy3234_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,-4),(-2,32),(4,2),(-4,4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(1,-16),(-2,32),(4,8),(4,2),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,-2),(-1,16),(-1,16),(4,2),(-4,4)],5,⟨103,436,-20,0,5409⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(-4,1),(4,2),(-4,4)],3,⟨8,-35,0,0,324⟩⟩,
  ⟨![(1,2),(-2,-4),(-2,32),(4,-1),(4,2),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(1,-16),(-2,32),(-2,32),(4,2),(-4,4)],5,⟨1,-3,1,0,45⟩⟩,
  ⟨![(1,-16),(-1,16),(-1,16),(-1,16),(4,2),(-4,4)],0,⟨1,-20,0,0,170⟩⟩,
  ⟨![(1,-16),(-2,32),(4,-1),(4,8),(4,2),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(2,4),(-2,32),(4,2),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-1,16),(-1,16),(4,-1),(4,2),(-4,4)],3,⟨7,-12,6,0,300⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,32),(-4,-8),(4,2),(-4,4)],3,⟨7,22,-5,0,424⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(-4,1),(4,2),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,16),(-1,16),(2,-32),(-2,32),(4,2),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(-4,1),(4,2),(-4,4)],3,⟨18,127,29,0,2688⟩⟩]

lemma easy3234_0OK : easy3234_0.all quick = true := by decide +kernel

def easy3234_14 : List Short := [
  ⟨![(-1,16),(-1,16),(4,8),(-4,-8),(4,2),(-4,4)],3,⟨19,-142,31,0,1449⟩⟩,
  ⟨![(-1,16),(2,4),(2,4),(4,-1),(4,2),(-4,4)],3,⟨70,-395,122,0,6251⟩⟩,
  ⟨![(-1,16),(-2,32),(-4,1),(-4,-8),(4,2),(-4,4)],3,⟨0,1,0,0,12⟩⟩,
  ⟨![(2,4),(2,4),(-2,32),(-4,-8),(4,2),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(-4,1),(-4,1),(4,2),(-4,4)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-2,-4),(-2,-4),(-2,32),(4,8),(4,2),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,-4),(-2,32),(4,-1),(4,-1),(4,2),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(4,-1),(4,-1),(4,8),(4,8),(4,2),(-4,4)],0,⟨8,0,5,0,300⟩⟩]

lemma easy3234_14OK : easy3234_14.all quick = true := by decide +kernel

def rest3234 : List (I → P) := [![(1,2),(1,2),(4,8),(4,8),(4,2),(-4,4)],
  ![(1,2),(-1,16),(2,4),(2,4),(4,2),(-4,4)],
  ![(1,2),(4,-1),(4,8),(4,8),(4,2),(-4,4)],
  ![(-1,-2),(-1,16),(2,4),(4,8),(4,2),(-4,4)],
  ![(-1,16),(-1,16),(2,4),(-2,-4),(4,2),(-4,4)],
  ![(-1,16),(2,4),(4,8),(-4,1),(4,2),(-4,4)],
  ![(2,4),(2,4),(2,4),(4,8),(4,2),(-4,4)],
  ![(-2,-4),(4,8),(4,8),(4,8),(4,2),(-4,4)]]

lemma r3234 : handles (4,2) (-4,4) := by
  apply combine _ _ (easy3234_0 ++ easy3234_14) rest3234
  · decide +kernel
  · simp only [List.all_append,easy3234_0OK,easy3234_14OK,Bool.and_true]
  · intro y hy
    simp only [rest3234,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ _ d => (validated d w27 certify27).elim
    · exact fun _ _ d => (validated d w56 certify56).elim
    · exact fun _ _ d => (validated d w85 certify85).elim
    · exact fun _ _ d => (validated d w114 certify114).elim
    · exact fun _ _ d => (validated d w136 certify136).elim
    · exact fun _ _ d => (validated d w169 certify169).elim
    · exact fun _ _ d => (validated d w193 certify193).elim
    · exact fun _ _ d => (validated d w219 certify219).elim

/- Internal labels 8 and 11. -/
def easy3235_0 : List Short := [
  ⟨![(1,2),(1,2),(-2,32),(-2,32),(4,2),(-4,-32)],5,⟨0,1,0,0,13⟩⟩,
  ⟨![(1,2),(-2,32),(-2,32),(4,-1),(4,2),(-4,-32)],5,⟨0,1,0,0,13⟩⟩,
  ⟨![(-1,16),(-1,16),(2,4),(-2,32),(4,2),(-4,-32)],5,⟨0,1,0,0,13⟩⟩,
  ⟨![(-2,-4),(-2,32),(-2,32),(4,8),(4,2),(-4,-32)],5,⟨0,1,0,0,13⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(4,-1),(4,2),(-4,-32)],5,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(4,8),(4,8),(4,2),(-4,-32)],5,⟨0,1,0,0,12⟩⟩]

lemma easy3235_0OK : easy3235_0.all quick = true := by decide +kernel

def rest3235 : List (I → P) := []

lemma r3235 : handles (4,2) (-4,-32) := by
  apply combine _ _ (easy3235_0) rest3235
  · decide +kernel
  · exact easy3235_0OK
  · simp [rest3235]

/- Internal labels 9 and 9. -/
def w128 : Certificate :=
  let l15 : Line := ⟨11,![4,4,4,4,4,4],[⟨29,-131,219,1098,12708⟩]⟩
  let l33 : Line := ⟨3,![6,6,6,6,4,4],[⟨10,-928,276,849,8003⟩]⟩
  ⟨1,0,(fun a b e =>
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (1,2) then 1 else
    if a = (-1,16) ∧ b = (4,-16) ∧ e = (4,8) then -2 else 0),
    ![l15,l15,l15,l15,l33,l33]⟩

lemma certify128 : valid ![(-1,16),(-1,16),(-1,16),(-1,16),(4,-16),(4,-16)] w128 = true := by decide +kernel

def easy3333_0 : List Short := [
  ⟨![(1,2),(-1,-2),(-2,32),(-2,32),(4,-16),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(4,8),(4,-16),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,2),(-2,32),(-2,32),(-4,1),(4,-16),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(1,-16),(-1,16),(-2,32),(-2,32),(4,-16),(4,-16)],1,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(-2,32),(-2,32),(4,-1),(4,-16),(4,-16)],3,⟨0,0,1,0,36⟩⟩,
  ⟨![(-1,16),(-2,32),(4,-1),(4,8),(4,-16),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,-4),(-2,32),(-2,32),(4,-16),(4,-16)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(4,8),(4,-16),(4,-16)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(2,-32),(-2,32),(-2,32),(-2,32),(4,-16),(4,-16)],0,⟨7,22,-5,0,364⟩⟩,
  ⟨![(-2,32),(-2,32),(4,-1),(-4,1),(4,-16),(4,-16)],0,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(4,8),(-4,-8),(4,-16),(4,-16)],0,⟨1,0,0,0,33⟩⟩]

lemma easy3333_0OK : easy3333_0.all quick = true := by decide +kernel

def rest3333 : List (I → P) := [![(-1,16),(-1,16),(-1,16),(-1,16),(4,-16),(4,-16)]]

lemma r3333 : handles (4,-16) (4,-16) := by
  apply combine _ _ (easy3333_0) rest3333
  · decide +kernel
  · exact easy3333_0OK
  · intro y hy
    simp only [rest3333,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact fun _ _ d => (validated d w128 certify128).elim

/- Internal labels 9 and 11. -/
def easy3335_0 : List Short := [
  ⟨![(-2,-4),(-2,32),(-2,32),(-2,32),(4,-16),(-4,-32)],5,⟨0,1,0,0,14⟩⟩,
  ⟨![(-2,32),(-2,32),(4,8),(4,8),(4,-16),(-4,-32)],5,⟨0,1,0,0,12⟩⟩]

lemma easy3335_0OK : easy3335_0.all quick = true := by decide +kernel

def rest3335 : List (I → P) := []

lemma r3335 : handles (4,-16) (-4,-32) := by
  apply combine _ _ (easy3335_0) rest3335
  · decide +kernel
  · exact easy3335_0OK
  · simp [rest3335]

/- Internal labels 10 and 10. -/
def w63 : Certificate :=
  let l12 : Line := ⟨8,![4,4,4,4,4,4],[⟨1164,-7053,876,6643,100492⟩]⟩
  let l15 : Line := ⟨13,![4,4,4,4,4,4],[⟨286,-213,84,1367,11099⟩]⟩
  let l16 : Line := ⟨10,![4,4,4,4,4,4],[⟨1362,-4472,2561,8814,156723⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨663,5989,-571,-12320,114296⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨49,-506,59,984,8572⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l12,l15,l16,l21,l34,l34]⟩

lemma certify63 : valid ![(1,2),(-1,16),(2,4),(4,8),(-4,4),(-4,4)] w63 = true := by decide +kernel

def w119 : Certificate :=
  let l14 : Line := ⟨-2,![4,4,4,4,4,4],[⟨643,6188,-615,-12900,114786⟩]⟩
  let l15 : Line := ⟨7,![4,4,4,4,4,4],[⟨2327,-3878,501,7645,94084⟩]⟩
  let l21 : Line := ⟨11,![4,4,4,4,4,4],[⟨330,156,673,3208,32515⟩]⟩
  let l34 : Line := ⟨14,![4,4,4,4,4,4],[⟨242,-469,188,943,10502⟩]⟩
  ⟨1,0,(fun _ _ _ => 0),
    ![l14,l15,l21,l21,l34,l34]⟩

lemma certify119 : valid ![(-1,-2),(-1,16),(4,8),(4,8),(-4,4),(-4,4)] w119 = true := by decide +kernel

def w201 : Certificate :=
  let l16 : Line := ⟨18,![8,8,12,12,8,8],[⟨278,3785,435,-9014,136228⟩]⟩
  let l21 : Line := ⟨26,![8,8,8,8,8,8],[⟨145,-2245,-387,-4710,56388⟩]⟩
  let l34 : Line := ⟨30,![11,11,8,8,8,8],[⟨479,509,-793,-4868,60535⟩]⟩
  ⟨2,0,(fun a b e =>
    if a = (2,4) ∧ b = (4,8) ∧ e = (1,8) then -2 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (2,1) then -2 else
    if a = (2,4) ∧ b = (4,8) ∧ e = (4,-4) then 4 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (1,2) then 4 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-1,16) then -3 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (2,4) then 1 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,-4) then 4 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (-2,32) then -11 else
    if a = (2,4) ∧ b = (-4,4) ∧ e = (4,8) then -3 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (1,2) then 6 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (-1,16) then -2 else
    if a = (4,8) ∧ b = (-4,4) ∧ e = (2,4) then 4 else 0),
    ![l16,l16,l21,l21,l34,l34]⟩

lemma certify201 : valid ![(2,4),(2,4),(4,8),(4,8),(-4,4),(-4,4)] w201 = true := by decide +kernel

def easy3434_0 : List Short := [
  ⟨![(1,2),(1,2),(-1,16),(-1,16),(-4,4),(-4,4)],4,⟨6,-16,3,0,195⟩⟩,
  ⟨![(1,2),(-1,-2),(2,4),(-2,32),(-4,4),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,2),(-1,16),(-1,16),(4,-1),(-4,4),(-4,4)],3,⟨5,-10,2,0,106⟩⟩,
  ⟨![(1,2),(-1,16),(-2,32),(-4,-8),(-4,4),(-4,4)],3,⟨7,22,-5,0,424⟩⟩,
  ⟨![(1,2),(2,4),(-2,32),(-4,1),(-4,4),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(1,-16),(-1,16),(2,4),(-2,32),(-4,4),(-4,4)],3,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,-2),(-2,32),(4,8),(-4,4),(-4,4)],2,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,-2),(-1,16),(-2,-4),(-2,32),(-4,4),(-4,4)],3,⟨1,-1,0,0,35⟩⟩,
  ⟨![(-1,-2),(2,4),(-2,32),(4,-1),(-4,4),(-4,4)],2,⟨1,-1,0,0,38⟩⟩,
  ⟨![(-1,-2),(-2,32),(4,8),(-4,1),(-4,4),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-1,16),(-1,16),(-2,-4),(4,8),(-4,4),(-4,4)],2,⟨32,-122,33,0,1564⟩⟩,
  ⟨![(-1,16),(-1,16),(4,-1),(4,-1),(-4,4),(-4,4)],2,⟨1,-3,1,0,51⟩⟩,
  ⟨![(-1,16),(2,4),(4,-1),(4,8),(-4,4),(-4,4)],2,⟨6,-6,2,0,114⟩⟩,
  ⟨![(-1,16),(-2,-4),(-2,32),(-4,1),(-4,4),(-4,4)],2,⟨1,-1,0,0,35⟩⟩]

lemma easy3434_0OK : easy3434_0.all quick = true := by decide +kernel

def easy3434_14 : List Short := [
  ⟨![(-1,16),(-2,32),(4,-1),(-4,-8),(-4,4),(-4,4)],3,⟨7,22,-5,0,424⟩⟩,
  ⟨![(-1,16),(4,8),(4,8),(-4,1),(-4,4),(-4,4)],3,⟨37,-94,-2,0,950⟩⟩,
  ⟨![(2,4),(2,4),(-2,-4),(-2,32),(-4,4),(-4,4)],3,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(2,-32),(-2,32),(-2,32),(-4,4),(-4,4)],1,⟨0,1,0,0,11⟩⟩,
  ⟨![(2,4),(-2,32),(4,-1),(-4,1),(-4,4),(-4,4)],1,⟨1,-1,0,0,38⟩⟩,
  ⟨![(2,4),(-2,32),(4,8),(-4,-8),(-4,4),(-4,4)],1,⟨1,0,0,0,33⟩⟩,
  ⟨![(-2,32),(-2,32),(-4,-8),(-4,-8),(-4,4),(-4,4)],2,⟨0,1,0,0,12⟩⟩,
  ⟨![(-2,32),(4,8),(-4,1),(-4,1),(-4,4),(-4,4)],0,⟨1,0,0,0,33⟩⟩]

lemma easy3434_14OK : easy3434_14.all quick = true := by decide +kernel

def rest3434 : List (I → P) := [![(1,2),(-1,16),(2,4),(4,8),(-4,4),(-4,4)],
  ![(-1,-2),(-1,16),(4,8),(4,8),(-4,4),(-4,4)],
  ![(2,4),(2,4),(4,8),(4,8),(-4,4),(-4,4)]]

lemma r3434 : handles (-4,4) (-4,4) := by
  apply combine _ _ (easy3434_0 ++ easy3434_14) rest3434
  · decide +kernel
  · simp only [List.all_append,easy3434_0OK,easy3434_14OK,Bool.and_true]
  · intro y hy
    simp only [rest3434,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact fun _ _ d => (validated d w63 certify63).elim
    · exact fun _ _ d => (validated d w119 certify119).elim
    · exact fun _ _ d => (validated d w201 certify201).elim

/- Internal labels 11 and 11. -/


def rest3535 : List (I → P) := []

lemma r3535 : handles (-4,-32) (-4,-32) := by
  apply combine _ _ ([]) rest3535
  · decide +kernel
  · rfl
  · simp [rest3535]

def covered : List (P × P) := [
  ((2,16),(-2,8)),
  ((1,32),(2,-2)),
  ((1,32),(-4,4)),
  ((1,-4),(-1,1)),
  ((-1,1),(-2,-1)),
  ((-1,-8),(4,2)),
  ((2,16),(4,2)),
  ((1,32),(-2,8)),
  ((1,32),(4,2)),
  ((1,32),(2,16)),
  ((2,16),(2,16)),
  ((2,-2),(2,16)),
  ((2,16),(-4,4)),
  ((1,-4),(4,2)),
  ((-2,-1),(4,2)),
  ((2,-2),(2,-2)),
  ((2,-2),(-4,4)),
  ((-4,4),(-4,4)),
  ((1,-4),(4,-16)),
  ((-2,-1),(4,-16)),
  ((-2,8),(-2,8)),
  ((-2,8),(4,2)),
  ((4,2),(4,2)),
  ((1,-4),(1,-4)),
  ((1,-4),(-2,-1)),
  ((-2,-1),(-2,-1)),
  ((4,2),(4,-16)),
  ((1,32),(1,32)),
  ((-1,1),(4,2)),
  ((2,-2),(-2,8)),
  ((2,-2),(4,2)),
  ((-2,8),(-4,4)),
  ((4,2),(-4,4)),
  ((4,2),(-4,-32)),
  ((1,-4),(-1,-8)),
  ((-1,1),(4,-16)),
  ((-1,-8),(-2,-1)),
  ((-1,1),(-1,-8)),
  ((-1,1),(-1,1)),
  ((4,-16),(4,-16)),
  ((-1,-8),(-1,-8)),
  ((-1,-8),(4,-16)),
  ((1,-4),(-4,-32)),
  ((-2,-1),(-4,-32)),
  ((-1,1),(-4,-32)),
  ((-1,-8),(-4,-32)),
  ((4,-16),(-4,-32)),
  ((-4,-32),(-4,-32))]

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 1536 in
set_option maxRecDepth 8192 in
lemma catalogue : Complete := by
  have full : ∀ p q : J, p ≤ q → eligible (last p) (last q) →
      (last p,last q) ∈ covered := by decide +kernel
  have ok : ∀ x ∈ covered, handles x.1 x.2 := by
    intro x hx
    simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r2931
    · exact r2528
    · exact r2534
    · exact r2426
    · exact r2630
    · exact r2732
    · exact r2932
    · exact r2531
    · exact r2532
    · exact r2529
    · exact r2929
    · exact r2829
    · exact r2934
    · exact r2432
    · exact r3032
    · exact r2828
    · exact r2834
    · exact r3434
    · exact r2433
    · exact r3033
    · exact r3131
    · exact r3132
    · exact r3232
    · exact r2424
    · exact r2430
    · exact r3030
    · exact r3233
    · exact r2525
    · exact r2632
    · exact r2831
    · exact r2832
    · exact r3134
    · exact r3234
    · exact r3235
    · exact r2427
    · exact r2633
    · exact r2730
    · exact r2627
    · exact r2626
    · exact r3333
    · exact r2727
    · exact r2733
    · exact r2435
    · exact r3035
    · exact r2635
    · exact r2735
    · exact r3335
    · exact r3535
  intro p q hp he
  exact ok _ (full p q hp he)

end Six

open Finset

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

lemma Frame.twoRows (g : Frame o p) (x : Edge → ℤ) (i : I) :
    (∑ j ∈ ({o,p i} : Edge), row x j) =
      (∑ j, x {o,p j}) + x {o,p i} + rim (fun j k => x {p j,p k}) i := by
  rw [sum_insert (by simpa using g.ne i), sum_singleton, g.atPoint, add_assoc,
    g.total (fun j => x {o,j})]
  rfl

lemma order (o : V) (key : V → ℤ) :
    ∃ (p : I → V), Frame o p ∧ Monotone (fun i => key (p i)) := by
  let s := univ.erase o
  have n : s.card = 6 := by simp [s]
  let e : I ≃ s := (equivFinOfCardEq n).symm
  let lab : I → ℤ := fun i => key (e i).val
  let f : I ≃ s := (Tuple.sort lab).trans e
  refine ⟨fun i => (f i).val, ?_, Tuple.monotone_sort lab⟩
  constructor
  · exact fun _ _ h => f.injective (Subtype.ext h)
  · exact fun i => (mem_erase.mp (f i).property).1.symm
  · intro j hj
    obtain ⟨i,hi⟩ := f.surjective ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩

def flag (A : Finset V) (i : V) : ℤ := if i ∈ A then 1 else 0
lemma flag_sum (A : Finset V) (ha : A.card = 3) : (∑ i, flag A i) = 3 := by
  simp [flag,ha]

lemma flag_sum₂ (A : Finset V) (ha : A.card = 3) (ho : o ∈ A) (g : Frame o p) :
    (∑ i, flag A (p i)) = 2 := by
  have t := flag_sum A ha
  rw [← sum_erase_add _ _ (mem_univ o), ← g.total (flag A)] at t
  have fo : flag A o = 1 := by simp [flag,ho]
  omega

set_option maxHeartbeats 1500000 in
lemma sorted (f : I → ℤ) (t : I → Six.J) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (ht : (∑ i, f i) = 2) (m : Monotone (fun i => 12*f i + (t i).val)) :
    (∀ i, f i = Six.kind i) ∧ t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 4 ≤ t 5 := by
  have b (i j : I) (ij : i ≤ j) : 12*f i + (t i).val ≤ 12*f j + (t j).val := m ij
  have k (i j : I) (ij : i ≤ j) : f i ≤ f j := by
    have := b i j ij
    have l := (t j).isLt
    omega
  have lower : f 3 = 0 := by
    rw [Six.expand] at ht
    have a1 := k 3 4 (by decide)
    have a2 := k 3 5 (by decide)
    have h0 := hf 0
    have h1 := hf 1
    have h2 := hf 2
    have h3 := hf 3
    omega
  have lo (i : I) (hi : i ≤ 3) : f i = 0 := by
    have := k i 3 hi
    have := hf i
    omega
  have a0 := lo 0 (by decide)
  have a1 := lo 1 (by decide)
  have a2 := lo 2 (by decide)
  rw [Six.expand,a0,a1,a2,lower] at ht
  have h4 := hf 4
  have h5 := hf 5
  have a4 : f 4 = 1 := by omega
  have a5 : f 5 = 1 := by omega
  constructor
  · intro i
    fin_cases i
    · exact a0
    · exact a1
    · exact a2
    · exact lower
    · exact a4
    · exact a5
  · have aux (i j : I) (ij : i ≤ j) (eq : f i = f j) : t i ≤ t j := by
      have bound := b i j ij
      rw [eq] at bound
      exact Fin.le_def.mpr (by omega)
    exact ⟨aux 0 1 (by decide) (by omega), aux 1 2 (by decide) (by omega),
      aux 2 3 (by decide) (by omega), aux 4 5 (by decide) (by omega)⟩

def named (r : ℤ) (i : Six.J) : Six.P := if r = 1 then Six.first i else Six.last i

set_option synthInstance.maxSize 1536 in
lemma alphabet (x y : ℤ) (hx : x ∣ 4) (hy : y ∣ 32) :
    ((9:ℤ) ∣ x+y+3*(2*x-2-0) → (x,y) ∈ Six.band 0) ∧
    ((9:ℤ) ∣ x+y+3*(2*x-2-1) → (x,y) ∈ Six.band 1 ∧ ∃ t : Six.J, (x,y) = Six.first t) ∧
    ((9:ℤ) ∣ x+y+3*(2*x-2-2) → (x,y) ∈ Six.band 2 ∧ ∃ t : Six.J, (x,y) = Six.last t) := by
  have table : ∀ i : Fin 9, ∀ j : Fin 65,
      let a := (i.val:ℤ)-4
      let b := (j.val:ℤ)-32
      a ∣ 4 → b ∣ 32 →
      ((9:ℤ) ∣ a+b+3*(2*a-2-0) → (a,b) ∈ Six.band 0) ∧
      ((9:ℤ) ∣ a+b+3*(2*a-2-1) → (a,b) ∈ Six.band 1 ∧ ∃ t : Six.J, (a,b) = Six.first t) ∧
      ((9:ℤ) ∣ a+b+3*(2*a-2-2) → (a,b) ∈ Six.band 2 ∧ ∃ t : Six.J, (a,b) = Six.last t) := by
    decide +kernel
  have bx : x.natAbs ≤ 4 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hx)
  have by' : y.natAbs ≤ 32 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hy)
  let i : Fin 9 := ⟨(x+4).toNat, by omega⟩
  let j : Fin 65 := ⟨(y+32).toNat, by omega⟩
  have ex : (i.val:ℤ)-4 = x := by dsimp [i]; omega
  have ey : (j.val:ℤ)-32 = y := by dsimp [j]; omega
  simpa only [ex,ey] using (table i j (by rwa [ex]) (by rwa [ey]))

lemma labelled {x y r : ℤ} (hx : x ∣ 4) (hy : y ∣ 32) (hr : r = 1 ∨ r = 2)
    (hz : (9:ℤ) ∣ x+y+3*(2*x-2-r)) :
    ∃ t : Six.J, (x,y) = named r t := by
  rcases hr with rfl|rfl
  · exact ((alphabet x y hx hy).2.1 hz).2
  · exact ((alphabet x y hx hy).2.2 hz).2

lemma legal {x y r : ℤ} (hx : x ∣ 4) (hy : y ∣ 32) (hr : r = 0 ∨ r = 1 ∨ r = 2)
    (hz : (9:ℤ) ∣ x+y+3*(2*x-2-r)) :
    (x,y) ∈ Six.band r := by
  rcases hr with rfl|rfl|rfl
  · exact (alphabet x y hx hy).1 hz
  · exact ((alphabet x y hx hy).2.1 hz).1
  · exact ((alphabet x y hx hy).2.2 hz).1

lemma flag01 (A : Finset V) (i : V) : flag A i = 0 ∨ flag A i = 1 := by
  by_cases h : i ∈ A <;> simp [flag,h]

lemma flag_kind (A : Finset V) (f : ∀ i, flag A (p i) = Six.kind i) (i : I) :
    p i ∈ A ↔ 4 ≤ i.val := by
  have := f i
  by_cases ha : p i ∈ A <;> simp [flag,ha,Six.kind] at this ⊢ <;> exact this

lemma fixStar (ready : Six.Complete) (b : I → Six.P) (u v : Six.W) (t : I → Six.J)
    (labels : ∀ i, b i = named (1+Six.kind i) (t i))
    (p01 : t 0 ≤ t 1) (p12 : t 1 ≤ t 2) (p23 : t 2 ≤ t 3) (p45 : t 4 ≤ t 5)
    (hs : (∑ i, Six.h (b i)) = 36) (d : Six.Config b u v)
    (he : Six.eligible (b 4) (b 5)) : b = Six.standard := by
  let c : I → Six.P :=
    ![Six.first (t 0),Six.first (t 1),Six.first (t 2),Six.first (t 3),Six.last (t 4),Six.last (t 5)]
  have eq : b = c := by
    funext i
    rw [labels]
    fin_cases i <;> rfl
  rw [Six.expand,eq] at hs
  rw [eq] at d he ⊢
  exact ready (t 4) (t 5) p45 he (t 0) (t 1) p01 (t 2) p12 (t 3) p23 hs u v d

def starOK (A : Finset V) (b : Edge → Six.P) (o : V) :=
  ∀ j : V, o ≠ j → b {o,j} = if j ∈ A then (4,2) else (2,4)

def checked (A : Finset V) (b : Edge → Six.P) (o : V) :=
  ∀ i j : V, i ∈ A → j ∈ A → o ≠ i → o ≠ j → i ≠ j → Six.eligible (b {o,i}) (b {o,j})

lemma finishStar (A : Finset V) (b : Edge → Six.P) (g : Frame o p)
    (f : ∀ i, flag A (p i) = Six.kind i)
    (hc : (fun i => b {o,p i}) = Six.standard) : starOK A b o := by
  intro j hj
  obtain ⟨i,rfl⟩ := g.all j hj.symm
  have h : b {o,p i} = Six.standard i := congrFun hc i
  simp only [h, flag_kind A f]
  fin_cases i <;> decide +kernel

lemma swapEligible {p q : Six.P} (he : Six.eligible p q) : Six.eligible q p := by
  rcases he with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

lemma force (A : Finset V) (b : Edge → Six.P) (ha : A.card = 3)
    (good : ∀ o ∈ A, checked A b o → starOK A b o) :
    ∀ o ∈ A, starOK A b o := by
  have lift (o : V) (ho : o ∈ A) (i j : V) (hi : i ∈ A) (hj : j ∈ A)
      (oi : o ≠ i) (oj : o ≠ j) (ij : i ≠ j)
      (he : Six.eligible (b {o,i}) (b {o,j})) : starOK A b o := by
    have e : ({o,i,j} : Edge) = A := eq_of_subset_of_card_le
      (by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> assumption) (by simp [ha,oi,oj,ij])
    apply good o ho
    intro x y hx hy ox oy xy
    rw [← e] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | contradiction | exact he | exact swapEligible he
  intro o ho
  apply good o ho
  intro i j hi hj oi oj ij
  by_cases eq : Six.blue (b {o,i}) = Six.blue (b {o,j})
  · exact Or.inr (Or.inr eq)
  by_cases ei : Six.blue (b {i,o}) = Six.blue (b {i,j})
  · have hh := lift i hi o j ho hj oi.symm ij oj (Or.inr (Or.inr ei)) o oi.symm
    simp only [pair_comm i o, ho, ite_true] at hh
    exact Or.inl hh
  · have ej : Six.blue (b {j,o}) = Six.blue (b {j,i}) := by
      rw [pair_comm j o, pair_comm j i]
      rw [pair_comm i o] at ei
      cases h1 : Six.blue (b {o,i}) <;> cases h2 : Six.blue (b {o,j}) <;>
        cases h3 : Six.blue (b {i,j}) <;> simp [h1,h2,h3] at eq ei ⊢
    have hh := lift j hj o i ho hi oj.symm ij.symm oi (Or.inr (Or.inr ej)) o oj.symm
    simp only [pair_comm j o, ho, ite_true] at hh
    exact Or.inr (Or.inl hh)

set_option maxHeartbeats 3200000 in
lemma centre (ready : Six.Complete) : ∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
let E := (Finset.univ : Finset (Fin 7)).powersetCard 2
let a := fun i : Fin 7 => if i ∈ A then (1:ℤ) else 0
let m := (A.card : ℤ)
let r := fun e : Finset (Fin 7) => ∑ i ∈ e, a i
let h := fun e => x e + y e
let k := fun e => 4 / x e - 32 / y e
let rows := fun (f : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) =>
  ∑ i ∈ e, ∑ j ∈ Finset.univ.erase i, f {i,j}
A.card = 3 →
(∀ e ∈ E, x e ∣ 4 ∧ y e ∣ 32 ∧ (9:ℤ) ∣ h e + 3*(2*x e-2-r e)) →
(∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i, h {i,j}) = 54-9*a i-3*m) →
(∑ e ∈ E, x e) = 42 → (∑ e ∈ E, k e) = -36-27*m →
(∀ e ∈ E, ∃ z w : Fin 7 → ℤ,
  (∀ i ∈ eᶜ, z i ∣ 8 ∧ w i ∣ 16 ∧
     z i + w i = (∑ t ∈ (insert i e).powersetCard 2, h t)-18+3*r (insert i e)) ∧
  (∑ i ∈ eᶜ, z i) = x e + h e + rows x e - 17 - m + r e ∧
  (∑ i ∈ eᶜ, (8 / z i - 16 / w i)) = k e + rows k e + 21 + 9*m + 18*r e) →
  ∀ o ∈ A, starOK A (fun e => (x e,y e)) o := by
  intro A x y E a m r h k rows ha types sums sumx sumk test
  apply force _ _ ha
  intro o ho useful
  let b := fun e => (x e,y e)
  have me : m = 3 := by simp [m,ha]
  have fo : flag A o = 1 := by simp [flag,ho]
  have lab (j : V) : ∃ t : Six.J, o ≠ j → b {o,j} = named (1 + flag A j) t := by
    by_cases hj : o = j
    · exact ⟨0,fun h => (h hj).elim⟩
    obtain ⟨hx,hy,hz⟩ := types _ (pair_mem hj)
    have rr : r {o,j} = 1 + flag A j := by
      simp only [r,sum_insert (show o ∉ ({j} : Edge) by simpa using hj),sum_singleton]
      exact congrArg (· + flag A j) fo
    rw [rr] at hz
    have := flag01 A j
    obtain ⟨w, hw⟩ := labelled hx hy (r := 1 + flag A j) (by omega) hz
    exact ⟨w,fun _ => hw⟩
  choose t labels using lab
  obtain ⟨p,g,mono⟩ := order o (fun j => 12*flag A j + (t j).val)
  obtain ⟨f,p01,p12,p23,p45⟩ := sorted (fun i => flag A (p i)) (fun i => t (p i))
      (fun i => flag01 A (p i)) (flag_sum₂ A ha ho g) mono
  have namedSp (i : I) : b {o,p i} = named (1 + Six.kind i) (t (p i)) := by
    rw [← f]
    exact labels _ (g.ne i)
  have eligible := useful (p 4) (p 5) ((flag_kind A f 4).mpr (by decide))
    ((flag_kind A f 5).mpr (by decide)) (g.ne 4) (g.ne 5) (g.inj.ne (by decide))
  let X := fun i => x {o,p i}
  let Y := fun i => y {o,p i}
  let U := fun i j => x {p i,p j}
  let V := fun i j => y {p i,p j}
  let H := fun i => h {o,p i}
  let K := fun i => k {o,p i}
  let J := fun i j => h {p i,p j}
  let L := fun i j => k {p i,p j}
  have spoke (i : I) : r {o,p i} = 1 + Six.kind i := by
    simp only [r,sum_insert (show o ∉ ({p i} : Edge) by simpa using g.ne i),sum_singleton]
    change flag A o + flag A (p i) = _
    rw [fo,f]
  have within (i j : I) (hne : i ≠ j) :
      (U i j,V i j) ∈ Six.pool i j ∧ U i j = U j i ∧ V i j = V j i := by
    have hn := g.inj.ne hne
    obtain ⟨hx,hy,hz⟩ := types _ (pair_mem hn)
    have rr : r {p i,p j} = Six.kind i + Six.kind j := by
      simp only [r,sum_insert (show p i ∉ ({p j} : Edge) by simpa using hn),sum_singleton]
      change flag A (p i) + flag A (p j) = _
      rw [f,f]
    rw [rr] at hz
    have h1 := flag01 A (p i)
    have h2 := flag01 A (p j)
    rw [f] at h1 h2
    exact ⟨legal hx hy (r := Six.kind i + Six.kind j) (by omega) hz,
      congrArg x (Finset.pair_comm _ _), congrArg y (Finset.pair_comm _ _)⟩
  have s0 : ∑ i, H i = 36 := by
    rw [show (∑ i, H i) = row h o from g.total (fun j => h {o,j})]
    simpa [row,a,ho,me] using sums o
  have sn (i : I) : H i + rim J i = 45 - 9*Six.kind i := by
    rw [show H i + rim J i = row h (p i) from (g.atPoint h i).symm]
    have s : row h (p i) = 54 - 9*flag A (p i) - 3*m := sums (p i)
    rw [s,f,me]; ring
  have tx : (∑ i, (2*X i + rim U i)) = 84 := (g.aggregate x).trans (by rw [sumx]; decide)
  have tk : (∑ i, (2*K i + rim L i)) = -234 := (g.aggregate k).trans (by rw [sumk,me]; decide)
  have tests (i : Spoke.I) : ∃ z w : Spoke.I → ℤ,
      (∀ j ∈ Finset.univ.erase i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = H i + H j + J i j + Six.shift i j) ∧
      (∑ j ∈ Finset.univ.erase i, z j) = 2*X i + H i + (∑ j, X j) + rim U i - 19 + Six.kind i ∧
      (∑ j ∈ Finset.univ.erase i, (8 / z j - 16 / w j)) =
        2*K i + (∑ j, K j) + rim L i + 66 + 18*Six.kind i := by
    obtain ⟨z,w,hzw,eq1,eq2⟩ := test _ (pair_mem (g.ne i))
    refine ⟨fun j => z (p j), fun j => w (p j), ?_, ?_, ?_⟩
    · intro j hj
      have hji := g.inj.ne (Finset.mem_erase.mp hj).1
      have hjo := (g.ne j).symm
      obtain ⟨h1,h2,h3⟩ := hzw (p j) (by simp [hjo,hji])
      have rr : r (insert (p j) {o,p i}) = 1 + Six.kind i + Six.kind j := by
        have hne := g.ne i
        simp only [r, sum_insert (show p j ∉ ({o,p i} : Edge) by simp [hjo,hji]),
          sum_insert (show o ∉ ({p i} : Edge) by simpa using hne),sum_singleton]
        change flag A (p j) + (flag A o + flag A (p i)) = _
        rw [f,f,fo]; ring
      rw [tri (g.ne i) (g.ne j) hji.symm, rr] at h3
      exact ⟨h1, h2, h3.trans (by unfold H J Six.shift; ring)⟩
    · rw [g.without i z, eq1, me, spoke]
      have r1 : rows x {o,p i} = (∑ j, X j) + X i + rim U i := g.twoRows x i
      rw [r1]
      change X i + H i + _ - 17 - 3 + (1 + Six.kind i) = _
      ring
    · rw [g.without i (fun j => 8 / z j - 16 / w j), eq2, me, spoke]
      have r2 : rows k {o,p i} = (∑ j, K j) + K i + rim L i := g.twoRows k i
      rw [r2]
      change K i + _ + 21 + 9 * 3 + 18 * (1 + Six.kind i) = _
      ring
  exact finishStar A b g f (fixStar ready (fun i => b {o,p i}) U V (fun i => t (p i))
    namedSp p01 p12 p23 p45 s0 ⟨within,sn,tx,tk,tests⟩ eligible)

/- The linear bound below is sharp on every edge of the canonical
   assignment. Among unmarked pairs only (4,32) would violate it.
   That label makes a triangle through a marked vertex too large. -/
def bound (A e : Edge) : ℤ := 12 + if e ⊆ A then 6 else 0
def tight (A : Edge) (x y : Edge → ℤ) (e : Edge) : Prop :=
  3*x e + (x e + y e) ≤ bound A e ∧
  (3*x e + (x e + y e) = bound A e → (3:ℤ) ∣ x e - 2^(e ∩ A).card)

lemma onMark (A : Edge) (x y : Edge → ℤ) (i j : V) (ne : i ≠ j) (hi : i ∈ A)
    (hs : starOK A (fun e => (x e,y e)) i) : tight A x y {i,j} := by
  have b : (x {i,j},y {i,j}) = if j ∈ A then (4,2) else (2,4) := hs j ne
  have sub : ({i,j} : Edge) ⊆ A ↔ j ∈ A := by
    constructor
    · exact fun h => h (by simp)
    · intro hj z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
  by_cases hj : j ∈ A
  · have e := sub.mpr hj
    simp only [hj,ite_true,Prod.mk.injEq] at b
    simp [tight,bound,b.1,b.2,e,ne]
  · have e := mt sub.mp hj
    have eq : ({i,j} : Edge) ∩ A = {i} := by
      ext z
      simp [mem_inter]
      grind
    simp only [hj,ite_false,Prod.mk.injEq] at b
    simp [tight,bound,b.1,b.2,e,eq]

lemma away (A : Edge) (x y : Edge → ℤ) (i j : V) (hi : i ∉ A) (hj : j ∉ A)
    (ht : (x {i,j},y {i,j}) ∈ Six.band 0)
    (small : x {i,j} + y {i,j} ≤ 27) : tight A x y {i,j} := by
  have sub : ¬ ({i,j} : Edge) ⊆ A := fun h => hi (h (by simp))
  have eq : ({i,j} : Edge) ∩ A = ∅ := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    rintro ⟨h,hz⟩
    rcases h with rfl|rfl <;> contradiction
  have table : ∀ e ∈ Six.band 0, e.1 + e.2 ≤ 27 →
      3*e.1 + (e.1 + e.2) ≤ 12 ∧
      (3*e.1 + (e.1 + e.2) = 12 → (3:ℤ) ∣ e.1 - 1) := by decide +kernel
  simpa only [tight, bound, sub, ite_false, add_zero, eq,card_empty,pow_zero] using
    table _ ht small

lemma budget_sum (A : Edge) (ha : A.card = 3) : (∑ e ∈ E, bound A e) = 270 := by
  have eq : E.filter (· ⊆ A) = A.powersetCard 2 := by
    ext s
    simp [E,mem_powersetCard,and_comm]
  unfold bound
  rw [sum_add_distrib,← sum_filter,eq]
  rw [sum_const,sum_const,card_powersetCard,card_powersetCard,ha]
  decide

lemma intersect (z w : ℤ) (hz : z ∣ 8) (hw : w ∣ 16) : z+w ≤ 24 := by
  have bz : z.natAbs ≤ 8 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hz)
  have bw : w.natAbs ≤ 16 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hw)
  omega

set_option maxHeartbeats 2600000 in
lemma conclude (ready : Six.Complete) : ∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
let E := (Finset.univ : Finset (Fin 7)).powersetCard 2
let a := fun i : Fin 7 => if i ∈ A then (1:ℤ) else 0
let m := (A.card : ℤ)
let r := fun e : Finset (Fin 7) => ∑ i ∈ e, a i
let h := fun e => x e + y e
let k := fun e => 4 / x e - 32 / y e
let rows := fun (f : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) =>
  ∑ i ∈ e, ∑ j ∈ Finset.univ.erase i, f {i,j}
A.card = 3 →
(∀ e ∈ E, x e ∣ 4 ∧ y e ∣ 32 ∧ (9:ℤ) ∣ h e + 3*(2*x e-2-r e)) →
(∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i, h {i,j}) = 54-9*a i-3*m) →
(∑ e ∈ E, x e) = 42 → (∑ e ∈ E, k e) = -36-27*m →
(∀ e ∈ E, ∃ z w : Fin 7 → ℤ,
  (∀ i ∈ eᶜ, z i ∣ 8 ∧ w i ∣ 16 ∧
     z i + w i = (∑ t ∈ (insert i e).powersetCard 2, h t)-18+3*r (insert i e)) ∧
  (∑ i ∈ eᶜ, z i) = x e + h e + rows x e - 17 - m + r e ∧
  (∑ i ∈ eᶜ, (8 / z i - 16 / w i)) = k e + rows k e + 21 + 9*m + 18*r e) →
(∃ e ∈ E, ¬ (3:ℤ) ∣ x e - 2^(e ∩ A).card) → False := by
  intro A x y E a m r h k rows ha types sums sumx sumk test bad
  have mk := centre ready A x y ha types sums sumx sumk test
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < A.card by omega)
  have all (e : Edge) (he : e ∈ E) : tight A x y e := by
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    by_cases hi : i ∈ A
    · exact onMark A x y i j ne hi (mk i hi)
    by_cases hj : j ∈ A
    · rw [pair_comm]
      exact onMark A x y j i ne.symm hj (mk j hj)
    have oi : o ≠ i := fun e => hi (e ▸ ho)
    have oj : o ≠ j := fun e => hj (e ▸ ho)
    obtain ⟨hx,hy,hz⟩ := types _ he
    have rr : r {i,j} = 0 := by simp [r,a,hi,hj]
    rw [rr] at hz
    refine away A x y i j hi hj ((alphabet _ _ hx hy).1 hz) ?_
    have six (t : V) (ht : t ∉ A) (hot : o ≠ t) : h {t,o} = 6 := by
      have b : (x {o,t},y {o,t}) = if t ∈ A then (4,2) else (2,4) := mk o ho t hot
      simp only [ht,ite_false,Prod.mk.injEq] at b
      rw [pair_comm]
      unfold h
      rw [b.1,b.2]
      decide
    obtain ⟨z,w,tr,_,_⟩ := test _ he
    obtain ⟨hz,hw,eq⟩ := tr o (by simp [oi,oj])
    have ra : r (insert o {i,j}) = 1 := by simp [r,a,ho,hi,hj]
    rw [tri ne oi.symm oj.symm,six i hi oi,six j hj oj,ra] at eq
    have := intersect _ _ hz hw
    change h {i,j} ≤ 27
    omega
  have hm : m = 3 := by simp [m,ha]
  have sumh : (∑ e ∈ E, h e) = 144 := by
    have s : (∑ i, row h i) = ∑ i, (54 - 9*flag A i - 3*m) :=
      sum_congr rfl fun i _ => sums i
    rw [count_twice,sum_sub_distrib,sum_sub_distrib,← mul_sum,flag_sum A ha,hm] at s
    have s1 : (∑ _i : V, (54:ℤ)) = 378 := by decide +kernel
    have s2 : (∑ _i : V, (3:ℤ)*3) = 63 := by decide +kernel
    rw [s1,s2] at s
    exact show (∑ e ∈ Spoke.E, h e) = 144 by omega
  have ss : (∑ e ∈ E, (3*x e + h e)) = ∑ e ∈ E, bound A e := by
    rw [sum_add_distrib,← mul_sum,sumx,sumh,budget_sum A ha]
    decide
  have equality := (sum_eq_sum_iff_of_le (s := E) (f := fun e => 3*x e + h e)
    (g := bound A) (fun e he => (all e he).1)).mp ss
  obtain ⟨e,he,hbad⟩ := bad
  exact hbad ((all e he).2 (equality e he))

end Spoke


theorem OG.S1d9bcc2ac04d0650553e69d766e119ba : ∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
let E := (Finset.univ : Finset (Fin 7)).powersetCard 2
let a := fun i : Fin 7 => if i ∈ A then (1:ℤ) else 0
let m := (A.card : ℤ)
let r := fun e : Finset (Fin 7) => ∑ i ∈ e, a i
let h := fun e => x e + y e
let k := fun e => 4 / x e - 32 / y e
let rows := fun (f : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) =>
  ∑ i ∈ e, ∑ j ∈ Finset.univ.erase i, f {i,j}
A.card = 3 →
(∀ e ∈ E, x e ∣ 4 ∧ y e ∣ 32 ∧ (9:ℤ) ∣ h e + 3*(2*x e-2-r e)) →
(∀ i : Fin 7, (∑ j ∈ Finset.univ.erase i, h {i,j}) = 54-9*a i-3*m) →
(∑ e ∈ E, x e) = 42 → (∑ e ∈ E, k e) = -36-27*m →
(∀ e ∈ E, ∃ z w : Fin 7 → ℤ,
  (∀ i ∈ eᶜ, z i ∣ 8 ∧ w i ∣ 16 ∧
     z i + w i = (∑ t ∈ (insert i e).powersetCard 2, h t)-18+3*r (insert i e)) ∧
  (∑ i ∈ eᶜ, z i) = x e + h e + rows x e - 17 - m + r e ∧
  (∑ i ∈ eᶜ, (8 / z i - 16 / w i)) = k e + rows k e + 21 + 9*m + 18*r e) →
(∃ e ∈ E, ¬ (3:ℤ) ∣ x e - 2^(e ∩ A).card) → False := Spoke.conclude Six.catalogue
