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

/- On a seven-vertex ground set we retain just the incidence data.
   Five one-dimensional sum tests reduce the 330 possible singleton
   multisets to 31. Four more violate the minimum sum at a vertex,
   and two would require a three-edge graph with all degrees divisible
   by three. Sort the vertices once. Each remaining child is a finite problem on
   symmetric edge labels. It can choose its five triangle witnesses
   independently at each edge, which only relaxes the hypothesis. -/
namespace Divisor
open Finset
abbrev V := Fin 7
abbrev J := Fin 5
abbrev P := ℤ × ℤ
abbrev Edge := Finset V
abbrev E := (univ : Finset V).powersetCard 2
def row (x : Edge → ℤ) (i : V) := ∑ j ∈ univ.erase i, x {i,j}
def labels : J → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
def edges : List P := [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)]
def H (e : P) := e.1+e.2
def K (e : P) := 4/e.1-32/e.2
def D (e : P) := 2/e.1-64/e.2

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

lemma singles (x y : ℤ) (hx : x = 1 ∨ x = -2) (hy : y ∣ 64)
    (hz : (9:ℤ) ∣ 4*x+y-3) : ∃ t : J, (x,y) = labels t := by
  have ty : y.natAbs ≤ 64 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hy)
  let i : Fin 129 := ⟨(y+64).toNat, by omega⟩
  have eq : (i.val:ℤ)-64 = y := by dsimp [i]; omega
  have ht : ∀ i : Fin 129, let b := (i.val:ℤ) - 64
      b ∣ 64 → ((9:ℤ) ∣ 4*1+b-3 → ∃ t : J, (1,b) = labels t) ∧
        ((9:ℤ) ∣ 4*(-2)+b-3 → ∃ t : J, (-2,b) = labels t) := by decide +kernel
  have q := ht i (by rwa [eq])
  rw [eq] at q
  rcases hx with rfl|rfl
  · exact q.1 hz
  · exact q.2 hz

set_option synthInstance.maxSize 512 in
lemma pairs (x y : ℤ) (hx : x ∣ 4) (hy : y ∣ 32)
    (hz : (9:ℤ) ∣ 7*x+y-6) : (x,y) ∈ edges := by
  have table : ∀ i : Fin 9, ∀ j : Fin 65,
      let a := (i.val:ℤ)-4
      let b := (j.val:ℤ)-32
      a ∣ 4 → b ∣ 32 → (9:ℤ) ∣ 7*a+b-6 → (a,b) ∈ edges := by decide +kernel
  have bx : x.natAbs ≤ 4 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hx)
  have by' : y.natAbs ≤ 32 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hy)
  let i : Fin 9 := ⟨(x+4).toNat, by omega⟩
  let j : Fin 65 := ⟨(y+32).toNat, by omega⟩
  have ex : (i.val:ℤ)-4 = x := by dsimp [i]; omega
  have ey : (j.val:ℤ)-32 = y := by dsimp [j]; omega
  simpa only [ex,ey] using (table i j (by rwa [ex]) (by rwa [ey]) (by rwa [ex,ey]))

def add (l : List ℤ) (s : ℕ) : ℕ :=
  l.foldr (fun q b => (s <<< q.toNat) ||| b) 0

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

def sums (l : List ℤ) : ℕ → ℕ
  | 0 => 1
  | n+1 => add l (sums l n)

lemma included {α : Type} (l : List ℤ) (f : α → ℤ) (s : Finset α)
    (mem : ∀ a ∈ s, f a ∈ l) (nonneg : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ ∑ a ∈ s, f a ∧ (sums l s.card).testBit (∑ a ∈ s, f a).toNat = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sums]
  | @insert a s ha ih =>
    obtain ⟨hn,hb⟩ := ih (fun x hx => mem x (mem_insert_of_mem hx))
    have ma := mem a (mem_insert_self _ _)
    have h := nonneg _ ma
    rw [sum_insert ha,card_insert_of_notMem ha,sums]
    refine ⟨by omega,?_⟩
    rw [show (f a + ∑ x ∈ s, f x).toNat = (∑ x ∈ s, f x).toNat + (f a).toNat by omega]
    exact add_hit hb l ma

structure Weight where
  x : ℤ
  h : ℤ
  k : ℤ
  off : ℤ

def codes : List Weight := [⟨14,1,2,64⟩,⟨11,1,-3,97⟩,⟨36,7,19,477⟩,
  ⟨95,18,18,743⟩,⟨226,95,-77,3130⟩]

def eval (w : Weight) (p : P) := w.x*p.1 + w.h*H p + w.k*K p + w.off
def pool (w : Weight) := edges.map (eval w)
def project (w : Weight) (x h k : ℤ) := w.x*x + w.h*h + w.k*k + 21*w.off
def possible (x h k : ℤ) : Bool := codes.all fun w =>
  let t := project w x h k
  decide (0 ≤ t) && (sums (pool w) 21).testBit t.toNat

lemma project_hit (p : Edge → P) (hp : ∀ e ∈ E, p e ∈ edges) :
    possible (∑ e ∈ E, (p e).1) (∑ e ∈ E, H (p e)) (∑ e ∈ E, K (p e)) = true := by
  have hn : ∀ w ∈ codes, ∀ t ∈ pool w, 0 ≤ t := by decide +kernel
  apply List.all_eq_true.mpr
  intro w hw
  have ec : E.card = 21 := by decide +kernel
  have ht := included (pool w) (fun e => eval w (p e)) E
    (fun e he => List.mem_map.mpr ⟨p e,hp e he,rfl⟩) (hn w hw)
  have he : (∑ e ∈ E, eval w (p e)) =
      project w (∑ e ∈ E, (p e).1) (∑ e ∈ E, H (p e)) (∑ e ∈ E, K (p e)) := by
    simp only [eval,project,sum_add_distrib,← mul_sum,sum_const,ec,nsmul_eq_mul,Nat.cast_ofNat]
  rw [he,ec] at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ht

/- An edge is marked when its height is 3 modulo 9. Both the marked
   graph and its complement have degrees divisible by three. Neither
   can have exactly three edges, since each endpoint of an edge would
   have degree at least three while the two degrees sum to at most four. -/
def mark (e : P) : ℤ := if H e % 9 = 3 then 1 else 0

lemma row_as_sum (f : Edge → ℤ) (i : V) :
    row f i = ∑ e ∈ E, if i ∈ e then f e else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun j _ => ({i,j} : Edge))
  · intro j hj
    exact mem_filter.mpr ⟨pair_mem (mem_erase.mp hj).1.symm,by simp⟩
  · intro j hj k _ eq
    have m : j ∈ ({i,k} : Edge) := by rw [← eq]; simp
    simpa [(mem_erase.mp hj).1] using m
  · intro e he
    obtain ⟨hm,hi⟩ := mem_filter.mp he
    obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hm).2
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨k,by simp [Ne.symm hjk],rfl⟩
    · exact ⟨j,by simp [hjk],pair_comm _ _⟩
  · intros; rfl

lemma not_three (f : Edge → ℤ) (bin : ∀ e ∈ E, f e = 0 ∨ f e = 1)
    (deg : ∀ i, (3:ℤ) ∣ row f i) : (∑ e ∈ E, f e) ≠ 3 := by
  intro eq
  have someEdge : ∃ e ∈ E, f e = 1 := by
    by_contra! h
    have z := sum_eq_zero (s := E) (f := f) fun e he => (bin e he).resolve_right (h e he)
    omega
  obtain ⟨e,he,hf⟩ := someEdge
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  have nonneg (e : Edge) (he : e ∈ E) : 0 ≤ f e := by have := bin e he; omega
  have atLeast (v : V) (hv : v ∈ ({i,j} : Edge)) : 3 ≤ row f v := by
    have bd : (if v ∈ ({i,j} : Edge) then f {i,j} else 0) ≤ row f v := by
      rw [row_as_sum]
      apply single_le_sum (f := fun e => if v ∈ e then f e else 0) _ he
      intro e he
      split
      · exact nonneg _ he
      · exact le_rfl
    simp only [hv,ite_true,hf] at bd
    have := deg v
    omega
  have cover : row f i + row f j ≤ (∑ e ∈ E, f e) + 1 := by
    have count : (∑ e ∈ E, if e = {i,j} then (1:ℤ) else 0) = 1 := by simp [he]
    rw [row_as_sum,row_as_sum,← count,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro e mem
    have h := bin e mem
    by_cases h1 : i ∈ e
    · by_cases h2 : j ∈ e
      · have ge : ({i,j} : Edge) = e := eq_of_subset_of_card_le
          (by
            intro u hu
            simp only [mem_insert,mem_singleton] at hu
            rcases hu with rfl|rfl <;> assumption)
          (by rw [(mem_powersetCard.mp mem).2];simp [ne])
        simp only [ge.symm,ite_true,hf]; omega
      · simp only [h1,h2,ite_true,ite_false]; split <;> omega
    · simp only [h1,ite_false]; split <;> split <;> omega
  have := atLeast i (by simp)
  have := atLeast j (by simp)
  omega

lemma degree (p : Edge → P) (hp : ∀ e ∈ E, p e ∈ edges)
    (hh : ∀ i, (9:ℤ) ∣ row (fun e => H (p e)) i) :
    let m := ∑ e ∈ E, mark (p e)
    0 ≤ m ∧ m ≤ 21 ∧ m ≠ 3 ∧ m ≠ 18 := by
  let f := fun e => mark (p e)
  have f01 : ∀ e ∈ E, f e = 0 ∨ f e = 1 := by
    intro e _
    unfold f mark
    split <;> simp
  have fdiv (i : V) : (3:ℤ) ∣ row f i := by
    have ms : ∀ e ∈ edges, (9:ℤ) ∣ H e - 3*mark e := by decide +kernel
    have d : (9:ℤ) ∣ ∑ j ∈ univ.erase i, (H (p {i,j}) - 3*f {i,j}) :=
      Finset.dvd_sum fun j hj => ms _ (hp _ (pair_mem (mem_erase.mp hj).1.symm))
    rw [sum_sub_distrib,← mul_sum] at d
    have t := hh i
    have d' : (9:ℤ) ∣ row (fun e => H (p e)) i - 3 * row f i := d
    have dt : (9:ℤ) ∣ 3 * row f i := by simpa using dvd_sub t d'
    omega
  let g := fun e => 1-f e
  have g01 : ∀ e ∈ E, g e = 0 ∨ g e = 1 := by
    intro e he
    unfold g
    have := f01 e he
    omega
  have gdiv (i : V) : (3:ℤ) ∣ row g i := by
    have e : row g i = 6 - row f i := by simp [g,row,sum_sub_distrib]
    have := fdiv i
    omega
  have e : (∑ e ∈ E, g e) = 21 - ∑ e ∈ E, f e := by
    have ec : E.card = 21 := by decide +kernel
    simp only [g,sum_sub_distrib,sum_const,ec,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  have low : 0 ≤ ∑ e ∈ E, f e := sum_nonneg fun e he => by have := f01 e he; omega
  have up : 0 ≤ ∑ e ∈ E, g e := sum_nonneg fun e he => by have := g01 e he; omega
  have mn := not_three f f01 fdiv
  have mx := not_three g g01 gdiv
  change 0 ≤ (∑ e ∈ E, f e) ∧ (∑ e ∈ E, f e) ≤ 21 ∧
    (∑ e ∈ E, f e) ≠ 3 ∧ (∑ e ∈ E, f e) ≠ 18
  omega

structure Charge where
  x : ℤ
  h : ℤ
  k : ℤ
  m : ℤ
  off : ℤ

def costs : List Charge :=
  [⟨3,-1,1,12,24⟩,⟨2,-2,-2,-43,70⟩,⟨-18,-4,-7,14,270⟩,⟨0,0,1,12,18⟩,
   ⟨13,0,-3,-51,148⟩,⟨-254,-14,267,-186,8746⟩,⟨-318,655,-626,-272,22854⟩]

def cost (w : Charge) (p : P) := w.x*p.1 + w.h*H p + w.k*K p + w.m*mark p + w.off
def charges (w : Charge) := edges.map (cost w)
def charge (w : Charge) (x h k m : ℤ) := w.x*x + w.h*h + w.k*k + w.m*m + 21*w.off
def consistent (x h k m : ℤ) : Bool := costs.all fun w =>
  let t := charge w x h k m
  decide (0 ≤ t) && (sums (charges w) 21).testBit t.toNat

lemma charged_hit (p : Edge → P) (hp : ∀ e ∈ E, p e ∈ edges) :
    consistent (∑ e ∈ E, (p e).1) (∑ e ∈ E, H (p e)) (∑ e ∈ E, K (p e)) (∑ e ∈ E, mark (p e)) = true := by
  have hn : ∀ w ∈ costs, ∀ t ∈ charges w, 0 ≤ t := by decide +kernel
  apply List.all_eq_true.mpr
  intro w hw
  have ec : E.card = 21 := by decide +kernel
  have ht := included (charges w) (fun e => cost w (p e)) E
    (fun e he => List.mem_map.mpr ⟨p e,hp e he,rfl⟩) (hn w hw)
  have he : (∑ e ∈ E, cost w (p e)) =
      charge w (∑ e ∈ E, (p e).1) (∑ e ∈ E, H (p e)) (∑ e ∈ E, K (p e)) (∑ e ∈ E, mark (p e)) := by
    simp only [cost,charge,sum_add_distrib,← mul_sum,sum_const,ec,nsmul_eq_mul,Nat.cast_ofNat]
  rw [he,ec] at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ht

def notExtreme (x h k : ℤ) := ¬ (x = 15 ∧ h = 0 ∧ k = 612) ∧ ¬ (x = 15 ∧ h = 90 ∧ k = -414)
instance (x h k : ℤ) : Decidable (notExtreme x h k) := by unfold notExtreme; infer_instance

set_option maxHeartbeats 2400000 in
lemma avoid (p : Edge → P) (hp : ∀ e ∈ E, p e ∈ edges)
    (hh : ∀ i, (9:ℤ) ∣ row (fun e => H (p e)) i) :
    notExtreme (∑ e ∈ E, (p e).1) (∑ e ∈ E, H (p e)) (∑ e ∈ E, K (p e)) := by
  obtain ⟨lo,hi,n3,n18⟩ := degree p hp hh
  have t := charged_hit p hp
  let m : Fin 22 := ⟨(∑ e ∈ E, mark (p e)).toNat, by omega⟩
  have hm : (m.val : ℤ) = ∑ e ∈ E, mark (p e) := by dsimp [m]; omega
  have first : ∀ i : Fin 22, consistent 15 0 612 i.val = true → (i.val:ℤ) = 3 := by decide +kernel
  have second : ∀ i : Fin 22, consistent 15 90 (-414) i.val = true → (i.val:ℤ) = 18 := by decide +kernel
  constructor
  · rintro ⟨hx,hh,hk⟩
    rw [hx,hh,hk,← hm] at t
    exact n3 (hm.symm.trans (first m t))
  · rintro ⟨hx,hh,hk⟩
    rw [hx,hh,hk,← hm] at t
    exact n18 (hm.symm.trans (second m t))

abbrev Vec := V → J
def sig (a : Vec) := (a 0,a 1,a 2,a 3,a 4,a 5,a 6)
def valX (a : Vec) := ∑ i, (labels (a i)).1
def valH (a : Vec) := ∑ i, H (labels (a i))
def valK (a : Vec) := ∑ i, D (labels (a i))
def passes (a : Vec) :=
  decide (-198 ≤ 3 * H (labels (a 0)) + valH a) &&
    decide (notExtreme (3*valX a + valH a - 6) (5*valH a) (3*valK a - 774)) &&
    possible (3*valX a + valH a - 6) (5*valH a) (3*valK a - 774)

def buckets (a : Vec) : Prop :=
    sig a ∈ [(1,1,1,1,1,1,2),(1,1,1,1,1,1,3),(1,1,1,1,1,2,2),(1,1,1,1,1,2,3),(1,1,1,1,1,3,3),(1,1,1,1,1,3,4)] ∨
    sig a ∈ [(1,1,1,1,1,1,4)] ∨
    sig a ∈ [(1,1,1,1,1,2,4)] ∨
    sig a ∈ [(1,1,1,1,1,4,4)] ∨
    sig a ∈ [(1,1,1,1,2,2,3)] ∨
    sig a ∈ [(1,1,1,1,2,4,4)] ∨
    sig a ∈ [(1,1,1,1,2,2,2),(1,1,1,1,2,2,4),(1,1,1,1,2,3,3),(1,1,1,1,2,3,4),(1,1,1,1,3,3,4),(1,1,1,1,3,4,4),(1,1,1,1,4,4,4)] ∨
    sig a ∈ [(1,1,1,2,2,2,2),(1,1,1,2,2,2,3),(1,1,1,2,2,2,4),(1,1,1,2,2,3,3),(1,1,1,2,2,3,4),(1,1,1,2,3,3,4),(1,1,2,2,2,2,3)]

set_option synthInstance.maxSize 6000 in
instance (a : Vec) : Decidable (buckets a) := by unfold buckets; infer_instance

set_option synthInstance.maxSize 3000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma classify (a : Vec) (hm : Monotone a) (hg : passes a = true) : buckets a := by
  have t : ∀ i j : J, i ≤ j → ∀ k : J, j ≤ k → ∀ l : J, k ≤ l →
      ∀ m : J, l ≤ m → ∀ n : J, m ≤ n → ∀ p : J, n ≤ p →
      passes ![i,j,k,l,m,n,p] = true → buckets ![i,j,k,l,m,n,p] := by
    intro i
    fin_cases i <;> decide +kernel
  have eq : ![a 0,a 1,a 2,a 3,a 4,a 5,a 6] = a := by
    funext j
    fin_cases j <;> rfl
  have q := t (a 0) (a 1) (hm (by decide)) (a 2) (hm (by decide))
    (a 3) (hm (by decide)) (a 4) (hm (by decide)) (a 5) (hm (by decide))
    (a 6) (hm (by decide))
  rw [eq] at q
  exact q hg

lemma row_minimum (p : Edge → P) (hp : ∀ e ∈ E, p e ∈ edges) (i : V) :
    -198 ≤ row (fun e => H (p e)) i := by
  have small : ∀ e ∈ edges, -33 ≤ H e := by decide +kernel
  have ct : (∑ _j ∈ univ.erase i, (-33:ℤ)) = -198 := by simp
  rw [← ct]
  exact sum_le_sum fun j hj => small _ (hp _ (pair_mem (mem_erase.mp hj).1.symm))

lemma totalH (f : Edge → ℤ) (SH : ℤ)
    (hs : (∑ i : V, f {i}) = SH)
    (hr : ∀ i, row f i = 3*f {i}+SH) : (∑ e ∈ E, f e) = 5*SH := by
  have t : (∑ i, row f i) = ∑ i : V, (3*f {i}+SH) :=
    sum_congr rfl fun i _ => hr i
  rw [count_twice,sum_add_distrib,← mul_sum,hs,sum_const] at t
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  omega

lemma relabel (p : V ≃ V) (x : V → ℤ) :
    (∑ i, x (p i)) = ∑ i, x i := by
  apply sum_bij (fun i _ => p i)
  · intros; simp
  · exact fun _ _ _ _ h => p.injective h
  · intro j _
    exact ⟨p.symm j,mem_univ _,p.apply_symm_apply j⟩
  · intros; rfl

lemma permRow (p : V ≃ V) (x : Edge → ℤ) (i : V) :
    (∑ j ∈ univ.erase i, x {p i,p j}) = row x (p i) := by
  have t := relabel p (fun j => x {p i,j})
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun j => x {p i,j})
    (mem_univ (p i))] at t
  exact add_right_cancel t

lemma without (p : V ≃ V) (i j : V) (f : V → ℤ) :
    (∑ l ∈ (univ.erase i).erase j, f (p l)) = ∑ l ∈ ({p i,p j} : Edge)ᶜ, f l := by
  apply sum_bij (fun i _ => p i)
  · intro k hk
    simpa [p.injective.eq_iff,and_comm] using hk
  · exact fun _ _ _ _ h => p.injective h
  · intro k hk
    obtain ⟨k,rfl⟩ := p.surjective k
    exact ⟨k,by simpa [p.injective.eq_iff,and_comm] using hk,rfl⟩
  · intros; rfl

lemma two (i j : V) (h : i ≠ j) (f : V → ℤ) :
    (∑ t ∈ ({i,j} : Edge), f t) = f i+f j := by
  rw [sum_insert (by simpa using h),sum_singleton]

end Divisor

open Divisor Finset

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 8192 in
theorem OG.Split.S56ffc3ef0132835424d1146751ed2db0 :
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,1,1,2),(1,1,1,1,1,1,3),(1,1,1,1,1,2,2),(1,1,1,1,1,2,3),(1,1,1,1,1,3,3),(1,1,1,1,1,3,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,1,1,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,1,2,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,1,4,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,2,2,3)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,2,4,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,1,2,2,2),(1,1,1,1,2,2,4),(1,1,1,1,2,3,3),(1,1,1,1,2,3,4),(1,1,1,1,3,3,4),(1,1,1,1,3,4,4),(1,1,1,1,4,4,4)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(let V := Fin 7
let P := ℤ × ℤ
let L : Fin 5 → P := ![(1,-64),(1,-1),(1,8),(-2,-16),(-2,2)]
let E := ([(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] : List P)
let H := fun b : P => b.1+b.2
let K := fun b : P => 4/b.1-32/b.2
∀ (a : V → Fin 5) (p : V → V → P),
let s := fun i => L (a i)
let h := fun i => H (s i)
let x := fun i => (s i).1
let k := fun i => 2/(s i).1-64/(s i).2
let R := fun (f : P → ℤ) (i : V) => ∑ j ∈ Finset.univ.erase i, f (p i j)
(a 0,a 1,a 2,a 3,a 4,a 5,a 6) ∈ [(1,1,1,2,2,2,2),(1,1,1,2,2,2,3),(1,1,1,2,2,2,4),(1,1,1,2,2,3,3),(1,1,1,2,2,3,4),(1,1,1,2,3,3,4),(1,1,2,2,2,2,3)] →
(∀ i j, i ≠ j → p i j ∈ E ∧ p i j = p j i) →
(∀ i, R H i = 3*h i + ∑ j, h j) →
(∑ i, R Prod.fst i) = 2*(3*(∑ i, x i)+(∑ i, h i)-6) →
(∑ i, R K i) = 2*(3*(∑ i, k i)-774) →
(∀ i j, i ≠ j →
  let N := (Finset.univ.erase i).erase j
  ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
   z l + w l = H (p i j)+H (p i l)+H (p j l)-h i-h j-h l) ∧
  (∑ l ∈ N, z l) = (p i j).1 + R Prod.fst i + R Prod.fst j -
    2*(x i+x j)-(∑ l, x l)+3+H (p i j)-h i-h j ∧
  (∑ l ∈ N, (8/z l-16/w l)) = K (p i j) + R K i + R K j -
    2*(k i+k j)-(∑ l, k l)+387) → False) →
(∀ x y : Finset (Fin 7) → ℤ,
let U := (Finset.univ : Finset (Fin 7))
let E := U.powersetCard 2
let T := U.powersetCard 3
let H := fun s => x s + y s
let g := fun s : Finset (Fin 7) => (2:ℤ)^s.card / x s
let b := fun s : Finset (Fin 7) => (2:ℤ)^(7-s.card) / y s
let K := fun s => g s - b s
let L := fun s => g s + b s
let S := fun p : Finset (Fin 7) → ℤ => ∑ i : Fin 7, p {i}
let P := fun p : Finset (Fin 7) → ℤ => ∑ e ∈ E, p e
let W := fun p : Finset (Fin 7) → ℤ => ∑ t ∈ T, p t
let r := fun (p : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) => ∑ i ∈ e,p {i}
let z := fun (p : Finset (Fin 7) → ℤ) (e : Finset (Fin 7)) =>
  p e + (∑ i ∈ e, ∑ j ∈ U.erase i,p {i,j}) - 2*r p e - S p + 3*p ∅
x ∅=1 → y ∅=-1 →
(∀ i : Fin 7, (x {i}=1 ∨ x {i}= -2) ∧ y {i} ∣ 64 ∧ (9:ℤ) ∣ 4*x {i}+y {i}-3) →
(∀ e ∈ E, x e ∣ 4 ∧ y e ∣ 32 ∧ (9:ℤ) ∣ 7*x e+y e-6) →
(∀ t ∈ T, x t ∣ 8 ∧ y t ∣ 16 ∧ H t = (∑ e ∈ t.powersetCard 2, H e) - r H t + H ∅) →
(∀ i : Fin 7, (∑ j ∈ U.erase i, H {i,j}) = 3*H {i}+S H-4*H ∅) →
P x = 3*S x+S H-10-4*y ∅ → P K = 3*S K-6*K ∅ →
W x = y ∅+20-10*S x+4*P x → W K = 2*S K-5*K ∅ → W L = 3*P L+7*L ∅-5*S L →
(∀ e ∈ E, (∑ i ∈ eᶜ,x (insert i e)) = z x e+H e-r H e+H ∅) →
(∀ e ∈ E, (∑ i ∈ eᶜ,K (insert i e)) = z K e) → False) := by
  intro c0 c1 c2 c3 c4 c5 c6 c7 x y U E T H g b K L S P W r z x0 y0 singles0 pairs0 triples0 row0 px pk wx wk wl xeq keq
  have h0 : H ∅ = 0 := by simp [H,x0,y0]
  have k0 : K ∅ = 129 := by simp [K,g,b,x0,y0]
  have single (i : V) : ∃ t : J, (x {i},y {i}) = labels t := by
    obtain ⟨hx,hy,hz⟩ := singles0 i
    exact singles _ _ hx hy hz
  choose t ht using single
  let p : V ≃ V := Tuple.sort t
  let a := fun i => t (p i)
  let e := fun i j => (x {p i,p j},y {p i,p j})
  let s := fun i => labels (a i)
  let R := fun (f : Divisor.P → ℤ) (i : V) => ∑ j ∈ univ.erase i, f (e i j)
  have mono : Monotone a := Tuple.monotone_sort t
  have one (i : V) : (x {p i},y {p i}) = s i := ht (p i)
  have onX (i : V) : x {p i} = (s i).1 := congrArg Prod.fst (one i)
  have onH (i : V) : H {p i} = Divisor.H (s i) := congrArg Divisor.H (one i)
  have onK (i : V) : K {p i} = D (s i) := by
    rw [← one]
    simp [K,g,b,D]
  have sx : (∑ i, (s i).1) = S x :=
    (sum_congr rfl fun i _ => (onX i).symm).trans (relabel p (fun i => x {i}))
  have sh : (∑ i, Divisor.H (s i)) = S H :=
    (sum_congr rfl fun i _ => (onH i).symm).trans (relabel p (fun i => H {i}))
  have sk : (∑ i, D (s i)) = S K :=
    (sum_congr rfl fun i _ => (onK i).symm).trans (relabel p (fun i => K {i}))
  have edgesOk : ∀ a ∈ E, (x a,y a) ∈ edges := by
    intro f hf
    obtain ⟨hx,hy,hz⟩ := pairs0 f hf
    exact pairs _ _ hx hy hz
  have edgeSymm (i j : V) (ne : i ≠ j) : e i j ∈ edges ∧ e i j = e j i := by
    refine ⟨edgesOk _ (pair_mem (p.injective.ne ne)), ?_⟩
    simp only [e,pair_comm (p i) (p j)]
  have rowH (i : V) : row H i = 3*H {i} + S H := by simpa [row,U,h0] using row0 i
  have ph : P H = 5*S H := totalH H (S H) rfl rowH
  have hpx : P x = 3*S x + S H - 6 := by rw [px,y0]; ring
  have hpk : P K = 3*S K - 774 := by rw [pk,k0]; ring
  have kPair (f : Edge) (hf : f ∈ E) : Divisor.K (x f,y f) = K f := by
    have hc : f.card = 2 := (mem_powersetCard.mp hf).2
    simp [K,g,b,Divisor.K,hc]
  have support : possible (P x) (P H) (P K) = true := by
    have v := project_hit (fun f => (x f,y f)) edgesOk
    have eq : (∑ f ∈ E, Divisor.K (x f,y f)) = P K :=
      sum_congr rfl fun f hf => kPair f hf
    change possible (P x) (P H) (∑ f ∈ E, Divisor.K (x f,y f)) = true at v
    rwa [eq] at v
  have lower : -198 ≤ 3*Divisor.H (s 0) + S H := by
    rw [← onH,← rowH]
    exact row_minimum (fun f => (x f,y f)) edgesOk _
  have divSingle (i : V) : (9:ℤ) ∣ H {i} := by
    have d : ∀ i : J, (9:ℤ) ∣ Divisor.H (labels i) := by decide +kernel
    have g1 : H {i} = Divisor.H (labels (t i)) := congrArg Divisor.H (ht i)
    rw [g1]
    exact d _
  have divRows (i : V) : (9:ℤ) ∣ row H i := by
    have d : (9:ℤ) ∣ S H := Finset.dvd_sum fun j _ => divSingle j
    rw [rowH]
    exact dvd_add (dvd_mul_of_dvd_right (divSingle i) _) d
  have limits : notExtreme (P x) (P H) (P K) := by
    have bnd := avoid (fun f => (x f,y f)) edgesOk divRows
    have eq : (∑ f ∈ E, Divisor.K (x f,y f)) = P K :=
      sum_congr rfl fun f hf => kPair f hf
    change notExtreme (P x) (P H) (∑ f ∈ E, Divisor.K (x f,y f)) at bnd
    rwa [eq] at bnd
  have ok : passes a = true := by
    unfold passes
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (-198 ≤ 3*Divisor.H (s 0) + (∑ i, Divisor.H (s i)) ∧
        notExtreme (3*(∑ i, (s i).1)+(∑ i, Divisor.H (s i))-6)
          (5*(∑ i, Divisor.H (s i))) (3*(∑ i, D (s i))-774)) ∧
        possible (3*(∑ i, (s i).1)+(∑ i, Divisor.H (s i))-6)
          (5*(∑ i, Divisor.H (s i))) (3*(∑ i, D (s i))-774) = true
    rw [sx,sh,sk,← hpx,← ph,← hpk]
    exact ⟨⟨lower,limits⟩,support⟩
  have rX (i : V) : R Prod.fst i = row x (p i) := permRow p x i
  have rK (i : V) : R Divisor.K i = row K (p i) := by
    rw [← permRow p K i]
    exact sum_congr rfl fun j hj =>
      kPair _ (pair_mem (p.injective.ne (mem_erase.mp hj).1.symm))
  have rH (i : V) : R Divisor.H i = 3*Divisor.H (s i) + ∑ j, Divisor.H (s j) := by
    rw [sh,← onH,← rowH]
    exact permRow p H i
  have totalX : (∑ i, R Prod.fst i) = 2*(3*(∑ i, (s i).1)+(∑ i, Divisor.H (s i))-6) := by
    rw [sx,sh,← hpx]
    simp_rw [rX]
    exact (relabel p (row x)).trans (count_twice x)
  have totalK : (∑ i, R Divisor.K i) = 2*(3*(∑ i, D (s i))-774) := by
    rw [sk,← hpk]
    simp_rw [rK]
    exact (relabel p (row K)).trans (count_twice K)
  have triangle (i j : V) (ne : i ≠ j) :
      let N := (univ.erase i).erase j
      ∃ z w : V → ℤ, (∀ l ∈ N, z l ∣ 8 ∧ w l ∣ 16 ∧
        z l + w l = Divisor.H (e i j)+Divisor.H (e i l)+Divisor.H (e j l)
          - Divisor.H (s i) - Divisor.H (s j) - Divisor.H (s l)) ∧
      (∑ l ∈ N, z l) = (e i j).1 + R Prod.fst i + R Prod.fst j -
        2*((s i).1+(s j).1)-(∑ l, (s l).1)+3+Divisor.H (e i j)-Divisor.H (s i)-Divisor.H (s j) ∧
      (∑ l ∈ N, (8/z l-16/w l)) = Divisor.K (e i j) + R Divisor.K i + R Divisor.K j -
        2*(D (s i)+D (s j))-(∑ l, D (s l))+387 := by
    have ij := p.injective.ne ne
    have he := pair_mem ij
    let B : Edge := {p i,p j}
    have hc (u : V) (hu : u ∈ Bᶜ) : (insert u B).card = 3 := by
      have nb := mem_compl.mp hu
      rw [card_insert_of_notMem nb]
      simp [B,ij]
    dsimp only
    refine ⟨fun l => x (insert (p l) B),fun l => y (insert (p l) B),?_,?_,?_⟩
    · intro l hl
      have lj := p.injective.ne (mem_erase.mp hl).1
      have li := p.injective.ne (mem_erase.mp (mem_erase.mp hl).2).1
      have notin : p l ∉ B := by simp [B,lj,li]
      have htl : insert (p l) B ∈ T := mem_powersetCard.mpr
        ⟨subset_univ _,hc _ (mem_compl.mpr notin)⟩
      obtain ⟨hx,hy,hz⟩ := triples0 _ htl
      refine ⟨hx,hy,?_⟩
      have rr : r H (insert (p l) B) = H {p l} + (H {p i} + H {p j}) := by
        unfold r
        rw [sum_insert notin]
        exact congrArg (H {p l} + ·) (two _ _ ij (fun q => H {q}))
      rw [rr,h0] at hz
      have eq := tri ij li.symm lj.symm H
      change (∑ t ∈ (insert (p l) B).powersetCard 2, H t) = _ at eq
      rw [eq] at hz
      rw [← onH,← onH,← onH]
      change H (insert (p l) B) = H {p i,p j}+H {p i,p l}+H {p j,p l}
        - H {p i} - H {p j} - H {p l}
      rw [hz]; ring
    · rw [without p i j (fun u => x (insert u B)),sx,rX,rX,← onX,← onX,← onH,← onH]
      have hx := xeq _ he
      simp only [z,r,x0,h0,two _ _ ij] at hx
      change (∑ u ∈ ({p i,p j} : Edge)ᶜ, x (insert u {p i,p j})) =
        x {p i,p j} + row x (p i) + row x (p j) - 2*(x {p i}+x {p j}) - S x + 3 +
        H {p i,p j} - H {p i} - H {p j}
      rw [hx]
      unfold row
      ring
    · have eq : (∑ l ∈ (univ.erase i).erase j,
          (8/x (insert (p l) B)-16/y (insert (p l) B))) = ∑ u ∈ Bᶜ, K (insert u B) := by
        rw [without p i j (fun u => 8/x (insert u B)-16/y (insert u B))]
        exact sum_congr rfl fun u hu => by simp [K,g,b,hc u hu]
      rw [eq,sk,rK,rK,← onK,← onK]
      have hk := keq _ he
      simp only [z,r,k0,two _ _ ij] at hk
      have ek : Divisor.K (e i j) = K B := kPair B he
      rw [ek]
      unfold B
      rw [hk]
      unfold row
      ring
  have hc := classify a mono ok
  unfold buckets at hc
  rcases hc with m0|m1|m2|m3|m4|m5|m6|m7
  · exact c0 a e m0 edgeSymm rH totalX totalK triangle
  · exact c1 a e m1 edgeSymm rH totalX totalK triangle
  · exact c2 a e m2 edgeSymm rH totalX totalK triangle
  · exact c3 a e m3 edgeSymm rH totalX totalK triangle
  · exact c4 a e m4 edgeSymm rH totalX totalK triangle
  · exact c5 a e m5 edgeSymm rH totalX totalK triangle
  · exact c6 a e m6 edgeSymm rH totalX totalK triangle
  · exact c7 a e m7 edgeSymm rH totalX totalK triangle
