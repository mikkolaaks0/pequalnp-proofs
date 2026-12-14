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

/- Reduce the seven-vertex problem to the neighbourhood of one marked vertex.
   Four unmarked spokes and two marked spokes can be ordered separately.
   We check coverage of the marked triangle independently. The four
   subproblems group its admissible pairs by the first label and bound
   the cost of the local certificates in a single checker invocation. -/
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

def zs : List ℤ := [1,-1,2,-2,4,-4,8,-8]
lemma mem_zs (z : ℤ) (hz : z ∣ 8) : z ∈ zs := by
  have t : ∀ i : Fin 17, (i.val:ℤ) - 8 ∣ 8 → (i.val:ℤ) - 8 ∈ zs := by decide +kernel
  have b : z.natAbs ≤ 8 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hz)
  let i : Fin 17 := ⟨(z+8).toNat, by omega⟩
  have e : (i.val:ℤ) - 8 = z := by dsimp [i]; omega
  simpa only [e] using t i (by rwa [e])

lemma expand (f : I → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ,← add_assoc]

abbrev J := Fin 12
def first : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
def last : J → P := ![(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)]
/- The bit at 12*min(i,j)+max(i,j) selects an unordered pair of
   internal labels for inspection. The finite lemma below checks that
   this choice covers every admissible marked triangle. -/
def key (p : P) : ℕ :=
  if p = (1,-4) then 0 else
  if p = (1,32) then 1 else
  if p = (-1,1) then 2 else
  if p = (-1,-8) then 3 else
  if p = (2,-2) then 4 else
  if p = (2,16) then 5 else
  if p = (-2,-1) then 6 else
  if p = (-2,8) then 7 else
  if p = (4,2) then 8 else
  if p = (4,-16) then 9 else
  if p = (-4,4) then 10 else
  if p = (-4,-32) then 11 else 12

def eligible (p q : P) : Prop :=
  (1361960539444511763694337645767996148557 : ℕ).testBit
    (12 * min (key p) (key q) + max (key p) (key q)) = true
instance (p q : P) : Decidable (eligible p q) := by unfold eligible; infer_instance

def Admits (s : ℤ) := -24 ≤ s ∧ s ≤ 24 ∧ s ≠ 21 ∧ s ≠ -21
instance (s : ℤ) : Decidable (Admits s) := by unfold Admits; infer_instance

lemma heightOK {z w : ℤ} (hz : z ∣ 8) (hw : w ∣ 16) : Admits (z+w) := by
  have t : ∀ a ∈ zs, ∀ b : Fin 33, (b.val : ℤ)-16 ∣ 16 →
      Admits (a + ((b.val : ℤ)-16)) := by decide +kernel
  have bw := Nat.le_of_dvd (by decide : 0 < (16:ℤ).natAbs)
    (Int.natAbs_dvd_natAbs.mpr hw)
  let i : Fin 33 := ⟨(w+16).toNat, by omega⟩
  have eq : (i.val:ℤ)-16 = w := by dsimp [i]; omega
  simpa only [eq] using t z (mem_zs z hz) i (by rwa [eq])

def serves (p q : P) := eligible p q ∧ (p ≠ (4,2) ∨ q ≠ (4,2))
instance (p q : P) : Decidable (serves p q) := by unfold serves; infer_instance

set_option maxHeartbeats 3200000 in
lemma triangle : ∀ i j k : J,
    Admits (h (last i) + h (last j) + h (last k) - 9) →
    eligible (last i) (last j) ∨ serves (last i) (last k) ∨ serves (last j) (last k) := by
  decide +kernel

def standard : I → P := ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]
def solved (a : I → P) := ∀ u v, Config a u v → a = standard

def handles (p q : P) : Prop :=
  ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
    h (first i) + h (first j) + h (first l) + h (first m) + h p + h q = 36 →
    solved ![first i,first j,first l,first m,p,q]

def Complete := ∀ p q : J, p ≤ q → eligible (last p) (last q) → handles (last p) (last q)

abbrev e0 : P := (4,8)
abbrev e1 : P := (-1,16)
abbrev e2 : P := (2,4)
abbrev e3 : P := (-2,32)
abbrev e4 : P := (1,2)
abbrev e5 : P := (4,2)
abbrev e6 : P := (4,-1)
abbrev e7 : P := (-4,1)
abbrev e8 : P := (-1,-2)
abbrev e9 : P := (-2,8)
abbrev e10 : P := (-2,-4)
abbrev e11 : P := (2,16)
abbrev e12 : P := (-4,4)
abbrev e13 : P := (2,-2)
abbrev e14 : P := (-1,1)
abbrev e15 : P := (-4,-8)
abbrev e16 : P := (1,-4)
abbrev e17 : P := (1,32)
abbrev e18 : P := (1,-16)
abbrev e19 : P := (-2,-1)
abbrev e20 : P := (4,-16)
abbrev e21 : P := (-1,-8)
abbrev e22 : P := (2,-32)
abbrev e23 : P := (1,8)
abbrev e24 : P := (2,1)
abbrev e25 : P := (4,-4)
abbrev e26 : P := (-4,-32)
abbrev e27 : P := (-1,4)
abbrev e28 : P := (-4,16)
abbrev e29 : P := (-2,2)
abbrev e30 : P := (2,-8)
def covered : List (P × P) := [
  (e16,e16),
  (e16,e14),
  (e16,e21),
  (e16,e19),
  (e16,e5),
  (e16,e20),
  (e16,e26),
  (e17,e13),
  (e17,e11),
  (e17,e9),
  (e17,e12),
  (e14,e14),
  (e14,e21),
  (e14,e19),
  (e14,e5),
  (e14,e20),
  (e14,e26),
  (e21,e21),
  (e21,e19),
  (e21,e5),
  (e21,e20),
  (e13,e13),
  (e13,e11),
  (e13,e9),
  (e13,e5),
  (e13,e12),
  (e11,e11),
  (e11,e9),
  (e11,e12),
  (e19,e19),
  (e19,e5),
  (e19,e20),
  (e19,e26),
  (e9,e9),
  (e9,e5),
  (e9,e12),
  (e5,e5),
  (e5,e20),
  (e5,e12),
  (e5,e26),
  (e20,e20),
  (e20,e26),
  (e12,e12)]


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
  unfold Six.eligible at *
  rw [min_comm (Six.key q),max_comm (Six.key q)]
  exact he

lemma force (A : Finset V) (b : Edge → Six.P) (ha : A.card = 3)
    (internal : ∀ o i : V, o ∈ A → i ∈ A → o ≠ i → ∃ t, b {o,i} = Six.last t)
    (allow : ∀ o i j : V, o ∈ A → i ∈ A → j ∈ A → o ≠ i → o ≠ j → i ≠ j →
      Six.Admits (Six.h (b {o,i}) + Six.h (b {o,j}) + Six.h (b {i,j}) - 9))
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
  obtain ⟨u,eu⟩ := internal o i ho hi oi
  obtain ⟨v,ev⟩ := internal o j ho hj oj
  obtain ⟨w,ew⟩ := internal i j hi hj ij
  have h := allow o i j ho hi hj oi oj ij
  rw [eu,ev,ew] at h
  have result := Six.triangle u v w h
  rw [← eu,← ev,← ew] at result
  rcases result with h|⟨he,hs⟩|⟨he,hs⟩
  · exact h
  · rw [pair_comm o i] at he hs
    have hh := lift i hi o j ho hj oi.symm ij oj he
    have hh1 := hh o oi.symm
    have hh2 := hh j ij
    simp only [ho,hj,ite_true] at hh1 hh2
    exact (hs.elim (fun h => h hh1) (fun h => h hh2)).elim
  · rw [pair_comm o j,pair_comm i j] at he hs
    have hh := lift j hj o i ho hi oj.symm ij.symm oi he
    have hh1 := hh o oj.symm
    have hh2 := hh i ij.symm
    simp only [ho,hi,ite_true] at hh1 hh2
    exact (hs.elim (fun h => h hh1) (fun h => h hh2)).elim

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
  · intro o i ho hi oi
    obtain ⟨hx,hy,hz⟩ := types _ (pair_mem oi)
    have rr : r {o,i} = 2 := by simp [r,a,ho,hi,oi]
    rw [rr] at hz
    exact labelled hx hy (r:=2) (Or.inr rfl) hz
  · intro o i j ho hi hj oi oj ij
    obtain ⟨z,w,tr,_,_⟩ := test _ (pair_mem oi)
    obtain ⟨hz,hw,eq⟩ := tr j (by simp [Ne.symm oj,Ne.symm ij])
    have rr : r (insert j {o,i}) = 3 := by simp [r,a,ho,hi,hj,oi,oj.symm,ij.symm]
    rw [tri oi oj ij,rr] at eq
    change Six.Admits (h {o,i} + h {o,j} + h {i,j} - 9)
    rw [show h {o,i} + h {o,j} + h {i,j} - 9 = z j + w j by rw [eq]; ring]
    exact Six.heightOK hz hw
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


open Six

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxSize 2304 in
set_option maxRecDepth 8192 in
theorem OG.Split.S1d9bcc2ac04d0650553e69d766e119ba :
  (let I := Fin 6
let J := Fin 12
let P := ℤ × ℤ
let L : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
let E := fun r : ℤ => (if r = 0 then [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] else if r = 1 then [(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] else [(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List P)
let b := fun i : I => if i.val < 4 then (0 : ℤ) else 1
let N := fun i : I => Finset.univ.erase i
let R := fun (f : I → I → ℤ) i => ∑ j ∈ N i, f i j
let h := fun t : P => t.1 + t.2
let k := fun t : P => 4/t.1 - 32/t.2
∀ t ∈ ([((1,-4),(1,-4)),((1,-4),(-1,1)),((1,-4),(-1,-8)),((1,-4),(-2,-1)),((1,-4),(4,2)),((1,-4),(4,-16)),((1,-4),(-4,-32)),((1,32),(2,-2)),((1,32),(2,16)),((1,32),(-2,8)),((1,32),(-4,4))] : List (P × P)), ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
h (L i) + h (L j) + h (L l) + h (L m) + h t.1 + h t.2 = 36 →
let a := (![L i,L j,L l,L m,t.1,t.2] : I → P)
∀ u v : I → I → ℤ,
let f := fun i j => (u i j,v i j)
(∀ i j, i ≠ j → f i j ∈ E (b i + b j) ∧ u i j = u j i ∧ v i j = v j i) →
(∀ i, h (a i) + R (fun i j => h (f i j)) i = 45 - 9*b i) →
(∑ i, (2*(a i).1 + R u i)) = 84 →
(∑ i, (2*k (a i) + R (fun i j => k (f i j)) i)) = -234 →
(∀ i, ∃ z w : I → ℤ,
 (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (f i j) + (-18+3*(1+b i+b j))) ∧
 (∑ j ∈ N i, z j) = 2*(a i).1+h (a i)+(∑ j, (a j).1)+R u i-19+b i ∧
 (∑ j ∈ N i, (8/z j-16/w j)) = 2*k (a i)+(∑ j, k (a j))+R (fun i j => k (f i j)) i+66+18*b i) →
a = ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]) →
  (let I := Fin 6
let J := Fin 12
let P := ℤ × ℤ
let L : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
let E := fun r : ℤ => (if r = 0 then [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] else if r = 1 then [(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] else [(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List P)
let b := fun i : I => if i.val < 4 then (0 : ℤ) else 1
let N := fun i : I => Finset.univ.erase i
let R := fun (f : I → I → ℤ) i => ∑ j ∈ N i, f i j
let h := fun t : P => t.1 + t.2
let k := fun t : P => 4/t.1 - 32/t.2
∀ t ∈ ([((-1,1),(-1,1)),((-1,1),(-1,-8)),((-1,1),(-2,-1)),((-1,1),(4,2)),((-1,1),(4,-16)),((-1,1),(-4,-32)),((-1,-8),(-1,-8)),((-1,-8),(-2,-1)),((-1,-8),(4,2)),((-1,-8),(4,-16))] : List (P × P)), ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
h (L i) + h (L j) + h (L l) + h (L m) + h t.1 + h t.2 = 36 →
let a := (![L i,L j,L l,L m,t.1,t.2] : I → P)
∀ u v : I → I → ℤ,
let f := fun i j => (u i j,v i j)
(∀ i j, i ≠ j → f i j ∈ E (b i + b j) ∧ u i j = u j i ∧ v i j = v j i) →
(∀ i, h (a i) + R (fun i j => h (f i j)) i = 45 - 9*b i) →
(∑ i, (2*(a i).1 + R u i)) = 84 →
(∑ i, (2*k (a i) + R (fun i j => k (f i j)) i)) = -234 →
(∀ i, ∃ z w : I → ℤ,
 (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (f i j) + (-18+3*(1+b i+b j))) ∧
 (∑ j ∈ N i, z j) = 2*(a i).1+h (a i)+(∑ j, (a j).1)+R u i-19+b i ∧
 (∑ j ∈ N i, (8/z j-16/w j)) = 2*k (a i)+(∑ j, k (a j))+R (fun i j => k (f i j)) i+66+18*b i) →
a = ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]) →
  (let I := Fin 6
let J := Fin 12
let P := ℤ × ℤ
let L : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
let E := fun r : ℤ => (if r = 0 then [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] else if r = 1 then [(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] else [(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List P)
let b := fun i : I => if i.val < 4 then (0 : ℤ) else 1
let N := fun i : I => Finset.univ.erase i
let R := fun (f : I → I → ℤ) i => ∑ j ∈ N i, f i j
let h := fun t : P => t.1 + t.2
let k := fun t : P => 4/t.1 - 32/t.2
∀ t ∈ ([((2,-2),(2,-2)),((2,-2),(2,16)),((2,-2),(-2,8)),((2,-2),(4,2)),((2,-2),(-4,4)),((2,16),(2,16)),((2,16),(-2,8)),((2,16),(-4,4)),((-2,-1),(-2,-1)),((-2,-1),(4,2)),((-2,-1),(4,-16)),((-2,-1),(-4,-32))] : List (P × P)), ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
h (L i) + h (L j) + h (L l) + h (L m) + h t.1 + h t.2 = 36 →
let a := (![L i,L j,L l,L m,t.1,t.2] : I → P)
∀ u v : I → I → ℤ,
let f := fun i j => (u i j,v i j)
(∀ i j, i ≠ j → f i j ∈ E (b i + b j) ∧ u i j = u j i ∧ v i j = v j i) →
(∀ i, h (a i) + R (fun i j => h (f i j)) i = 45 - 9*b i) →
(∑ i, (2*(a i).1 + R u i)) = 84 →
(∑ i, (2*k (a i) + R (fun i j => k (f i j)) i)) = -234 →
(∀ i, ∃ z w : I → ℤ,
 (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (f i j) + (-18+3*(1+b i+b j))) ∧
 (∑ j ∈ N i, z j) = 2*(a i).1+h (a i)+(∑ j, (a j).1)+R u i-19+b i ∧
 (∑ j ∈ N i, (8/z j-16/w j)) = 2*k (a i)+(∑ j, k (a j))+R (fun i j => k (f i j)) i+66+18*b i) →
a = ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]) →
  (let I := Fin 6
let J := Fin 12
let P := ℤ × ℤ
let L : J → P := ![(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)]
let E := fun r : ℤ => (if r = 0 then [(1,-1),(1,8),(-1,4),(-1,-32),(2,1),(2,-8),(-2,2),(-2,-16),(4,-4),(4,32),(-4,-2),(-4,16)] else if r = 1 then [(1,2),(1,-16),(-1,-2),(-1,16),(2,4),(2,-32),(-2,-4),(-2,32),(4,-1),(4,8),(-4,1),(-4,-8)] else [(1,-4),(1,32),(-1,1),(-1,-8),(2,-2),(2,16),(-2,-1),(-2,8),(4,2),(4,-16),(-4,4),(-4,-32)] : List P)
let b := fun i : I => if i.val < 4 then (0 : ℤ) else 1
let N := fun i : I => Finset.univ.erase i
let R := fun (f : I → I → ℤ) i => ∑ j ∈ N i, f i j
let h := fun t : P => t.1 + t.2
let k := fun t : P => 4/t.1 - 32/t.2
∀ t ∈ ([((-2,8),(-2,8)),((-2,8),(4,2)),((-2,8),(-4,4)),((4,2),(4,2)),((4,2),(4,-16)),((4,2),(-4,4)),((4,2),(-4,-32)),((4,-16),(4,-16)),((4,-16),(-4,-32)),((-4,4),(-4,4))] : List (P × P)), ∀ i j : J, i ≤ j → ∀ l : J, j ≤ l → ∀ m : J, l ≤ m →
h (L i) + h (L j) + h (L l) + h (L m) + h t.1 + h t.2 = 36 →
let a := (![L i,L j,L l,L m,t.1,t.2] : I → P)
∀ u v : I → I → ℤ,
let f := fun i j => (u i j,v i j)
(∀ i j, i ≠ j → f i j ∈ E (b i + b j) ∧ u i j = u j i ∧ v i j = v j i) →
(∀ i, h (a i) + R (fun i j => h (f i j)) i = 45 - 9*b i) →
(∑ i, (2*(a i).1 + R u i)) = 84 →
(∑ i, (2*k (a i) + R (fun i j => k (f i j)) i)) = -234 →
(∀ i, ∃ z w : I → ℤ,
 (∀ j ∈ N i, z j ∣ 8 ∧ w j ∣ 16 ∧ z j + w j = h (a i) + h (a j) + h (f i j) + (-18+3*(1+b i+b j))) ∧
 (∑ j ∈ N i, z j) = 2*(a i).1+h (a i)+(∑ j, (a j).1)+R u i-19+b i ∧
 (∑ j ∈ N i, (8/z j-16/w j)) = 2*k (a i)+(∑ j, k (a j))+R (fun i j => k (f i j)) i+66+18*b i) →
a = ![(2,4),(2,4),(2,4),(2,4),(4,2),(4,2)]) →
  (∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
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
(∃ e ∈ E, ¬ (3:ℤ) ∣ x e - 2^(e ∩ A).card) → False) := by
  intro group0 group1 group2 group3
  apply Spoke.conclude
  have full : ∀ p q : J, p ≤ q → eligible (last p) (last q) →
      (last p,last q) ∈ covered := by decide +kernel
  have ok : ∀ x ∈ covered, handles x.1 x.2 := by
    intro x hx
    simp only [covered,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e16) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e14) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e21) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e19) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e16,e26) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e17,e13) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e17,e11) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e17,e9) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group0 (e17,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e14) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e21) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e19) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e14,e26) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e21,e21) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e21,e19) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e21,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group1 (e21,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e13,e13) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e13,e11) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e13,e9) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e13,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e13,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e11,e11) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e11,e9) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e11,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e19,e19) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e19,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e19,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group2 (e19,e26) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e9,e9) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e9,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e9,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e5,e5) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e5,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e5,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e5,e26) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e20,e20) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e20,e26) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
    · intro i j ij l jl m lm tot u v d
      exact group3 (e12,e12) (by decide +kernel) i j ij l jl m lm tot u v d.edge d.sumH d.sumX d.sumK d.tri
  intro p q hp he
  exact ok _ (full p q hp he)
