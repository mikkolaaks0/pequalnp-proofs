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

theorem OG.Split.S0b18da183ec4b606fb3f15f7ffb7d04d :
    (let I := Fin 6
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
False) →
    (let I := Fin 6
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
False) →
    (let I := Fin 6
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
False) →
    (∀ (A : Finset (Fin 7)) (x y : Finset (Fin 7) → ℤ),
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
False) := by
  intro c0 c3 c6 A x y E a m r h k rows ha types sums sumx sumk test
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
  rcases nm with hm|hm|hm
  · exact c0 X Y U V (fun i => (star i).1) sorted (fun i j h => (within i j h).1)
      s0 sn tx tk hm ds tests
  · exact c3 X Y U V (fun i => (star i).1) sorted (fun i j h => (within i j h).1)
      s0 sn tx tk hm ds tests
  · exact c6 X Y U V (fun i => (star i).1) sorted (fun i j h => (within i j h).1)
      s0 sn tx tk hm ds tests
