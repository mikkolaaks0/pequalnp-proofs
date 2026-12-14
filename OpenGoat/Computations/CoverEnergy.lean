import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A quantitative obstruction for rational factorizations of the affine table.
The row Gram matrix of the table is 5 I + 19 J. Removing one direction
from a factor space costs at most five, plus the corresponding fraction
of the rank-one term. The argument works over the rationals throughout.
-/

namespace CoverEnergy
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev P := Fin 25
abbrev J := Fin 30
abbrev V := P → ℚ
def ip (x y : V) : ℚ := ∑ p, x p * y p

lemma sym (x y : V) : ip x y = ip y x := by simp [ip,mul_comm]
lemma nonneg (x : V) : 0 ≤ ip x x := by
  exact sum_nonneg fun p _ => mul_self_nonneg (x p)
lemma pos {x : V} (hx : x ≠ 0) : 0 < ip x x := by
  obtain ⟨p,hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact sum_pos' (fun i _ => mul_self_nonneg (x i))
    ⟨p,mem_univ _,mul_self_pos.mpr hp⟩
lemma addL (x y z : V) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,add_mul,sum_add_distrib]
lemma subL (x y z : V) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,sub_mul,sum_sub_distrib]
lemma scaleL (a : ℚ) (x y : V) : ip (a • x) y = a * ip x y := by
  simp [ip,mul_assoc,mul_sum]

def cut (v x : V) : V := x - (ip x v / ip v v) • v
lemma cutL (v x y : V) :
    ip (cut v x) y = ip x y - (ip x v / ip v v) * ip v y := by
  rw [cut,subL,scaleL]
lemma perpendicular {v : V} (hv : 0 < ip v v) (x : V) : ip (cut v x) v = 0 := by
  rw [cutL,div_mul_cancel₀ _ hv.ne',sub_self]
lemma diff {v : V} (hv : 0 < ip v v) (x y : V) :
    ip v v * (ip x y - ip (cut v x) y) = ip x v * ip v y := by
  rw [cutL,sub_sub_cancel]
  field_simp
lemma pyth {v : V} (hv : 0 < ip v v) (x : V) :
    ip v v * (ip x x - ip (cut v x) (cut v x)) = (ip x v)^2 := by
  have e : ip (cut v x) (cut v x) = ip (cut v x) x := by
    rw [cutL v x (cut v x),sym x (cut v x),sym v (cut v x),perpendicular hv]
    ring
  rw [e,diff hv,sym v x,pow_two]

def score (t : ℚ) (w m : V) := 2*t*ip w m - ip w w
lemma step {v : V} (hv : 0 < ip v v) (t : ℚ) (x m : V) :
    ip v v * (score t x m - score t (cut v x) m) ≤ t^2 * (ip v m)^2 := by
  unfold score
  linarith only [congrArg (fun z : ℚ => 2*t*z) (diff hv x m),
                 pyth hv x, sq_nonneg (ip x v - t*ip v m)]

def gain (t : ℚ) (X M : J → V) := ∑ j, score t (X j) (M j)

def budget (M : J → V) (y w : V) : Prop :=
  (∑ j, (ip w (M j))^2) ≤ 5*ip w w + 19*(ip w y)^2

lemma removeOne {v : V} (hv : 0 < ip v v) (t : ℚ) (X M : J → V)
    (y : V) (hb : budget M y v) :
    gain t X M - gain t (fun j => cut v (X j)) M ≤
      t^2 * (5 + 19*(ip y y - ip (cut v y) (cut v y))) := by
  apply le_of_mul_le_mul_left _ hv
  calc
    _ ≤ t^2 * (∑ j, (ip v (M j))^2) := by
      unfold gain
      rw [← sum_sub_distrib,mul_sum,mul_sum]
      exact sum_le_sum fun j _ => step hv t (X j) (M j)
    _ ≤ t^2 * (5*ip v v + 19*(ip v y)^2) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by
      rw [sym v y,← pyth hv y]
      ring

theorem estimate (M : J → V) (t : ℚ) :
    ∀ n : ℕ, ∀ (U : Submodule ℚ V) (y : V) (X : J → V),
      Module.finrank ℚ U ≤ n →
      (∀ j, X j ∈ U) → (∀ w ∈ U, budget M y w) →
      gain t X M ≤ t^2 * (5*n + 19*ip y y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U y X rank hx hb
    by_cases h : U = ⊥
    · have hX (j : J) : X j = 0 := by simpa [h] using hx j
      have zero : gain t X M = 0 := by simp [gain,hX,score,ip]
      rw [zero]
      have := nonneg y
      positivity
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have e := pos hne
    let W : Submodule ℚ V :=
      { carrier := {w | w ∈ U ∧ ip w v = 0}
        zero_mem' := ⟨U.zero_mem, by simp [ip]⟩
        add_mem' := by
          intro a b ha hb'
          exact ⟨U.add_mem ha.1 hb'.1, by rw [addL,ha.2,hb'.2,add_zero]⟩
        smul_mem' := by
          intro c a ha
          exact ⟨U.smul_mem c ha.1, by rw [scaleL,ha.2,mul_zero]⟩ }
    have lt : W < U := by
      refine ⟨fun _ hw => hw.1,fun rev => e.ne' ?_⟩
      exact (rev hv).2
    have drop := lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt lt) rank
    have less : (Module.finrank ℚ W : ℚ) + 1 ≤ n := by
      exact_mod_cast (show Module.finrank ℚ W + 1 ≤ n from drop)
    have hX (j : J) : cut v (X j) ∈ W :=
      ⟨U.sub_mem (hx j) (U.smul_mem _ hv),perpendicular e _⟩
    have hW (w : V) (hw : w ∈ W) : budget M (cut v y) w := by
      have same : ip w (cut v y) = ip w y := by
        rw [sym w,cutL,sym v w,hw.2,mul_zero,sub_zero,sym y]
      unfold budget
      rw [same]
      exact hb _ hw.1
    have ih' := ih _ drop W (cut v y) (fun j => cut v (X j)) le_rfl hX hW
    linarith only [ih',removeOne e t X M y (hb v hv),
      mul_le_mul_of_nonneg_left less (sq_nonneg t)]

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (p : P) (j : J) : Prop := (table.getD p.val 0).testBit j.val = false

instance (p : P) (j : J) : Decidable (free p j) := by
  unfold free
  infer_instance

def plane (j : J) (p : P) : ℚ := if free p j then 1 else 0
def ones : V := fun _ => 1

private theorem certificate : ∀ p q : P,
    (∑ j : J, if free p j ∧ free q j then (1:ℤ) else 0)
      = 19 + (if p = q then 5 else 0) := by decide +kernel

lemma gram (p q : P) :
    (∑ j, plane j p * plane j q) = 19 + (if p = q then 5 else 0) := by
  have eq := congrArg (Int.cast : ℤ → ℚ) (certificate p q)
  rw [Int.cast_sum] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · apply sum_congr rfl
    intro j _
    unfold plane
    by_cases h : free p j <;> by_cases k : free q j <;> simp [h,k]
  · split <;> norm_num

lemma action (w : V) (p : P) :
    (∑ j, plane j p * ip w (plane j)) = 19*(∑ q, w q) + 5*w p := by
  unfold ip
  simp_rw [mul_sum]
  rw [sum_comm]
  have e (q : P) :
      (∑ j, plane j p * (w q * plane j q)) = 19*w q + (if p = q then 5*w q else 0) := by
    conv_lhs =>
      arg 2
      ext j
      rw [mul_left_comm]
    rw [← mul_sum,gram]
    split <;> ring
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum]
  simp

lemma planeBudget (w : V) : budget plane ones w := by
  have e (j : J) : (ip w (plane j))^2 = ∑ p, w p * (plane j p * ip w (plane j)) := by
    simp_rw [← mul_assoc,← sum_mul]
    rw [pow_two]
    rfl
  unfold budget
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum,action]
  have h (p : P) : w p * (19 * (∑ q, w q) + 5 * w p) =
      w p * (19 * (∑ q, w q)) + 5 * (w p * w p) := by ring
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  simp only [ip,ones,mul_one]
  exact le_of_eq (by ring)

def mass (X : J → V) : ℚ := ∑ j, ∑ p, X j p
def power (X : J → V) : ℚ := ∑ j, ∑ p, (X j p)^2

lemma scoreId (X : J → V) (support : ∀ j p, ¬free p j → X j p = 0)
    (t : ℚ) : gain t X plane = 2*t*mass X - power X := by
  have e (j : J) : ip (X j) (plane j) = ∑ p, X j p := by
    apply sum_congr rfl
    intro p _
    by_cases h : free p j
    · simp [plane,h]
    · simp [support j p h]
  unfold gain score
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum]
  simp only [mass,power,ip,pow_two]

/-- Every factorization through fourteen coordinates supported on this
    affine table obeys the same quadratic inequality, even for signed entries. -/
theorem density (X : J → V) (support : ∀ j p, ¬free p j → X j p = 0)
    (u : Fin 14 → V) (v : J → Fin 14 → ℚ)
    (factor : ∀ j p, X j p = ∑ i, u i p * v j i) :
    (mass X)^2 ≤ 545 * power X := by
  let U := Submodule.span ℚ (Set.range u)
  have size : Module.finrank ℚ U ≤ 14 := by
    exact (finrank_range_le_card (R := ℚ) u).trans (by simp)
  have hx (j : J) : X j ∈ U := by
    have e : X j = ∑ i, v j i • u i := by
      ext p
      rw [factor]
      simp [V,Finset.sum_apply,mul_comm]
    rw [e]
    exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have e : ip ones ones = 25 := by simp [ip,ones,P]
  have h := estimate plane (mass X / 545) 14 U ones X size hx (fun w _ => planeBudget w)
  rw [scoreId _ support,e] at h
  norm_num at h
  linarith only [h]


lemma total : mass plane = 600 := by
  have row (p : P) : ∑ j, plane j p = 24 := by
    have e (j : J) : plane j p * plane j p = plane j p := by
      unfold plane
      split <;> simp
    have a := gram p p
    simp_rw [e] at a
    norm_num at a
    exact a
  unfold mass
  rw [sum_comm]
  norm_num [row,P]

/-- Overlap energy exceeds the rank-only estimate of 55 by a
    quadratic function of the total mass of the overlaps. -/
theorem excess (E : J → V) (support : ∀ j p, ¬free p j → E j p = 0)
    (u : Fin 14 → V) (v : J → Fin 14 → ℚ)
    (factor : ∀ j p, plane j p + E j p = ∑ i, u i p * v j i) :
    55 + (55 + mass E)^2 / 545 ≤ power E := by
  let X : J → V := fun j p => plane j p + E j p
  have h (j : J) (p : P) (h : ¬free p j) : X j p = 0 := by
    simp [X,plane,h,support j p h]
  have e (j : J) (p : P) :
      X j p ^ 2 = plane j p + 2 * E j p + E j p ^ 2 := by
    by_cases w : free p j
    · simp [X,plane,w]
      ring
    · simp [X,plane,w,support j p w]
  have m : mass X = 600 + mass E := by
    unfold mass X
    simp_rw [sum_add_distrib]
    exact congrArg (· + mass E) total
  have n : power X = 600 + 2 * mass E + power E := by
    rw [← total]
    unfold power mass
    simp_rw [e,sum_add_distrib,← mul_sum]
  have q := density X h u v factor
  rw [m,n] at q
  linarith only [q]

/-- With no triple-covered cell a fourteen-rectangle cover needs at
    least 98 doubled cells. Rows and columns may be empty. -/
theorem doubleBound (D : Finset (J × P))
    (support : ∀ j p, (j,p) ∈ D → free p j)
    (u : Fin 14 → V) (v : J → Fin 14 → ℚ)
    (factor : ∀ j p, plane j p + (if (j,p) ∈ D then 1 else 0) = ∑ i, u i p * v j i) :
    98 ≤ D.card := by
  let E : J → V := fun j p => if (j,p) ∈ D then 1 else 0
  have h (j : J) (p : P) (h : ¬free p j) : E j p = 0 :=
    ite_eq_right (mt (support j p) h)
  have m : mass E = D.card := by
    let f : J × P → ℚ := fun z => if z ∈ D then 1 else 0
    have a : ∑ z, f z = D.card := by
      unfold f
      rw [← sum_filter]
      simp
    rw [Fintype.sum_prod_type] at a
    exact a
  have e : power E = mass E := by
    have w (j : J) (p : P) : E j p ^ 2 = E j p := by
      unfold E
      split <;> norm_num
    simp only [mass,power,w]
  have q := excess E h u v factor
  rw [e,m] at q
  by_contra! less
  have b : (D.card : ℚ) ≤ 97 := by exact_mod_cast (show D.card ≤ 97 by omega)
  nlinarith only [q,b,sq_nonneg ((D.card : ℚ) - 97)]



/- Each group of five parallel lines meets every row in four allowed
   cells. Center the six group sums within each row. This is a linear
   column operation, followed by a row scaling, so the rank stays
   at most fourteen. The variance from integer counts improves 98. -/
abbrev A := Fin 6
abbrev B := Fin 5
def flatten : A × B ≃ J := finProdFinEquiv

private theorem groups : ∀ p : P, ∀ a : A,
    (∑ b : B, if free p (flatten (a,b)) then (1:ℤ) else 0) = 4 := by
  decide +kernel

lemma four (p : P) (a : A) : (∑ b, plane (flatten (a,b)) p) = 4 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (groups p a)
  rw [Int.cast_sum] at h
  convert h using 1
  · apply sum_congr rfl
    intro b _
    unfold plane
    split <;> simp

def shift (n k : ℚ) := (n/6 - k)/5
def block (r n k : ℚ) :=
  2*r*(4+k+4*shift n k) - r^2*(4+3*k+2*(4+k)*shift n k+5*(shift n k)^2)
def weight (n : ℚ) := (24+n)/(24+14*n/5+n^2/30)

lemma line (r n : ℚ) (k : ℕ) :
    block r n 0 + (block r n 1 - block r n 0)*k ≤ block r n k := by
  have h : (0:ℚ) ≤ (k:ℚ)^2 - k := by
    rcases Nat.eq_zero_or_pos k with hk|hk
    · simp [hk]
    have hn : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    nlinarith
  have h' := mul_nonneg (sq_nonneg r) h
  unfold block shift
  linarith only [h']

private theorem numeric : ∀ i : Fin 31,
    let n : ℚ := i.val
    let r := weight n
    23070 - 283*n ≤ 1000 * (6*block r n 0 + (block r n 1 - block r n 0)*n) := by
  decide +kernel

lemma rowBudget (k : A → ℕ) (n : ℕ) (hn : ∑ a, k a = n) (le : n ≤ 30) :
    23070 - 283*(n:ℚ) ≤ 1000 * ∑ a, block (weight n) n (k a) := by
  let r := weight n
  have h := sum_le_sum (s := (univ : Finset A)) fun a _ => line r n (k a)
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,hn] at h
  simp only [sum_const,card_univ,A,Fintype.card_fin,nsmul_eq_mul] at h
  have num : 23070 - 283*(n:ℚ) ≤
      1000*(6*block r n 0 + (block r n 1 - block r n 0)*n) :=
    numeric ⟨n,by omega⟩
  apply le_trans num
  exact mul_le_mul_of_nonneg_left (by simpa using h) (by norm_num)

lemma blockValue (p : P) (a : A) (d : B → ℚ) (k n r : ℚ)
    (hd : ∑ b, d b = k) (hm : ∀ b, d b * plane (flatten (a,b)) p = d b)
    (hs : ∀ b, d b * d b = d b) :
    let m := fun b => plane (flatten (a,b)) p
    let z := fun b => r * (m b + d b + shift n k)
    (∑ b, (2*z b*m b - z b*z b)) = block r n k := by
  intro m z
  let c := shift n k
  have h (b : B) : 2*z b*m b - z b*z b =
      (2*r*(1+c)-r^2*(1+2*c))*m b + (2*r-r^2*(3+2*c))*d b - r^2*c^2 := by
    have e : m b * m b = m b := by
      unfold m plane
      split <;> simp
    have f : d b * m b = d b := hm b
    change 2*(r*(m b+d b+c))*m b - r*(m b+d b+c)*(r*(m b+d b+c)) = _
    linarith only [congrArg (fun x : ℚ => (2*r-r^2)*x) e,
      congrArg (fun x : ℚ => (2*r-2*r^2)*x) f,
      congrArg (fun x : ℚ => r^2*x) (hs b)]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hd]
  have e : (∑ b, m b) = 4 := four p a
  rw [e]
  simp only [sum_const,card_univ,B,Fintype.card_fin,nsmul_eq_mul]
  unfold block c
  ring

def repeats (D : Finset (J × P)) (p : P) (a : A) :=
  (univ.filter fun b : B => (flatten (a,b),p) ∈ D).card

lemma repetitions (D : Finset (J × P)) :
    (∑ p, ∑ a, repeats D p a) = D.card := by
  let f : J × P → ℕ := fun z => if z ∈ D then 1 else 0
  have e : (∑ z, f z) = D.card := by
    unfold f
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type,sum_comm] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro p _
  rw [← Equiv.sum_comp flatten (fun j => f (j,p)), Fintype.sum_prod_type]
  simp [f,repeats]

def rowCount (D : Finset (J × P)) (p : P) := ∑ a, repeats D p a

lemma rowLe (D : Finset (J × P)) (p : P) : rowCount D p ≤ 30 := by
  have h (a : A) : repeats D p a ≤ 5 := by
    simpa [B,repeats] using (card_le_univ (univ.filter fun b : B => (flatten (a,b),p) ∈ D))
  exact le_trans (sum_le_sum (fun a _ => h a)) (by simp [A])


theorem many (D : Finset (J × P))
    (support : ∀ j p, (j,p) ∈ D → free p j)
    (u : Fin 14 → V) (v : J → Fin 14 → ℚ)
    (factor : ∀ j p, plane j p + (if (j,p) ∈ D then 1 else 0) = ∑ i, u i p * v j i) :
    113 ≤ D.card := by
  let d (j : J) (p : P) : ℚ := if (j,p) ∈ D then 1 else 0
  let k := repeats D
  let n := rowCount D
  let r (p : P) := weight (n p)
  let X (j : J) (p : P) := r p * (plane j p + d j p)
  let U := Submodule.span ℚ (Set.range (fun i p => r p * u i p))
  have size : Module.finrank ℚ U ≤ 14 := by
    exact (finrank_range_le_card (R := ℚ) (fun i p => r p * u i p)).trans (by simp)
  have hx (j : J) : X j ∈ U := by
    have e : X j = ∑ i, v j i • (fun p => r p * u i p) := by
      ext p
      change r p * (plane j p + (if (j,p) ∈ D then 1 else 0)) = _
      rw [factor,mul_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [e]
    exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  let G (a : A) := ∑ b : B, X (flatten (a,b))
  let avg := (1/6:ℚ) • ∑ a, G a
  let Y (j : J) := X j + (1/5:ℚ) • (avg - G (flatten.symm j).1)
  have gmem (a : A) : G a ∈ U := U.sum_mem fun b _ => hx _
  have amem : avg ∈ U := U.smul_mem _ (U.sum_mem fun a _ => gmem a)
  have hY (j : J) : Y j ∈ U :=
    U.add_mem (hx j) (U.smul_mem _ (U.sub_mem amem (gmem _)))
  have top : gain 1 Y plane ≤ 545 := by
    have e : ip ones ones = 25 := by simp [ip,ones,P]
    have h := estimate plane 1 14 U ones Y size hY (fun w _ => planeBudget w)
    norm_num [e] at h
    exact h
  have dk (p : P) (a : A) : (∑ b, d (flatten (a,b)) p) = (k p a : ℚ) := by
    unfold d k repeats
    rw [← sum_filter]
    simp
  have eg (p : P) (a : A) : G a p = r p * (4 + (k p a : ℚ)) := by
    simp only [G,Finset.sum_apply,X]
    rw [← mul_sum,sum_add_distrib,four,dk]
  have ea (p : P) : avg p = r p * (4 + (n p : ℚ) / 6) := by
    simp only [avg,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,eg]
    rw [← mul_sum,sum_add_distrib,← Nat.cast_sum]
    change 1 / 6 * (r p * ((∑ _a : A, (4:ℚ)) + (n p : ℚ))) = _
    simp only [sum_const,card_univ,A,Fintype.card_fin,nsmul_eq_mul]
    ring
  have ey (p : P) (a : A) (b : B) : Y (flatten (a,b)) p =
      r p * (plane (flatten (a,b)) p + d (flatten (a,b)) p + shift (n p) (k p a)) := by
    simp only [Y,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      Equiv.symm_apply_apply,ea,eg,X,shift]
    ring
  let scoreCell (p : P) (j : J) := 2 * Y j p * plane j p - Y j p * Y j p
  have egain : gain 1 Y plane = ∑ p, ∑ j, scoreCell p j := by
    unfold gain score ip
    simp_rw [mul_one,mul_sum,← sum_sub_distrib,← mul_assoc]
    rw [sum_comm]
  have each (p : P) : 23070 - 283*(n p : ℚ) ≤ 1000 * (∑ j, scoreCell p j) := by
    rw [← Equiv.sum_comp flatten (scoreCell p),Fintype.sum_prod_type]
    have blockEq (a : A) : (∑ b : B, scoreCell p (flatten (a,b))) =
        block (r p) (n p) (k p a) := by
      have hm (b : B) : d (flatten (a,b)) p * plane (flatten (a,b)) p =
          d (flatten (a,b)) p := by
        by_cases h : (flatten (a,b),p) ∈ D
        · simp [d,h,plane,support _ _ h]
        · simp [d,h]
      have hs (b : B) : d (flatten (a,b)) p * d (flatten (a,b)) p =
          d (flatten (a,b)) p := by
        unfold d
        split <;> simp
      simp only [scoreCell,ey]
      exact blockValue p a (fun b => d (flatten (a,b)) p) _ _ _ (dk p a) hm hs
    simp_rw [blockEq]
    exact rowBudget (k p) (n p) rfl (rowLe D p)
  have all := sum_le_sum (s := univ) fun p _ => each p
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,← mul_sum,← egain] at all
  have card : (∑ p, n p) = D.card := repetitions D
  rw [card] at all
  norm_num [P] at all
  by_contra! less
  have b : (D.card : ℚ) ≤ 112 := by exact_mod_cast (show D.card ≤ 112 by omega)
  linarith only [all,top,b]

def hits (rows : Fin 14 → Finset P) (cols : Fin 14 → Finset J)
    (j : J) (p : P) := univ.filter fun i => p ∈ rows i ∧ j ∈ cols i

/-- A cover of all 600 allowed cells by fourteen rectangles with
    multiplicity at most two covers at least 113 cells twice. No
    maximality, nonemptiness or distinctness assumption is used. -/
theorem rectangles (rows : Fin 14 → Finset P) (cols : Fin 14 → Finset J)
    (safe : ∀ i, ∀ p ∈ rows i, ∀ j ∈ cols i, free p j)
    (cover : ∀ p j, free p j → ∃ i, p ∈ rows i ∧ j ∈ cols i)
    (low : ∀ j p, (hits rows cols j p).card ≤ 2) :
    113 ≤ (univ.filter fun z : J × P => (hits rows cols z.1 z.2).card = 2).card := by
  let u (i : Fin 14) (p : P) : ℚ := if p ∈ rows i then 1 else 0
  let v (j : J) (i : Fin 14) : ℚ := if j ∈ cols i then 1 else 0
  have allowed (j : J) (p : P) (h : 0 < (hits rows cols j p).card) : free p j := by
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨_,hr,hc⟩ := mem_filter.mp hi
    exact safe i p hr j hc
  apply many _ _ u v
  · intro j p
    have e (i : Fin 14) : u i p * v j i =
        if p ∈ rows i ∧ j ∈ cols i then (1:ℚ) else 0 := by
      by_cases a : p ∈ rows i <;> by_cases b : j ∈ cols i <;> simp [u,v,a,b]
    simp_rw [e]
    rw [← sum_filter]
    have eq : ∑ _i ∈ hits rows cols j p, (1:ℚ) = (hits rows cols j p).card := by simp
    refine Eq.trans ?_ eq.symm
    by_cases ok : free p j
    · obtain ⟨i,hr,hc⟩ := cover p j ok
      have h : 0 < (hits rows cols j p).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hr,hc⟩⟩
      have := low j p
      have alt : (hits rows cols j p).card = 1 ∨ (hits rows cols j p).card = 2 := by omega
      rcases alt with a|a <;> norm_num [mem_filter,a,plane,ok]
    · have h : (hits rows cols j p).card = 0 :=
        Nat.eq_zero_of_not_pos (mt (allowed j p) ok)
      norm_num [mem_filter,h,plane,ok]
  · intro j p h
    have e : (hits rows cols j p).card = 2 := (mem_filter.mp h).2
    exact allowed j p (by omega)

end CoverEnergy
