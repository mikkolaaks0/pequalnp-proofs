import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/-!
A marked transition on the left cannot have rank at most one
when the opposite reader has a blank colour and two single edits.
The proof only appends that transition to blank-free words of
length at most two. It needs none of the extra assumptions on the
other flags, nonzero states, determinants or mismatched pairs.
The coordinate definitions follow SharpThree.
-/
namespace LastFlag

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev W (n : ℕ) := Fin n → ℤ
abbrev V := W 3
abbrev Mat (n : ℕ) := Fin n → W n
abbrev EndW (n : ℕ) := W n →ₗ[ℤ] W n
abbrev Test := V →ₗ[ℤ] ℤ
abbrev Out (n : ℕ) := K → W n →ₗ[ℤ] Test
abbrev D : L := (none,false)
abbrev U : L := (none,true)
abbrev F (i : K) : L := (some i,false)
abbrev G (i : K) : L := (some i,true)

variable {n : ℕ}

def go (A : L → EndW n) (x : W n) (w : List L) :=
  w.foldl (fun z e => A e z) x

def good (w : List L) (k : K) := ∀ e ∈ w, e.2 = true ∨ e.1 = some k


-- A triangular table of four independent columns cannot fit.
theorem triangle (a b c d : V) (f g h k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ha : h a = 0) (hb : h b = 0) (hc : h c ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c = 0) (kd : k d ≠ 0) : False := by
  let v : Fin 4 → V := ![a,b,c,d]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l a + (w 1 * l b + (w 2 * l c + w 3 * l d)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel k
      rw [ka,kb,kc] at e
      exact (mul_eq_zero.mp (show w 3 * k d = 0 by simpa using e)).resolve_right kd
    have h2 : w 2 = 0 := by
      have e := rel h
      rw [ha,hb,h3] at e
      exact (mul_eq_zero.mp (show w 2 * h c = 0 by simpa using e)).resolve_right hc
    have h1 : w 1 = 0 := by
      have e := rel g
      rw [ga,h2,h3] at e
      exact (mul_eq_zero.mp (show w 1 * g b = 0 by simpa using e)).resolve_right gb
    have h0 : w 0 = 0 := by
      have e := rel f
      rw [h1,h2,h3] at e
      exact (mul_eq_zero.mp (show w 0 * f a = 0 by simpa using e)).resolve_right fa
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

def right (C : Out 3) (i : K) (z : V) : Test where
  toFun w := C i w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]


def action (T : Mat n) : EndW n where
  toFun x i := ∑ j, T i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def dot (b : W n) : W n →ₗ[ℤ] ℤ where
  toFun x := ∑ j, b j * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def form (C : K → Fin 3 → W n) (k : K) (y : W n) : Test where
  toFun x := ∑ i, ∑ j, C k i j * x i * y j
  map_add' x z := by
    simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def output (C : K → Fin 3 → W n) : Out n := fun k =>
  { toFun := form C k
    map_add' := by
      intro y z
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
        Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro b y
      apply LinearMap.ext
      intro x
      simp only [LinearMap.smul_apply,form,LinearMap.coe_mk,AddHom.coe_mk,
        Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }

theorem update {R T : Mat n} {u b : W n}
    (h : ∀ i j, T i j = R i j + u i * b j) (z : W n) :
    action T z = action R z + dot b z • u := by
  funext i
  change (∑ j, T i j * z j) = (∑ j, R i j * z j) + (∑ j, b j * z j) * u i
  simp only [h,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring


-- Cross multiplication lets us use the rational rank hypothesis
-- without changing the state space used for the word tests.
theorem onLine (M : Mat 3)
    (rank : ∃ u : K → ℚ, ∀ z, ∃ a : ℚ,
      ((Matrix.of M).map (Int.castRingHom ℚ)).mulVec z = a • u)
    (x z : V) (i : K) :
    action M x i • action M z = action M z i • action M x := by
  obtain ⟨u,h⟩ := rank
  have move (t : V) : ∃ a : ℚ, ∀ j, (action M t j : ℚ) = a * u j := by
    obtain ⟨a,e⟩ := h (fun j => (t j : ℚ))
    refine ⟨a, fun j => ?_⟩
    have eq := congrFun e j
    change (∑ k : K, (M j k : ℚ) * (t k : ℚ)) = a * u j at eq
    change ((∑ k : K, M j k * t k : ℤ) : ℚ) = _
    rw [Int.cast_sum, ← eq]
    exact Finset.sum_congr rfl fun k _ => Int.cast_mul _ _
  obtain ⟨a,ha⟩ := move x
  obtain ⟨b,hb⟩ := move z
  funext j
  change action M x i * action M z j = action M z i * action M x j
  rw [← Int.cast_inj (α := ℚ),Int.cast_mul,Int.cast_mul,ha,ha,hb,hb]
  ring

set_option maxHeartbeats 4200000 in
theorem noLine (A B : L → EndW 3) (x y₀ d u u₂ : V)
    (r v v₂ : Test) (C : Out 3) (m : K)
    (line : ∀ z : V, ∀ i : K,
      A (G m) x i • A (G m) z = A (G m) z i • A (G m) x)
    (red : ∀ z, B (G 0) z = B (F 0) z + r z • d)
    (blue : ∀ z, B (F 1) z = B (F 0) z + v z • u)
    (green : ∀ z, B (F 2) z = B (F 0) z + v₂ z • u₂)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : K,
      C c (go B y₀ w.reverse) (go A x w) ≠ 0 ↔ good w c) : False := by
  let L₀ := A (G m)
  let p := L₀ x
  let y := B (G m) y₀
  let κ := fun c => right C c p
  have live (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : good w c) : C c (go B y₀ w.reverse) (go A x w) ≠ 0 := (ok w h l c).2 e
  have dead (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : ¬good w c) : C c (go B y₀ w.reverse) (go A x w) = 0 :=
    not_ne_iff.mp (fun h' => e ((ok w h l c).1 h'))
  have pn : p ≠ 0 := by
    have e : C 0 y p ≠ 0 := live [G m] 0 (by simp [G]) (by simp) (by simp [good,G])
    intro z
    exact e (by rw [z,map_zero])
  have see (z t : V) (k : K) (hit : C k t (L₀ z) ≠ 0) : κ k t ≠ 0 := by
    intro miss
    apply pn
    funext i
    have eq : p i • L₀ z = L₀ z i • p := line z i
    have e := congrArg (C k t) eq
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,show C k t p = 0 from miss,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hit
  have hide (z t : V) (k i : K)
      (hit : C i t (L₀ z) ≠ 0) (miss : C k t (L₀ z) = 0) : κ k t = 0 := by
    by_contra active
    apply hit
    have ne : L₀ z = 0 := by
      funext j
      have eq : p j • L₀ z = L₀ z j • p := line z j
      have e := congrArg (C k t) eq
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,miss,mul_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_right active
    rw [ne,map_zero]
  let T := B (F 0)
  let Q := B (F 1)
  let S := B (F 2)
  let H := B (G 0)
  let a := T y
  let b := Q y
  let c := S y
  have h : ∀ z, H z = T z + r z • d := red
  have q : ∀ z, Q z = T z + v z • u := blue
  have s : ∀ z, S z = T z + v₂ z • u₂ := green
  have a0 : κ 0 a ≠ 0 :=
    see (go A x [F 0]) a 0 (live [F 0,G m] 0 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have a1 : κ 1 a = 0 :=
    hide (go A x [F 0]) a 1 0
      (live [F 0,G m] 0 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
      (dead [F 0,G m] 1 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have a2 : κ 2 a = 0 :=
    hide (go A x [F 0]) a 2 0
      (live [F 0,G m] 0 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
      (dead [F 0,G m] 2 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have b1 : κ 1 b ≠ 0 :=
    see (go A x [F 1]) b 1 (live [F 1,G m] 1 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have b2 : κ 2 b = 0 :=
    hide (go A x [F 1]) b 2 1
      (live [F 1,G m] 1 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
      (dead [F 1,G m] 2 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have c1 : κ 1 c = 0 :=
    hide (go A x [F 2]) c 1 2
      (live [F 2,G m] 2 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
      (dead [F 2,G m] 1 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have c2 : κ 2 c ≠ 0 :=
    see (go A x [F 2]) c 2 (live [F 2,G m] 2 (by simp [F,G]) (by simp) (by simp [good,F,G] <;> decide))
  have s1 : κ 1 (H y) ≠ 0 :=
    see (go A x [G 0]) (H y) 1 (live [G 0,G m] 1 (by simp [G]) (by simp) (by simp [good,G] <;> decide))
  have s2 : κ 2 (H y) ≠ 0 :=
    see (go A x [G 0]) (H y) 2 (live [G 0,G m] 2 (by simp [G]) (by simp) (by simp [good,G] <;> decide))
  have aa2 : κ 2 (T a) = 0 :=
    hide (go A x [F 0,F 0]) (T a) 2 0
      (live [F 0,F 0,G m] 0 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [F 0,F 0,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
  have bb2 : κ 2 (Q b) = 0 :=
    hide (go A x [F 1,F 1]) (Q b) 2 1
      (live [F 1,F 1,G m] 1 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [F 1,F 1,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
  have cc1 : κ 1 (S c) = 0 :=
    hide (go A x [F 2,F 2]) (S c) 1 2
      (live [F 2,F 2,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [F 2,F 2,G m] 1 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
  have ha2 : κ 2 (H a) = 0 :=
    hide (go A x [G 0,F 0]) (H a) 2 0
      (live [G 0,F 0,G m] 0 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [G 0,F 0,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
  have hb2 : κ 2 (H b) = 0 :=
    hide (go A x [G 0,F 1]) (H b) 2 1
      (live [G 0,F 1,G m] 1 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [G 0,F 1,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
  have hc1 : κ 1 (H c) = 0 :=
    hide (go A x [G 0,F 2]) (H c) 1 2
      (live [G 0,F 2,G m] 2 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))
      (dead [G 0,F 2,G m] 1 (by simp [F,G]) (by simp [F,G]) (by simp [good,F,G] <;> decide))

  -- Green is invisible on the sole edit from red to blue,
  -- and blue is invisible on the edit from red to green.
  rw [h,map_add,map_smul,smul_eq_mul,show κ 2 (T y) = 0 from a2,zero_add] at s2
  rw [h,map_add,map_smul,smul_eq_mul,show κ 1 (T y) = 0 from a1,zero_add] at s1
  have rd : κ 2 d ≠ 0 := fun e => s2 (by rw [e,mul_zero])
  have bd : κ 1 d ≠ 0 := fun e => s1 (by rw [e,mul_zero])
  have vy : v y ≠ 0 := by
    intro e
    have e' : b = a := by change Q y = T y; rw [q,e,zero_smul,add_zero]
    exact b1 (by rw [e']; exact a1)
  have vy₂ : v₂ y ≠ 0 := by
    intro e
    have e' : c = a := by change S y = T y; rw [s,e,zero_smul,add_zero]
    exact c2 (by rw [e']; exact a2)
  have bu : κ 2 u = 0 := by
    have e : κ 2 (Q y) = 0 := b2
    rw [q,map_add,map_smul,smul_eq_mul,show κ 2 (T y) = 0 from a2,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left vy
  have gu : κ 1 u₂ = 0 := by
    have e : κ 1 (S y) = 0 := c1
    rw [s,map_add,map_smul,smul_eq_mul,show κ 1 (T y) = 0 from a1,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left vy₂
  rw [q,map_add,map_smul,smul_eq_mul,bu,mul_zero,add_zero] at bb2
  rw [s,map_add,map_smul,smul_eq_mul,gu,mul_zero,add_zero] at cc1
  -- The red updating row annihilates three independent starts.
  rw [h,map_add,map_smul,smul_eq_mul,aa2,zero_add] at ha2
  rw [h,map_add,map_smul,smul_eq_mul,bb2,zero_add] at hb2
  rw [h,map_add,map_smul,smul_eq_mul,cc1,zero_add] at hc1
  have ra := (mul_eq_zero.mp ha2).resolve_right rd
  have rb := (mul_eq_zero.mp hb2).resolve_right rd
  have rc := (mul_eq_zero.mp hc1).resolve_right bd
  exact triangle a b c y (κ 0) (κ 1) (κ 2) r
    a0 a1 b1 a2 b2 c2 ra rb rc (fun e => s2 (by rw [e,zero_mul]))

end LastFlag

set_option maxHeartbeats 3200000 in
open LastFlag in
theorem OG.Sfa4ddc8ca6a3a74ba8722df27a049acd : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A B : L → M) (x y : V) (C : Fin 3 → M),
  fit A ![2,1,1] ![1,1,0] ∧
  fit B ![0,1,1] ![0,1,1] ∧
  (∀ i j, B (some 0, false) i j = B (none, false) i j ∧ B (some 0, true) i j = B (none, true) i j) ∧
  (∀ e, run B y [e] ≠ 0) ∧ (∀ e, e ≠ (none, false) → run A x [e] ≠ 0) ∧
  (∀ d : I, ¬ (∃ u : I → ℚ, ∀ z, ∃ a : ℚ, ((Matrix.of (B (some d, true))).map (Int.castRingHom ℚ)).mulVec z = a • u)) ∧
  (∃ d : I, (∃ u : I → ℚ, ∀ z, ∃ a : ℚ, ((Matrix.of (A (some d, true))).map (Int.castRingHom ℚ)).mulVec z = a • u) ∧
    run A x [(none, false), (some d, true)] = 0 ∧
    (Matrix.of fun c j : I => (run B y [(some d, true), (some c, false)] j : ℚ)).det ≠ 0 ∧
    ∀ c₁ c₂ : I, c₁ ≠ c₂ → run A x [(some c₁, false), (some c₂, false), (some d, true)] = 0 ∨ run B y [(some d, true), (some c₂, false), (some c₁, false)] = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,_,⟨d,r,_,hb⟩,base,_,_,_,⟨m,rank,_⟩,ok⟩
  obtain ⟨a₀,b₀,h₀,e₀⟩ := hb 0
  obtain ⟨a₁,b₁,h₁,e₁⟩ := hb 1
  obtain ⟨a₂,b₂,h₂,e₂⟩ := hb 2
  have left : ∀ i j, B (F 0) i j = B D i j := fun i j => (base i j).1
  apply noLine (fun l => action (A l)) (fun l => action (B l))
    x y d (a₁ 0) (a₂ 0) (dot r) (dot (b₁ 0)) (dot (b₂ 0)) (output C) m
  · exact onLine (A (G m)) rank x
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (e₀ i j).2
  · apply update
    intro i j
    rw [left]
    simpa [F,D,Fin.sum_univ_succ] using (e₁ i j).1
  · apply update
    intro i j
    rw [left]
    simpa [F,D,Fin.sum_univ_succ] using (e₂ i j).1
  · exact ok
