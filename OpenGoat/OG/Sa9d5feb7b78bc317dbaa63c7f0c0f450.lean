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
Opposite scans of width three. We exclude a common linear factor
for the three scores by considering just a few short words.
The coordinate definitions follow SharpThree.
-/
namespace CommonFactor

abbrev K := Fin 3
abbrev L := Option K × Bool
abbrev W (n : ℕ) := Fin n → ℤ
abbrev V := W 3
abbrev Mat (n : ℕ) := Fin n → W n
abbrev EndW (n : ℕ) := W n →ₗ[ℤ] W n
abbrev Test := V →ₗ[ℤ] ℤ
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


-- Here the common factor is on the left. No triple is needed.
-- On the right assume only that red and green share the input row
-- of their rank-one updates, and that blue differs from red by
-- one outer product.
theorem noLeft (A B : L → EndW 3) (x y d d₂ u : V)
    (r v common : Test) (κ : K → Test)
    (red : ∀ z, B (G 0) z = B (F 0) z + r z • d)
    (green : ∀ z, B (G 2) z = B (F 2) z + r z • d₂)
    (blue : ∀ z, B (F 1) z = B (F 0) z + v z • u)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : K,
      common (go A x w) * κ c (go B y w.reverse) ≠ 0 ↔ good w c) : False := by
  have live (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : good w c) : common (go A x w) ≠ 0 ∧ κ c (go B y w.reverse) ≠ 0 := by
    have ne := (ok w h l c).2 e
    exact ⟨fun z => ne (by rw [z,zero_mul]), fun z => ne (by rw [z,mul_zero])⟩
  have dead (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : ¬ good w c) : common (go A x w) * κ c (go B y w.reverse) = 0 :=
    not_ne_iff.mp (fun h' => e ((ok w h l c).1 h'))

  let T := B (F 0)
  let Q := B (F 1)
  let S := B (F 2)
  let H := B (G 0)
  let J := B (G 2)
  let a := T y
  let b := Q y
  let c := S y
  have h : ∀ z, H z = T z + r z • d := red
  have j : ∀ z, J z = S z + r z • d₂ := green
  have q : ∀ z, Q z = T z + v z • u := blue
  have a0 : κ 0 a ≠ 0 :=
    (live [F 0] 0 (by decide) (by decide) (by unfold good; decide)).2
  have a1 : κ 1 a = 0 :=
    (mul_eq_zero.mp (dead [F 0] 1 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 0] 0 (by decide) (by decide) (by unfold good; decide)).1
  have a2 : κ 2 a = 0 :=
    (mul_eq_zero.mp (dead [F 0] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 0] 0 (by decide) (by decide) (by unfold good; decide)).1
  have b1 : κ 1 b ≠ 0 :=
    (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
  have b2 : κ 2 b = 0 :=
    (mul_eq_zero.mp (dead [F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).1
  have c0 : κ 0 c = 0 :=
    (mul_eq_zero.mp (dead [F 2] 0 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 2] 2 (by decide) (by decide) (by unfold good; decide)).1
  have c2 : κ 2 c ≠ 0 :=
    (live [F 2] 2 (by decide) (by decide) (by unfold good; decide)).2
  have s2 : κ 2 (H y) ≠ 0 :=
    (live [G 0] 2 (by decide) (by decide) (by unfold good; decide)).2
  have t0 : κ 0 (J y) ≠ 0 :=
    (live [G 2] 0 (by decide) (by decide) (by unfold good; decide)).2
  have aa2 : κ 2 (T a) = 0 :=
    (mul_eq_zero.mp (dead [F 0,F 0] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)).1
  have bb2 : κ 2 (Q b) = 0 :=
    (mul_eq_zero.mp (dead [F 1,F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 1,F 1] 1 (by decide) (by decide) (by unfold good; decide)).1
  have cc0 : κ 0 (S c) = 0 :=
    (mul_eq_zero.mp (dead [F 2,F 2] 0 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [F 2,F 2] 2 (by decide) (by decide) (by unfold good; decide)).1
  have ha2 : κ 2 (H a) = 0 :=
    (mul_eq_zero.mp (dead [G 0,F 0] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [G 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)).1
  have hb2 : κ 2 (H b) = 0 :=
    (mul_eq_zero.mp (dead [G 0,F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [G 0,F 1] 1 (by decide) (by decide) (by unfold good; decide)).1
  have jc0 : κ 0 (J c) = 0 :=
    (mul_eq_zero.mp (dead [G 2,F 2] 0 (by decide) (by decide) (by unfold good; decide))).resolve_left
      (live [G 2,F 2] 2 (by decide) (by decide) (by unfold good; decide)).1

  -- Red and green repeats give two zeros for the same row.
  rw [h,map_add,map_smul,smul_eq_mul,show κ 2 (T y) = 0 from a2,zero_add] at s2
  rw [j,map_add,map_smul,smul_eq_mul,show κ 0 (S y) = 0 from c0,zero_add] at t0
  have rd : κ 2 d ≠ 0 := fun e => s2 (by rw [e,mul_zero])
  have gd : κ 0 d₂ ≠ 0 := fun e => t0 (by rw [e,mul_zero])
  rw [h,map_add,map_smul,smul_eq_mul,aa2,zero_add] at ha2
  rw [j,map_add,map_smul,smul_eq_mul,cc0,zero_add] at jc0
  have ra := (mul_eq_zero.mp ha2).resolve_right rd
  have rc := (mul_eq_zero.mp jc0).resolve_right gd
  -- The blue and red starts have the same (zero) green output.
  -- Their difference is nonzero, so the entire rank-one edit is
  -- invisible to green. The third start is also killed by r.
  have vy : v y ≠ 0 := by
    intro e
    have e' : b = a := by change Q y = T y; rw [q,e,zero_smul,add_zero]
    exact b1 (by rw [e']; exact a1)
  have bu : κ 2 u = 0 := by
    have e : κ 2 (Q y) = 0 := b2
    rw [q,map_add,map_smul,smul_eq_mul,show κ 2 (T y) = 0 from a2,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left vy
  rw [q,map_add,map_smul,smul_eq_mul,bu,mul_zero,add_zero] at bb2
  rw [h,map_add,map_smul,smul_eq_mul,bb2,zero_add] at hb2
  have rb := (mul_eq_zero.mp hb2).resolve_right rd
  exact triangle a b c y (κ 0) (κ 1) (κ 2) r
    a0 a1 b1 a2 b2 c2 ra rb rc (fun e => s2 (by rw [e,zero_mul]))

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

theorem update {R T : Mat n} {u b : W n}
    (h : ∀ i j, T i j = R i j + u i * b j) (z : W n) :
    action T z = action R z + dot b z • u := by
  funext i
  change (∑ j, T i j * z j) = (∑ j, R i j * z j) + (∑ j, b j * z j) * u i
  simp only [h,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring


-- Separate the two factors, for arbitrary input states.
theorem score {C : K → Mat 3} {p q : V} {c : K}
    (h : ∀ i j, C c i j = p i * q j) (x y : V) :
    (∑ i, ∑ j, C c i j * x i * y j) = dot p x * dot q y := by
  change _ = (∑ i, p i * x i) * (∑ j, q j * y j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h]; ring

end CommonFactor

set_option maxHeartbeats 3200000 in
open CommonFactor in
theorem OG.Sa9d5feb7b78bc317dbaa63c7f0c0f450 : let I := Fin 3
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
  (∃ ν : V, ∃ κ : Fin 3 → V, ∀ c i j, C c i j = ν i * κ c j) ∧
  fit A ![2,1,1] ![0,1,0] ∧
  fit B ![0,1,1] ![0,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run

  rintro ⟨A,B,x,y,C,⟨ν,κ,hC⟩,_,⟨d,r,_,hb⟩,ok⟩
  obtain ⟨a₀,b₀,h₀,e₀⟩ := hb 0
  obtain ⟨a₁,b₁,h₁,e₁⟩ := hb 1
  obtain ⟨a₂,b₂,h₂,e₂⟩ := hb 2
  have left : ∀ i j, B (F 0) i j = B D i j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (e₀ i j).1
  apply noLeft (fun l => action (A l)) (fun l => action (B l))
    x y d (fun i => d i + h₂ 0 * a₂ 0 i) (a₁ 0)
    (dot r) (dot (b₁ 0)) (dot ν) (fun k => dot (κ k))
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (e₀ i j).2
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (e₂ i j).2
  · apply update
    intro i j
    rw [left]
    simpa [F,D,Fin.sum_univ_succ] using (e₁ i j).1
  · intro w h l k
    rw [← score (hC k)]
    exact ok w h l k
