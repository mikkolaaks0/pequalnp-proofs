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


-- A kept letter cannot kill the last observable coordinate of an
-- already isolated colour. Indeed, the corresponding marked letter
-- preserves that coordinate. The updating column has a nonzero
-- component on a third colour, disallowing cancellation.
theorem transfer (P J : EndW 3) (z x u : V) (v f g : Test)
    (step : ∀ t, J t = P t + v t • u)
    (fx : f (P x) = 0) (jx : f (J x) ≠ 0)
    (fz : f (J z) = 0) (gz : g (J z) ≠ 0)
    (e : ℤ) (fe : f (P z) * e = 0) (ge : g (P z) * e = 0) : e = 0 := by
  by_contra active
  have pf := (mul_eq_zero.mp fe).resolve_right active
  have pg := (mul_eq_zero.mp ge).resolve_right active
  rw [step,map_add,map_smul,smul_eq_mul,fx,zero_add] at jx
  rw [step,map_add,map_smul,smul_eq_mul,pf,zero_add] at fz
  have fu : f u ≠ 0 := fun h => jx (by rw [h,mul_zero])
  have vz := (mul_eq_zero.mp fz).resolve_right fu
  exact gz (by rw [step,vz,zero_smul,add_zero,pg])

-- Here the common factor is on the right. Only red and blue need
-- a shared column, and only the blue and green rank-one updates on
-- the left are used.
theorem noRight (A B : L → EndW 3) (x y d u₁ u₂ : V)
    (r r₁ v₁ v₂ common : Test) (κ : K → Test)
    (red : ∀ z, B (G 0) z = B (F 0) z + r z • d)
    (blue : ∀ z, B (G 1) z = B (F 1) z + r₁ z • d)
    (step₁ : ∀ z, A (G 1) z = A (F 1) z + v₁ z • u₁)
    (step₂ : ∀ z, A (G 2) z = A (F 2) z + v₂ z • u₂)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : K,
      κ c (go A x w) * common (go B y w.reverse) ≠ 0 ↔ good w c) : False := by
  have live (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : good w c) : κ c (go A x w) ≠ 0 ∧ common (go B y w.reverse) ≠ 0 := by
    have ne := (ok w h l c).2 e
    exact ⟨fun z => ne (by rw [z,zero_mul]), fun z => ne (by rw [z,mul_zero])⟩
  have dead (w : List L) (c : K)
      (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none))
      (e : ¬ good w c) : κ c (go A x w) * common (go B y w.reverse) = 0 :=
    not_ne_iff.mp (fun h' => e ((ok w h l c).1 h'))

  let T := B (F 0)
  let Q := B (F 1)
  let S := B (F 2)
  let H := B (G 0)
  let J := B (G 1)
  let a := T y
  let b := Q y
  let c := S y
  let l := common.comp T
  have h : ∀ z, H z = T z + r z • d := red
  have j : ∀ z, J z = Q z + r₁ z • d := blue
  have bLive : common b ≠ 0 :=
    (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
  have ccLive : common (S c) ≠ 0 :=
    (live [F 2,F 2] 2 (by decide) (by decide) (by unfold good; decide)).2
  have hbLive : common (H b) ≠ 0 :=
    (live [G 0,F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
  have aaLive : common (T a) ≠ 0 :=
    (live [F 0,F 0] 0 (by decide) (by decide) (by unfold good; decide)).2
  have ajaLive : common (T (J a)) ≠ 0 :=
    (live [F 0,G 1,F 0] 0 (by decide) (by decide) (by unfold good; decide)).2
  have ab : common (T b) = 0 := by
    apply transfer (A (F 1)) (A (G 1)) (go A x [F 0]) x u₁ v₁
      (κ 2) (κ 0) step₁
    · exact (mul_eq_zero.mp (dead [F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 1] 2 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,G 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,F 1] 2 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have cb : common (S b) = 0 := by
    apply transfer (A (F 1)) (A (G 1)) (go A x [F 2]) x u₁ v₁
      (κ 0) (κ 2) step₁
    · exact (mul_eq_zero.mp (dead [F 1] 0 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 1] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 2,G 1] 0 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 2,G 1] 2 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 2,G 1] 2 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 2,F 1] 0 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 2,F 1] 2 (by decide) (by decide) (by unfold good; decide)
  have aab : common (T (T b)) = 0 := by
    apply transfer (A (F 1)) (A (G 1)) (go A x [F 0,F 0]) x u₁ v₁
      (κ 2) (κ 0) step₁
    · exact (mul_eq_zero.mp (dead [F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 1] 2 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,F 0,G 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,F 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,F 0,F 1] 2 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,F 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ahb : common (T (H b)) = 0 := by
    apply transfer (A (F 1)) (A (G 1)) (go A x [F 0,G 0]) x u₁ v₁
      (κ 2) (κ 0) step₁
    · exact (mul_eq_zero.mp (dead [F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 1] 2 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,G 0,G 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,G 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,G 0,G 1] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,G 0,F 1] 2 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,G 0,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ahc : common (T (H c)) = 0 := by
    apply transfer (A (F 2)) (A (G 2)) (go A x [F 0,G 0]) x u₂ v₂
      (κ 1) (κ 0) step₂
    · exact (mul_eq_zero.mp (dead [F 2] 1 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 2] 2 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 2] 1 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,G 0,G 2] 1 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,G 0,G 2] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,G 0,G 2] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,G 0,F 2] 1 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,G 0,F 2] 0 (by decide) (by decide) (by unfold good; decide)
  have ajb : common (T (J b)) = 0 := by
    apply transfer (A (F 1)) (A (G 1)) (go A x [F 0,G 1]) x u₁ v₁
      (κ 2) (κ 0) step₁
    · exact (mul_eq_zero.mp (dead [F 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 1] 1 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 1] 2 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,G 1,G 1] 2 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,G 1,G 1] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,G 1,G 1] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,G 1,F 1] 2 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,G 1,F 1] 0 (by decide) (by decide) (by unfold good; decide)
  have ajc : common (T (J c)) = 0 := by
    apply transfer (A (F 2)) (A (G 2)) (go A x [F 0,G 1]) x u₂ v₂
      (κ 1) (κ 0) step₂
    · exact (mul_eq_zero.mp (dead [F 2] 1 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 2] 2 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [G 2] 1 (by decide) (by decide) (by unfold good; decide)).1
    · exact (mul_eq_zero.mp (dead [F 0,G 1,G 2] 1 (by decide) (by decide) (by unfold good; decide))).resolve_right
        (live [F 0,G 1,G 2] 0 (by decide) (by decide) (by unfold good; decide)).2
    · exact (live [F 0,G 1,G 2] 0 (by decide) (by decide) (by unfold good; decide)).1
    · exact dead [F 0,G 1,F 2] 1 (by decide) (by decide) (by unfold good; decide)
    · exact dead [F 0,G 1,F 2] 0 (by decide) (by decide) (by unfold good; decide)

  -- T annihilates blue after applying the common row, whereas H
  -- does not. Thus the red updating row sees blue. Prepending red
  -- to either word kills both outputs, so l annihilates d.
  have rb : r b ≠ 0 := by
    intro e
    exact hbLive (by rw [h,e,zero_smul,add_zero,ab])
  have ld : l d = 0 := by
    have e : l (H b) = 0 := ahb
    rw [h,map_add,map_smul,smul_eq_mul,show l (T b) = 0 from aab,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left rb
  -- l ∘ H and l ∘ J distinguish the same two-colour inputs.
  -- On the initial state one is nonzero and the other vanishes.
  have hy : l (H y) ≠ 0 := by
    rw [h,map_add,map_smul,smul_eq_mul,ld,mul_zero,add_zero]
    exact aaLive
  have jy : l (J y) = 0 := by
    rw [j,map_add,map_smul,smul_eq_mul,ld,mul_zero,add_zero]
    exact ab
  exact triangle b c y a common (common.comp S) (l.comp H) (l.comp J)
    bLive cb ccLive ahb ahc hy ajb ajc jy ajaLive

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
theorem OG.S2a1b688af095cce454b043a218ad8b43 : let I := Fin 3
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
  (∃ κ : Fin 3 → V, ∃ ν : V, ∀ c i j, C c i j = κ c i * ν j) ∧
  fit A ![2,1,1] ![0,1,0] ∧
  fit B ![0,1,1] ![0,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ (w.length = 3 ∧ ∀ a ∈ w, a.1 ≠ none)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run

  rintro ⟨A,B,x,y,C,⟨κ,ν,hC⟩,⟨u,v,_,ha⟩,⟨d,r,_,hb⟩,ok⟩
  obtain ⟨a₀,b₀,h₀,e₀⟩ := hb 0
  obtain ⟨a₁,b₁,h₁,e₁⟩ := hb 1
  obtain ⟨l₁,m₁,s₁,z₁⟩ := ha 1
  obtain ⟨l₂,m₂,s₂,z₂⟩ := ha 2
  apply noRight (fun l => action (A l)) (fun l => action (B l))
    x y d u (fun i => u i + s₂ 0 * l₂ 0 i)
    (dot r) (dot (fun j => r j + h₁ 0 * b₁ 0 j))
    (dot (fun j => v j + s₁ 0 * m₁ 0 j)) (dot v) (dot ν) (fun k => dot (κ k))
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (e₀ i j).2
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (e₁ i j).2
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (z₁ i j).2
  · apply update
    intro i j
    simpa [F,G,Fin.sum_univ_succ] using (z₂ i j).2
  · intro w h l k
    rw [← score (hC k)]
    exact ok w h l k
