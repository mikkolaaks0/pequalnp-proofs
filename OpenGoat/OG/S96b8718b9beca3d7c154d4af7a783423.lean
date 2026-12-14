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
When two colours are ignored by the right reader, opposite scans
of width three cannot pass the mixed triples if the remaining
right colour performs its one read after checking the deletion bit.
Neither the left layout nor the rank of the left green update
is needed. Coordinate definitions follow SharpThree.
-/
namespace TwoMisses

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

-- Two distinguished states and one nonzero state invisible to both
-- tests exhaust the three available coordinates.
theorem span (a b p : V) (f g h : Test)
    (fa : f a ≠ 0) (fb : f b = 0) (fp : f p = 0)
    (ga : g a = 0) (gb : g b ≠ 0) (gp : g p = 0)
    (np : p ≠ 0) (ha : h a = 0) (hb : h b = 0) (hp : h p = 0)
    (x : V) : h x = 0 := by
  by_contra nx
  let v : Fin 4 → V := ![p,a,b,x]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l p + (w 1 * l a + (w 2 * l b + w 3 * l x)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel h
      rw [hp,ha,hb] at e
      exact (mul_eq_zero.mp (show w 3 * h x = 0 by simpa using e)).resolve_right nx
    have h1 : w 1 = 0 := by
      have e := rel f
      rw [fp,fb,h3] at e
      exact (mul_eq_zero.mp (show w 1 * f a = 0 by simpa using e)).resolve_right fa
    have h2 : w 2 = 0 := by
      have e := rel g
      rw [gp,ga,h3] at e
      exact (mul_eq_zero.mp (show w 2 * g b = 0 by simpa using e)).resolve_right gb
    have h0 : w 0 = 0 := by
      by_contra h0
      apply np
      funext i
      have hp0 : w 0 • p = 0 := by simpa [Fin.sum_univ_succ,v,h1,h2,h3] using hw
      have e : w 0 * p i = 0 := congrFun hp0 i
      exact (mul_eq_zero.mp e).resolve_left h0
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

theorem separate (P M : EndW 3) (u : V) (v : Test)
    (step : ∀ z, M z = P z + v z • u) (a b : V) (f g : Test)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0) (gb : g (M b) ≠ 0)
    (za : f (P a) = 0) (zb : f (P b) = 0) (zg : g (P b) = 0) : False := by
  rw [step,map_add,map_smul,smul_eq_mul,za,zero_add] at fa
  rw [step,map_add,map_smul,smul_eq_mul,zb,zero_add] at fb
  rw [step,map_add,map_smul,smul_eq_mul,zg,zero_add] at gb
  have fu : f u ≠ 0 := fun h => fa (by rw [h,mul_zero])
  have vb := (mul_eq_zero.mp fb).resolve_right fu
  exact gb (by rw [vb,zero_mul])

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

theorem dependent (a b c d : V) (f g : Test)
    (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d ≠ 0) :
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • a + s • b = 0 := by
  by_contra n
  let v : Fin 4 → V := ![a,b,c,d]
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have rel (l : Test) : w 0 * l a + (w 1 * l b + (w 2 * l c + w 3 * l d)) = 0 := by
      have e := congrArg l hw
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simpa [Fin.sum_univ_succ,v] using e
    have h3 : w 3 = 0 := by
      have e := rel g
      rw [ga,gb,gc] at e
      exact (mul_eq_zero.mp (show w 3 * g d = 0 by simpa using e)).resolve_right gd
    have h2 : w 2 = 0 := by
      have e := rel f
      rw [fa,fb,h3] at e
      exact (mul_eq_zero.mp (show w 2 * f c = 0 by simpa using e)).resolve_right fc
    have h01 : w 0 • a + w 1 • b = 0 := by
      simpa [Fin.sum_univ_succ,v,h2,h3] using hw
    have h0 : w 0 = 0 := by
      by_contra u
      exact n ⟨_,_,Or.inl u,h01⟩
    have h1 : w 1 = 0 := by
      by_contra u
      exact n ⟨_,_,Or.inr u,h01⟩
    intro j
    fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3
  have n4 := li.fintype_card_le_finrank
  simp only [V,W,Module.finrank_pi,Fintype.card_fin] at n4
  exact (by decide : ¬ (4 : ℕ) ≤ 3) n4

theorem along (a b c d : V) (f g h k : Test)
    (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d ≠ 0)
    (ka : k a ≠ 0) (ha : h a = 0) : h b = 0 := by
  by_contra hb
  exact triangle a b c d k h f g ka ha hb fa fb fc ga gb gc gd

def right (C : Out 3) (i : K) (z : V) : Test where
  toFun w := C i w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]


abbrev Form := V →ₗ[ℤ] Test

def atState (f : Form) (z : V) : Test where
  toFun w := f w z
  map_add' a b := by rw [map_add,LinearMap.add_apply]
  map_smul' a b := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]

-- Every test killing the two displayed states kills the whole
-- plane on which the third functional vanishes.
theorem onPlane (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) (z : V) (kz : k z = 0) : l z = 0 := by
  by_contra n
  exact triangle a b z c f g l k fa ga gb la lb n ka kb kz kc

theorem block (a b : V) (f g : Test) (e : f a ≠ 0) (z : f b = 0)
    (h : g a = 0) (k : g b ≠ 0) (p q : ℤ)
    (i : p • a + q • b = 0) : p = 0 ∧ q = 0 := by
  constructor
  · have l := congrArg f i
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,z,mul_zero,
      add_zero,map_zero] at l
    exact (mul_eq_zero.mp l).resolve_right e
  · have l := congrArg g i
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h,mul_zero,
      zero_add,map_zero] at l
    exact (mul_eq_zero.mp l).resolve_right k

theorem reach (P M : EndW 3) (u a b : V) (v f g : Test)
    (step : ∀ z, M z = P z + v z • u)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (dep : ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • P a + s • P b = 0)
    (l : Test) (la : l (M a) = 0) (lb : l (M b) = 0) : l u = 0 := by
  obtain ⟨r,s,n,e⟩ := dep
  let k := r * v a + s * v b
  have eq : r • M a + s • M b = k • u := by
    rw [step,step,smul_add,smul_add,add_add_add_comm,e,zero_add,smul_smul,smul_smul,
      ← add_smul]
  have nk : k ≠ 0 := by
    intro z
    rw [z,zero_smul] at eq
    obtain ⟨r0,s0⟩ := block _ _ f g fa fb ga gb r s eq
    exact n.elim (fun h => h r0) (fun h => h s0)
  have h := congrArg l eq
  rw [map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,la,lb,
    mul_zero,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left nk

theorem plane (P M : EndW 3) (x u a b : V) (v f g : Test)
    (step : ∀ z, M z = P z + v z • u) (px : P x = 0)
    (inj : ∀ z, M z = 0 → z = 0)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (dep : ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r • P a + s • P b = 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) : l x = 0 := by
  obtain ⟨r,s,n,e⟩ := dep
  let k := r * v a + s * v b
  have eq : M (r • a + s • b) = k • u := by
    rw [map_add,map_smul,map_smul,step,step,smul_add,smul_add,
      add_add_add_comm,e,zero_add,smul_smul,smul_smul,← add_smul]
  have nk : k ≠ 0 := by
    intro z
    rw [z,zero_smul,map_add,map_smul,map_smul] at eq
    rcases n with n|n
    · have h := congrArg f eq
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fb,mul_zero,
        add_zero,map_zero] at h
      exact n ((mul_eq_zero.mp h).resolve_right fa)
    · have h := congrArg g eq
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ga,mul_zero,
        zero_add,map_zero] at h
      exact n ((mul_eq_zero.mp h).resolve_right gb)
  have hz : k • x - v x • (r • a + s • b) = 0 := by
    apply inj
    rw [map_sub,map_smul,map_smul,eq,step,px,zero_add,smul_comm,sub_self]
  have h := congrArg l hz
  simp only [map_sub,map_smul,map_add,la,lb,map_zero,add_zero,sub_zero,
    smul_eq_mul,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left nk


-- A common zero for three independent rows in dimension three is zero.
theorem rigid (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (fb : f b = 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (z : V) (fz : f z = 0) (gz : g z = 0) (kz : k z = 0) : z = 0 := by
  by_contra nz
  exact kc (span a b z f g k fa fb fz ga gb gz nz ka kb kz c)

theorem faithful (M : EndW 3) (a b c : V) (f g k : Test)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0) (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (ka : k (M a) = 0) (kb : k (M b) = 0) (kc : k (M c) ≠ 0)
    (z : V) (e : M z = 0) : z = 0 := by
  apply rigid a b c (f.comp M) (g.comp M) (k.comp M) fa fb ga gb ka kb kc z <;>
    rw [LinearMap.comp_apply,e,map_zero]

theorem basis (a b c : V) (f g k : Test)
    (fa : f a ≠ 0) (ga : g a = 0) (gb : g b ≠ 0)
    (ka : k a = 0) (kb : k b = 0) (kc : k c ≠ 0)
    (l : Test) (la : l a = 0) (lb : l b = 0) (lc : l c = 0) (z : V) : l z = 0 := by
  by_contra n
  exact triangle a b c z f g k l fa ga gb ka kb kc la lb lc n

-- A rank-one update cannot distinguish two live inputs if both
-- original images vanish.
theorem previous (P M : EndW 3) (u : V) (v : Test)
    (step : ∀ z, M z = P z + v z • u) (a b : V) (f g : Test)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0) (gb : g (M b) ≠ 0) :
    P a ≠ 0 ∨ P b ≠ 0 := by
  by_cases ea : P a = 0
  · right
    intro eb
    exact separate P M u v step a b f g fa fb gb
      (by rw [ea,map_zero]) (by rw [eb,map_zero]) (by rw [eb,map_zero])
  · exact Or.inl ea

-- The two original states are on the same line if the old map
-- kills them both and its rank-one update is injective.
theorem transportKernel (P M : EndW 3) (u : V) (v : Test)
    (step : ∀ z, M z = P z + v z • u) (a b : V) (f : Test)
    (fa : f (M a) ≠ 0) (pa : P a = 0) (pb : P b = 0)
    (inj : ∀ z, M z = 0 → z = 0) (l : Test) (la : l a = 0) : l b = 0 := by
  have va : v a ≠ 0 := by
    intro z
    exact fa (by rw [step,pa,z,zero_smul,zero_add,map_zero])
  have e : v a • b - v b • a = 0 := by
    apply inj
    rw [map_sub,map_smul,map_smul,step,step,pa,pb,zero_add,zero_add,smul_comm,sub_self]
  have z := congrArg l e
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,la,mul_zero,sub_zero,map_zero] at z
  exact (mul_eq_zero.mp z).resolve_left va


theorem witness (a : V) (ne : a ≠ 0) : ∃ h : Test, h a ≠ 0 := by
  by_contra! z
  apply ne
  funext i
  let h : Test :=
    { toFun := fun u => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact z h

-- A common zero in the last dimension of a pair of rows.
theorem follows (a b c d : V) (f g h : Test)
    (fa : f a = 0) (fb : f b = 0) (fc : f c ≠ 0)
    (ga : g a = 0) (gb : g b = 0) (gc : g c = 0) (gd : g d ≠ 0)
    (ne : a ≠ 0) (ha : h a = 0) : h b = 0 := by
  obtain ⟨k,ka⟩ := witness a ne
  exact along a b c d f g h k fa fb fc ga gb gc gd ka ha


-- On the common zero of two rows f,g, a third pair ρ,τ is not
-- identically zero. If J and R differ by one outer product and
-- send one fixed input into the indicated kernels, their correction
-- cannot contribute to the cross product measured by θ.
theorem oneFlag (R J : EndW 3) (d : V) (r : Test) (n b a z α : V)
    (f g ρ τ θ k : Test)
    (st : ∀ i, J i = R i + r i • d)
    (fa : f a ≠ 0) (ga : g a = 0) (gz : g z ≠ 0)
    (fn : f n = 0) (gn : g n = 0) (nn : n ≠ 0) (θn : θ n = 0)
    (hit : ρ n ≠ 0 ∨ τ n ≠ 0)
    (comb : ∀ i, ρ i = 0 → τ i = 0 → θ i = 0)
    (rbf : f (R b) = 0) (rbg : g (R b) = 0)
    (rf : f (R α) = 0) (rg : g (R α) = 0)
    (jρ : ρ (J α) = 0) (jτ : τ (J α) = 0) (live : k (J α) ≠ 0) :
    θ (J b) = 0 := by
  have act : r α ≠ 0 := by
    intro e
    have old : J α = R α := by rw [st,e,zero_smul,add_zero]
    rw [← old] at rf rg
    have cut := along (J α) n a z f g
    rcases hit with seen|seen
    · exact seen (cut ρ k rf fn fa rg gn ga gz live jρ)
    · exact seen (cut τ k rf fn fa rg gn ga gz live jτ)
  have old := follows n (R α) a z f g θ fn rf fa gn rg ga gz nn θn
  have vis := comb _ jρ jτ
  rw [st,map_add,map_smul,smul_eq_mul,old,zero_add] at vis
  have hd := (mul_eq_zero.mp vis).resolve_left act
  rw [st,map_add,map_smul,smul_eq_mul,hd,mul_zero,add_zero]
  exact follows n (R b) a z f g θ fn rbf fa gn rbg ga gz nn θn

set_option maxHeartbeats 24000000 in
theorem noMixed (A B : L → EndW 3) (x u y d : V)
    (C : Out 3) (v r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U)
    (he : B (G 1) = B U)
    (u₀ u₁ e₀ e₁ : V) (v₀ v₁ β : Test)
    (jstep : ∀ z, A (G 0) z = A (F 0) z + v₀ z • u₀)
    (lstep : ∀ z, A (G 1) z = A (F 1) z + v₁ z • u₁)
    (sstep : ∀ z, B (F 2) z = B D z + β z • e₀)
    (wstep : ∀ z, B (G 2) z = B (F 2) z + r z • e₁)
    (lm : ∀ z, A U z = A D z + v z • u)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      w.length ≤ 3 → (w.length ≤ 2 ∨ ((∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false)) →
      ∀ k : K, C k (go B y w.reverse) (go A x w) ≠ 0 ↔ good w k) :
    False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 3) (b : w.length ≤ 2 ∨ ((∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false))
      (e : good w k) : C k (go B y w.reverse) (go A x w) ≠ 0 :=
    (ok w h l b k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 3) (b : w.length ≤ 2 ∨ ((∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false))
      (e : ¬ good w k) : C k (go B y w.reverse) (go A x w) = 0 :=
    not_ne_iff.mp (fun h' => e ((ok w h l b k).1 h'))
  let f := C 0
  let g := C 1
  let k := C 2
  let P := A D
  let M := A U
  let R := A (F 0)
  let Q := A (F 1)
  let J := A (G 0)
  let T := B D
  let H := B U
  let a := R x
  let b := Q x
  let p := P x
  let c := J x
  let q := M x
  let t := T y
  let s := T t
  let w := H y
  let h := T w
  have step : ∀ z, M z = P z + v z • u := lm
  have toggle : ∀ z, H z = T z + r z • d := rm
  have a0 : f t a ≠ 0 := by
    simpa [go,hb] using live [F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have a1 : g t a = 0 := by
    simpa [go,hb] using dead [F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have a2 : k t a = 0 := by
    simpa [go,hb] using dead [F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have b0 : f t b = 0 := by
    simpa [go,hc] using dead [F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have b1 : g t b ≠ 0 := by
    simpa [go,hc] using live [F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have b2 : k t b = 0 := by
    simpa [go,hc] using dead [F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have p0 : f t p = 0 := by
    simpa [go] using dead [D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have p1 : g t p = 0 := by
    simpa [go] using dead [D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have p2 : k t p = 0 := by
    simpa [go] using dead [D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have c2 : k w c ≠ 0 := by
    simpa [go,hd] using live [G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have q2 : k w q ≠ 0 := by
    simpa [go] using live [U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have aa0 : f s (R a) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have aa1 : g s (R a) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have aa2 : k s (R a) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have bb0 : f s (Q b) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have bb1 : g s (Q b) ≠ 0 := by
    simpa [go,hc] using live [F 1,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have bb2 : k s (Q b) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pa0 : f s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pa1 : g s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pa2 : k s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pb0 : f s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pb1 : g s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pb2 : k s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have ma0 : f h (M a) ≠ 0 := by
    simpa [go,hb] using live [F 0,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have ma1 : g h (M a) = 0 := by
    simpa [go,hb] using dead [F 0,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have ma2 : k h (M a) = 0 := by
    simpa [go,hb] using dead [F 0,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mb0 : f h (M b) = 0 := by
    simpa [go,hc] using dead [F 1,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mb1 : g h (M b) ≠ 0 := by
    simpa [go,hc] using live [F 1,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mb2 : k h (M b) = 0 := by
    simpa [go,hc] using dead [F 1,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have ja2 : k h (J a) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jb2 : k h (J b) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jp2 : k h (J p) = 0 := by
    simpa [go,hd] using dead [D,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rc0 : f (H t) (R c) ≠ 0 := by
    simpa [go,hb,hd] using live [G 0,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rc1 : g (H t) (R c) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rc2 : k (H t) (R c) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qc0 : f (H t) (Q c) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qc1 : g (H t) (Q c) ≠ 0 := by
    simpa [go,hc,hd] using live [G 0,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qc2 : k (H t) (Q c) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pc0 : f (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pc1 : g (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pc2 : k (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mc2 : k (H w) (M c) ≠ 0 := by
    simpa [go,hd] using live [G 0,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jc2 : k (H w) (J c) ≠ 0 := by
    simpa [go,hd] using live [G 0,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rma0 : f (T (H t)) (R (M a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rma1 : g (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rma2 : k (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rmb0 : f (T (H t)) (R (M b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qmb0 : f (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qmb1 : g (T (H t)) (Q (M b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qmb2 : k (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rpc0 : f (H s) (R (P c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,D,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qpc1 : g (H s) (Q (P c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,D,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mra0 : f (T h) (M (R a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mra1 : g (T h) (M (R a)) = 0 := by
    simpa [go,hb] using dead [F 0,F 0,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mra2 : k (T h) (M (R a)) = 0 := by
    simpa [go,hb] using dead [F 0,F 0,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqb0 : f (T h) (M (Q b)) = 0 := by
    simpa [go,hc] using dead [F 1,F 1,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqb1 : g (T h) (M (Q b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,F 1,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqb2 : k (T h) (M (Q b)) = 0 := by
    simpa [go,hc] using dead [F 1,F 1,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pja0 : f (T (H t)) (P (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pja1 : g (T (H t)) (P (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pja2 : k (T (H t)) (P (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pjb0 : f (T (H t)) (P (J b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pjb1 : g (T (H t)) (P (J b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pjb2 : k (T (H t)) (P (J b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpa0 : f (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpa1 : g (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpa2 : k (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpb0 : f (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpb1 : g (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jpb2 : k (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jma0 : f (T (H w)) (J (M a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,U,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jmb0 : f (T (H w)) (J (M b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jmb1 : g (T (H w)) (J (M b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,U,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mja0 : f (T (H w)) (M (J a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mja1 : g (T (H w)) (M (J a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mjb0 : f (T (H w)) (M (J b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mjb1 : g (T (H w)) (M (J b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rrq0 : f (H s) (R (R q)) ≠ 0 := by
    simpa [go,hb] using live [U,F 0,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rrq1 : g (H s) (R (R q)) = 0 := by
    simpa [go,hb] using dead [U,F 0,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rrq2 : k (H s) (R (R q)) = 0 := by
    simpa [go,hb] using dead [U,F 0,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qqq0 : f (H s) (Q (Q q)) = 0 := by
    simpa [go,hc] using dead [U,F 1,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qqq1 : g (H s) (Q (Q q)) ≠ 0 := by
    simpa [go,hc] using live [U,F 1,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qqq2 : k (H s) (Q (Q q)) = 0 := by
    simpa [go,hc] using dead [U,F 1,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have prc0 : f (H s) (P (R c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have prc1 : g (H s) (P (R c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have prc2 : k (H s) (P (R c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pqc0 : f (H s) (P (Q c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1,D] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pqc1 : g (H s) (P (Q c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1,D] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have pqc2 : k (H s) (P (Q c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1,D] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mrc0 : f (H h) (M (R c)) ≠ 0 := by
    simpa [go,hb,hd] using live [G 0,F 0,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mrc1 : g (H h) (M (R c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mrc2 : k (H h) (M (R c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqc0 : f (H h) (M (Q c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1,U] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqc1 : g (H h) (M (Q c)) ≠ 0 := by
    simpa [go,hc,hd] using live [G 0,F 1,U] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have mqc2 : k (H h) (M (Q c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1,U] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jrq0 : f (H h) (J (R q)) ≠ 0 := by
    simpa [go,hb,hd] using live [U,F 0,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jrq1 : g (H h) (J (R q)) = 0 := by
    simpa [go,hb,hd] using dead [U,F 0,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jrq2 : k (H h) (J (R q)) = 0 := by
    simpa [go,hb,hd] using dead [U,F 0,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jqq0 : f (H h) (J (Q q)) = 0 := by
    simpa [go,hc,hd] using dead [U,F 1,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jqq1 : g (H h) (J (Q q)) ≠ 0 := by
    simpa [go,hc,hd] using live [U,F 1,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jqq2 : k (H h) (J (Q q)) = 0 := by
    simpa [go,hc,hd] using dead [U,F 1,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)

  -- At s there are two independent outputs. The two images under
  -- P have to fit in the one remaining dimension. At h, the update
  -- M separates the two colours, so the common line becomes visible.
  have dep := dependent (P a) (P b) (R a) (Q b) (f s) (g s)
    pa0 pb0 aa0 pa1 pb1 aa1 bb1
  have ku : k h u = 0 := reach P M u a b v (f h) (g h) step
    ma0 mb0 ma1 mb1 dep (k h) ma2 mb2
  have kpa : k h (P a) = 0 := by
    rw [step,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at ma2
    exact ma2
  have kpb : k h (P b) = 0 := by
    rw [step,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at mb2
    exact mb2
  obtain ⟨j,l,kn,ls,fs,gs,ks,jn,lh,lk⟩ :
      ∃ (j : V) (l : Form), k h (P j) = 0 ∧ l s (P j) = 0 ∧
        f s (P j) = 0 ∧ g s (P j) = 0 ∧ k s (P j) = 0 ∧
        (j = a ∨ j = b) ∧ l h (P j) ≠ 0 ∧ (l = f ∨ l = g) := by
    by_cases c₁ : f h (P a) = 0
    · by_cases c₂ : f h (P b) = 0
      · have c₃ : g h (P b) ≠ 0 := fun e => separate P M u v step a b
          (f h) (g h) ma0 mb0 mb1 c₁ c₂ e
        exact ⟨b,g,kpb,pb1,pb0,pb1,pb2,Or.inr rfl,c₃,Or.inr rfl⟩
      · exact ⟨b,f,kpb,pb0,pb0,pb1,pb2,Or.inr rfl,c₂,Or.inl rfl⟩
    · exact ⟨a,f,kpa,pa0,pa0,pa1,pa2,Or.inl rfl,c₁,Or.inl rfl⟩
  let n := P j
  have nn : n ≠ 0 := by
    intro e
    exact lh (show l h n = 0 by rw [e,map_zero])
  have dark : ∀ z, k s z = 0 :=
    span (R a) (Q b) n (f s) (g s) (k s) aa0 bb0 fs aa1 bb1 gs nn aa2 bb2 ks
  have wy : w = t + r y • d := toggle y
  have hy : h = s + r y • T d := by
    change T w = T t + r y • T d
    rw [wy,map_add,map_smul]
  have ry : r y ≠ 0 := by
    intro e
    have e' : h = s := by rw [hy,e,zero_smul,add_zero]
    exact lh (by rw [e']; exact ls)
  -- Two different positions for the marked blank both give a
  -- nonzero common zero, by changing it to its unmarked counterpart.
  have middle : ∀ z, k (T (H t)) z = 0 := by
    have e := previous P M u v step (J a) (J b) (f (T (H w))) (g (T (H w)))
      mja0 mjb0 mjb1
    have baseSpan := span (R (M a)) (Q (M b))
    rcases e with e|e
    · exact baseSpan (P (J a)) (f (T (H t))) (g (T (H t))) (k (T (H t)))
        rma0 qmb0 pja0 rma1 qmb1 pja1 e rma2 qmb2 pja2
    · exact baseSpan (P (J b)) (f (T (H t))) (g (T (H t))) (k (T (H t)))
        rma0 qmb0 pjb0 rma1 qmb1 pjb1 e rma2 qmb2 pjb2
  have ending : ∀ z, k (T h) z = 0 := by
    have baseSpan := span (M (R a)) (M (Q b))
    have impossible := separate P M u v step a b
      ((f (T (H w))).comp J) ((g (T (H w))).comp J) jma0 jmb0 jmb1
    by_cases ea : J (P a) = 0
    · have eb : J (P b) ≠ 0 := by
        intro eb
        exact impossible (by rw [LinearMap.comp_apply,ea,map_zero])
          (by rw [LinearMap.comp_apply,eb,map_zero]) (by rw [LinearMap.comp_apply,eb,map_zero])
      exact baseSpan (J (P b)) (f (T h)) (g (T h)) (k (T h))
        mra0 mqb0 jpb0 mra1 mqb1 jpb1 eb mra2 mqb2 jpb2
    · exact baseSpan (J (P a)) (f (T h)) (g (T h)) (k (T h))
        mra0 mqb0 jpa0 mra1 mqb1 jpa1 ea mra2 mqb2 jpa2
  have wt : T (H t) = T s + r t • T d := by
    change T (H t) = T (T t) + _
    rw [toggle,map_add,map_smul]
  -- The right states s,h,w form a basis. For a third-colour
  -- observation zero at h the whole image of T is invisible.
  obtain ⟨o,oh,ow⟩ : ∃ o : V, k h o = 0 ∧ k w o ≠ 0 := by
    by_cases px : p = 0
    · refine ⟨q,?_,q2⟩
      change k h (M x) = 0
      have ep : P x = 0 := px
      rw [step,ep,zero_add,map_smul,smul_eq_mul,ku,mul_zero]
    · exact ⟨c,span a b p (f t) (g t) ((k h).comp J)
        a0 b0 p0 a1 b1 p1 px ja2 jb2 jp2 x,c2⟩
  have rightBasis := basis s h w (atState f (R a)) (atState l n) (atState k o)
    aa0 ls lh (dark _) oh ow
  have quiet (z : V) (hz : k h z = 0) (i : V) : k (T i) z = 0 := by
    have e := middle z
    have e' := hz
    rw [hy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,dark,zero_add] at e'
    have ed := (mul_eq_zero.mp e').resolve_left ry
    rw [wt,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ed,mul_zero,add_zero] at e
    exact rightBasis ((atState k z).comp T) e (ending z) hz i
  have ot : k t o = 0 := quiet o oh y

  -- Only triples with at least one keep and one flag are now
  -- tested. This leaves an exceptional case. We determine what the
  -- two right blank transitions and the left start have to do in it.
  have rt : r t = 0 := by
    by_contra rt
    have carry (z : V) (hide : k t z = 0) (active : k w z ≠ 0) : k (H t) z ≠ 0 := by
      have nz : k d z ≠ 0 := by
        intro ez
        exact active (by rw [wy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          smul_eq_mul,hide,ez,mul_zero,add_zero])
      rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,show k (T t) z = 0 from dark z,zero_add]
      exact mul_ne_zero rt nz
    have pc : P c = 0 :=
      rigid (R c) (Q c) o (f (H t)) (g (H t)) (k (H t))
        rc0 qc0 rc1 qc1 rc2 qc2 (carry o ot ow) (P c) pc0 pc1 pc2

    -- Suppose h still has a nonzero green row. The three right
    -- states just shown to be green-blind must be on the line of s.
    -- This forces t and h to be on the same line.
    have off : ∀ z, k h z = 0 := by
      intro z
      by_contra active
      have line (i : V) (ki : ∀ e, k i e = 0) (m : Test) (ms : m s = 0) : m i = 0 :=
        along s i h w (atState k z) (atState k o) m (atState f (R a))
          (dark _) (ki _) active (dark _) (ki _) oh ow aa0 ms
      have td : l (T d) n ≠ 0 := by
        intro e
        have ln : l h n ≠ 0 := lh
        rw [hy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          smul_eq_mul,e,mul_zero,add_zero] at ln
        exact ln ls
      have ts : l (T s) n ≠ 0 := by
        intro e
        have mid : l (T (H t)) n = 0 := line _ middle (atState l n) ls
        rw [wt,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          smul_eq_mul,e,zero_add] at mid
        exact mul_ne_zero rt td mid
      have th : l (T h) n = 0 := line _ ending (atState l n) ls
      have move (m : Test) (e : m h = 0) : m t = 0 :=
        along h t s w ((atState l n).comp T) (atState k o) m (atState k z)
          th ls ts oh ot (dark _) ow active e
      have back (m : Test) (e : m t = 0) : m h = 0 :=
        along t h s w ((atState l n).comp T) (atState k o) m (atState f a)
          ls th ts ot oh (dark _) ow a0 e
      have px : P x = 0 :=
        rigid a b z (f t) (g t) (k h) a0 b0 a1 b1 (back (atState k a) a2)
          (back (atState k b) b2) active p p0 p1 (back (atState k p) p2)
      have ah := back (atState k a) a2
      have bh := back (atState k b) b2
      have qh : k h (M x) = 0 := by
        rw [step,px,zero_add,map_smul,smul_eq_mul,ku,mul_zero]
      have xh : k h x = 0 := by
        by_contra nx
        have allM := basis a b x (f t) (g t) (k h) a0 a1 b1 ah bh nx ((k h).comp M)
          ma2 mb2 qh
        exact active (span (M (R a)) (M (Q b)) n (f (T h)) (g (T h)) (k h)
          mra0 mqb0 (line _ ending (atState f n) fs)
          mra1 mqb1 (line _ ending (atState g n) gs)
          nn (allM _) (allM _) kn z)
      have pull := onPlane a b z (f t) (g t) (k h) a0 a1 b1 ah bh active
      have ch : k h c = 0 := pull ((k h).comp J) ja2 jb2 x xh
      have jh : k h j = 0 := by
        rcases jn with e|e
        · rw [e]; exact ah
        · rw [e]; exact bh
      have same := along c x j z ((l h).comp P) (k h)
      have cx (m : Test) (e : m c = 0) : m x = 0 :=
        same m (k w) (by rw [LinearMap.comp_apply,pc,map_zero])
          (by rw [LinearMap.comp_apply,px,map_zero]) lh ch xh jh active c2 e
      have ia : k (H t) a = 0 := cx ((k (H t)).comp R) rc2
      have ib : k (H t) b = 0 := cx ((k (H t)).comp Q) qc2
      exact carry c (move (atState k c) ch) c2 (pull (k (H t)) ia ib c ch)

    -- Now the green row vanishes on all T-images. The other right
    -- letters in the proof have green row proportional to k d.
    have silence (i z : V) : k (T i) z = 0 := quiet z (off z) i
    have shift (i z : V) : k (H i) z = r i * k d z := by
      rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,silence,zero_add]
    have proj (i z : V) (e : k (H i) z ≠ 0) : k d z ≠ 0 := by
      intro ez
      exact e (by rw [shift,ez,mul_zero])
    have darkC := proj y c c2
    have darkM := proj w (M c) mc2
    have darkJ := proj w (J c) jc2
    -- If r s is nonzero, the two kept-colour images and the
    -- red-flagged start form a basis killed by P.
    have rs : r s = 0 := by
      by_contra active
      have wh : k (H s) c ≠ 0 := by rw [shift]; exact mul_ne_zero active darkC
      have closed := rigid (R (R q)) (Q (Q q)) c (f (H s)) (g (H s)) (k (H s))
        rrq0 qqq0 rrq1 qqq1 rrq2 qqq2 wh
      have pr := closed (P (R c)) prc0 prc1 prc2
      have pq := closed (P (Q c)) pqc0 pqc1 pqc2
      exact lh (basis (R c) (Q c) c (f (H t)) (g (H t)) (k (H t))
        rc0 rc1 qc1 rc2 qc2 (carry c (silence y c) c2) ((l h).comp P)
        (by rw [LinearMap.comp_apply,pr,map_zero])
        (by rw [LinearMap.comp_apply,pq,map_zero])
        (by rw [LinearMap.comp_apply,pc,map_zero]) j)
    have rh : r h ≠ 0 := by
      intro e
      exact rt (onPlane s h w (atState f (R a)) (atState l n) (atState k o)
        aa0 ls lh (dark _) oh ow r rs e t ot)
    -- At W h the third row is active, making both left flag maps
    -- injective. The same plane test applies to M and to M after J.
    have clean (z : V) (e : k (H h) z = 0) : k d z = 0 := by
      rw [shift] at e
      exact (mul_eq_zero.mp e).resolve_left rh
    have im := faithful M (R c) (Q c) c (f (H h)) (g (H h)) (k d)
      mrc0 mqc0 mrc1 mqc1 (clean _ mrc2) (clean _ mqc2) darkM
    have ij := faithful J (R q) (Q q) c (f (H h)) (g (H h)) (k d)
      jrq0 jqq0 jrq1 jqq1 (clean _ jrq2) (clean _ jqq2) darkJ
    have depJ := dependent (P (J a)) (P (J b)) (R (M a)) (Q (M b))
      (f (T (H t))) (g (T (H t))) pja0 pjb0 rma0 pja1 pjb1 rma1 qmb1
    have inSpan := plane (P.comp J) (M.comp J) x u a b (v.comp J)
      (f (T (H w))) (g (T (H w))) (fun i => step (J i)) pc
      (fun z e => ij z (im (J z) e)) mja0 mjb0 mja1 mjb1 depJ
    have ps0 : f s p = 0 := inSpan ((f s).comp P) pa0 pb0
    have ps1 : g s p = 0 := inSpan ((g s).comp P) pa1 pb1
    have ps : l s p = 0 := by
      rcases lk with e|e
      · rw [e]; exact ps0
      · rw [e]; exact ps1
    have pt : l t p = 0 := by
      rcases lk with e|e
      · rw [e]; exact p0
      · rw [e]; exact p1
    have ph : l h p = 0 :=
      onPlane s t w (atState f (R a)) r (atState k o) aa0 rs rt (dark _) ot ow
        (atState l p) ps pt h oh
    have px : P x = 0 := by
      by_contra nz
      -- A second nonzero state invisible at s must be on the line of n.
      have nz' : p ≠ 0 := nz
      have pull := along p n (R a) (Q b) (f s) (g s)
      obtain ⟨e,ne⟩ : ∃ e : Test, e p ≠ 0 := by
        by_contra! h
        apply nz'
        funext i
        let g : Test :=
          { toFun := fun z => z i
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact h g
      exact lh (pull (l h) e ps0 fs aa0 ps1 gs aa1 bb1 ne ph)
    have back := transportKernel P M u v step c x (k d) darkM pc px im
    have ca : k d a = 0 := back ((k d).comp R)
      (by change k d (R c) = 0; rw [shift] at rc2; exact (mul_eq_zero.mp rc2).resolve_left rt)
    have cb : k d b = 0 := back ((k d).comp Q)
      (by change k d (Q c) = 0; rw [shift] at qc2; exact (mul_eq_zero.mp qc2).resolve_left rt)
    exact darkC (plane P M c u a b v (f h) (g h) step pc im
      ma0 mb0 ma1 mb1 dep (k d) ca cb)


  have sameT : H t = s := by
    change H t = T t
    rw [toggle,rt,zero_smul,add_zero]
  rw [sameT] at pc0 pc1 middle rma0 rmb0 qmb1
  have hideC : k h (P c) = 0 :=
    along n (P c) (R a) (Q b) (f s) (g s) (k h) (l h)
      fs pc0 aa0 gs pc1 aa1 bb1 lh kn
  have hideM : k h (M c) = 0 := by
    rw [step,map_add,map_smul,smul_eq_mul,hideC,ku,mul_zero,zero_add]
  have marked : k d (M c) ≠ 0 := by
    intro e
    have old : k (H w) (M c) ≠ 0 := mc2
    rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,e,mul_zero,add_zero] at old
    exact old hideM
  have rs : r s = 0 := by
    by_contra nz
    have act : k (H s) (M c) ≠ 0 := by
      rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,middle,zero_add]
      exact mul_ne_zero nz marked
    have hard := rigid (R (R q)) (Q (Q q)) (M c) (f (H s)) (g (H s)) (k (H s))
      rrq0 qqq0 rrq1 qqq1 rrq2 qqq2 act
    have er := hard (P (R c)) prc0 prc1 prc2
    have eq := hard (P (Q c)) pqc0 pqc1 pqc2
    exact (previous P M u v step (R c) (Q c) (f (H h)) (g (H h))
      mrc0 mqc0 mqc1).elim (fun e => e er) (fun e => e eq)
  have sameS : H s = T s := by rw [toggle,rs,zero_smul,add_zero]
  rw [sameS] at rpc0 qpc1
  have pc : P c = 0 := by
    by_contra ne
    obtain ⟨e,act⟩ : ∃ e : Test, e (P c) ≠ 0 := by
      by_contra! h
      apply ne
      funext i
      let g : Test :=
        { toFun := fun z => z i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact h g
    have pull (i : V) (fi : f s i = 0) (gi : g s i = 0)
        (l : Test) (e' : l (P c) = 0) : l i = 0 :=
      along (P c) i (R a) (Q b) (f s) (g s) l e
        pc0 fi aa0 pc1 gi aa1 bb1 act e'
    exact separate P M u v step a b ((f (T s)).comp R) ((g (T s)).comp Q)
      rma0 rmb0 qmb1 (pull _ pa0 pa1 _ rpc0) (pull _ pb0 pb1 _ rpc0)
      (pull _ pb0 pb1 _ qpc1)
  have dependence := dependent (P (R c)) (P (Q c)) (R (R q)) (Q (Q q))
    (f (H s)) (g (H s)) prc0 pqc0 rrq0 prc1 pqc1 rrq1 qqq1
  have kill := reach P M u (R c) (Q c) v (f (H h)) (g (H h))
    step mrc0 mqc0 mrc1 mqc1 dependence (k (H h)) mrc2 mqc2
  have rh : r h = 0 := by
    have b : k (H h) (M c) = 0 := by
      rw [step,pc,zero_add,map_smul,smul_eq_mul,kill,mul_zero]
    rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ending,zero_add] at b
    exact (mul_eq_zero.mp b).resolve_right marked
  have reduced (i : V) : r (T i) = 0 :=
    onPlane s h w (atState f (R a)) (atState l n) (atState k o)
      aa0 ls lh (dark _) oh ow r rs rh (T i) (quiet o oh i)

  have jra0 : f (T h) (J (R a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,F 0,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jra1 : g (T h) (J (R a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,F 0,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jqb0 : f (T h) (J (Q b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,F 1,G 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jqb1 : g (T h) (J (Q b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,F 1,G 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)

  -- Three independent outputs of J. The last is invisible at T h,
  -- and cannot vanish, as J ∘ M separates a and b at T (H w).
  have jn0 : f (T h) (J n) = 0 := by
    change f (T h) (J (P j)) = 0
    rcases jn with z|z
    · rw [z]; exact jpa0
    · rw [z]; exact jpb0
  have jn1 : g (T h) (J n) = 0 := by
    change g (T h) (J (P j)) = 0
    rcases jn with z|z
    · rw [z]; exact jpa1
    · rw [z]; exact jpb1
  have alongN (m : Test) (z : V) (fz : f s z = 0) (gz : g s z = 0)
      (mn : m n = 0) : m z = 0 :=
    follows n z (R a) (Q b) (f s) (g s) m fs fz aa0 gs gz aa1 bb1 nn mn
  have jnz : J n ≠ 0 := by
    intro e
    let F' := (f (T (H w))).comp J
    let G' := (g (T (H w))).comp J
    have e₁ : F' n = 0 := by change f (T (H w)) (J n) = 0; rw [e,map_zero]
    have e₂ : G' n = 0 := by change g (T (H w)) (J n) = 0; rw [e,map_zero]
    exact separate P M u v step a b F' G' jma0 jmb0 jmb1
      (alongN _ _ pa0 pa1 e₁) (alongN _ _ pb0 pb1 e₁) (alongN _ _ pb0 pb1 e₂)
  rw [sameS] at prc0 prc1 pqc0 pqc1
  -- If T s detects the common blank direction n, the row m below
  -- is nonzero. Its composition with J cuts out the plane of a,b.
  -- This places x in that plane, and then forces P x = 0.
  have tsz : l (T s) n = 0 := by
    by_contra hit
    let m := (l (T s)).comp P
    have seen : m j ≠ 0 := hit
    obtain ⟨z,nz⟩ : ∃ z : V, m (J z) ≠ 0 := by
      by_contra! none
      exact seen (span (J (R a)) (J (Q b)) (J n) (f (T h)) (g (T h)) m
        jra0 jqb0 jn0 jra1 jqb1 jn1 jnz (none _) (none _) (none _) j)
    have mj (i : V) (z₀ : f (T s) (P i) = 0) (z₁ : g (T s) (P i) = 0) : m i = 0 := by
      change l (T s) (P i) = 0
      rcases lk with e|e
      · rw [e]; exact z₀
      · rw [e]; exact z₁
    rw [sameT] at pja0 pja1 pjb0 pjb1
    have mja := mj _ pja0 pja1
    have mjb := mj _ pjb0 pjb1
    have mc : m c = 0 := by change l (T s) (P c) = 0; rw [pc,map_zero]
    have pull := onPlane a b z (f t) (g t) (m.comp J) a0 a1 b1 mja mjb nz
    have px : P x = 0 := by
      by_contra ne
      have pf : f s p = 0 := pull ((f s).comp P) pa0 pb0 x mc
      have pg : g s p = 0 := pull ((g s).comp P) pa1 pb1 x mc
      have pt : l t p = 0 := by
        rcases lk with e|e
        · rw [e]; exact p0
        · rw [e]; exact p1
      have lt := follows p n (R a) (Q b) (f s) (g s) (l t)
        pf fs aa0 pg gs aa1 bb1 ne pt
      exact hit (along t s h w (atState l n) (atState k o) ((atState l n).comp T)
        (atState f a) lt ls lh ot (dark _) oh ow a0 ls)
    -- The image of P also has a nonzero direction missed by m's
    -- output row. Hence P x = P c = 0 makes x and c proportional.
    obtain ⟨i,hi,zero⟩ : ∃ i : V, P i ≠ 0 ∧ m i = 0 := by
      rcases previous P M u v step (J a) (J b) (f (T (H w))) (g (T (H w)))
        mja0 mjb0 mjb1 with ha|hb'
      · exact ⟨J a,ha,mja⟩
      · exact ⟨J b,hb',mjb⟩
    obtain ⟨η,hi'⟩ := witness _ hi
    have ex : m x = 0 := by change l (T s) (P x) = 0; rw [px,map_zero]
    have cx (z : Test) (zc : z c = 0) : z x = 0 :=
      along c x i j (η.comp P) m z (k w)
        (by rw [LinearMap.comp_apply,pc,map_zero])
        (by rw [LinearMap.comp_apply,px,map_zero]) hi' mc ex zero seen c2 zc
    rcases jn with e|e
    · rw [e] at seen
      exact seen (cx (m.comp R) (mj _ prc0 prc1))
    · rw [e] at seen
      exact seen (cx (m.comp Q) (mj _ pqc0 pqc1))
  -- Thus s and T s are on one line. The state T h must be outside
  -- that line, since M separates R c, Q c at T h.
  have forward (m : Test) (e : m s = 0) : m (T s) = 0 :=
    along s (T s) h w (atState l n) (atState k o) m (atState f (R a))
      ls tsz lh (dark _) (middle o) oh ow aa0 e
  have backward (m : Test) (e : m (T s) = 0) : m s = 0 :=
    along (T s) s h w (atState l n) (atState k o) m (atState f (R (M a)))
      tsz ls lh (middle o) (dark _) oh ow rma0 e
  have hh : H h = T h := by
    change H (T w) = T (T w)
    rw [toggle,reduced,zero_smul,add_zero]
  rw [hh] at mrc0 mqc0 mqc1
  have thz : l (T h) n ≠ 0 := by
    intro e
    have swap (m : Test) (z : m (T s) = 0) : m (T h) = 0 :=
      along s (T h) h w (atState l n) (atState k o) m (atState f (R a))
        ls e lh (dark _) (ending o) oh ow aa0 (backward m z)
    exact separate P M u v step (R c) (Q c) (f (T h)) (g (T h))
      mrc0 mqc0 mqc1 (swap (atState f _) prc0) (swap (atState f _) pqc0)
      (swap (atState g _) pqc1)
  have back (m : Test) (e : m s = 0) : m t = 0 :=
    along s t h w ((atState l n).comp T) (atState k o) m (atState f (R a))
      tsz ls thz (dark _) ot oh ow aa0 e
  have forth (m : Test) (e : m t = 0) : m s = 0 :=
    along t s h w ((atState l n).comp T) (atState k o) m (atState f a)
      ls tsz thz ot (dark _) oh ow a0 e

  -- Green distinguishes the formerly common right transition.
  let L' := A (G 1)
  let S := B (F 2)
  let W' := B (G 2)
  let α := A (F 2) x
  let ξ := A (G 2) x
  have sw : W' t = S t := by
    change B (G 2) t = B (F 2) t
    rw [wstep,rt,zero_smul,add_zero]
  have sg : ∀ z, S z = T z + β z • e₀ := sstep
  have rb0 : f s (R b) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rb1 : g s (R b) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qa0 : f s (Q a) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qa1 : g s (Q a) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rjb0 : f (T (H t)) (R (J b)) = 0 := by
    simpa [go,hb,hc,hd] using dead [F 1,G 0,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qjb1 : g (T (H t)) (Q (J b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rla0 : f (T (H t)) (R (L' a)) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,G 1,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have green2 : k (S y) α ≠ 0 := by
    simpa [go] using live [F 2] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have jgreen2 : k (S w) (J α) ≠ 0 := by
    simpa [go,hd] using live [F 2,G 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have lgreen2 : k (S w) (L' α) ≠ 0 := by
    simpa [go,he] using live [F 2,G 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rw0 : f (W' t) (R ξ) ≠ 0 := by
    simpa [go,hb] using live [G 2,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rw1 : g (W' t) (R ξ) = 0 := by
    simpa [go,hb] using dead [G 2,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rw2 : k (W' t) (R ξ) = 0 := by
    simpa [go,hb] using dead [G 2,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qw0 : f (W' t) (Q ξ) = 0 := by
    simpa [go,hc] using dead [G 2,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qw1 : g (W' t) (Q ξ) ≠ 0 := by
    simpa [go,hc] using live [G 2,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qw2 : k (W' t) (Q ξ) = 0 := by
    simpa [go,hc] using dead [G 2,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rx0 : f (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rx1 : g (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rx2 : k (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qx0 : f (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qx1 : g (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qx2 : k (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rjx0 : f (S (H t)) (R (J α)) = 0 := by
    simpa [go,hb,hd] using dead [F 2,G 0,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rjx1 : g (S (H t)) (R (J α)) = 0 := by
    simpa [go,hb,hd] using dead [F 2,G 0,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rjx2 : k (S (H t)) (R (J α)) = 0 := by
    simpa [go,hb,hd] using dead [F 2,G 0,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qjx0 : f (S (H t)) (Q (J α)) = 0 := by
    simpa [go,hc,hd] using dead [F 2,G 0,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qjx1 : g (S (H t)) (Q (J α)) = 0 := by
    simpa [go,hc,hd] using dead [F 2,G 0,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qjx2 : k (S (H t)) (Q (J α)) = 0 := by
    simpa [go,hc,hd] using dead [F 2,G 0,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rlx0 : f (S (H t)) (R (L' α)) = 0 := by
    simpa [go,hb,he] using dead [F 2,G 1,F 0] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rlx1 : g (S (H t)) (R (L' α)) = 0 := by
    simpa [go,hb,he] using dead [F 2,G 1,F 0] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have rlx2 : k (S (H t)) (R (L' α)) = 0 := by
    simpa [go,hb,he] using dead [F 2,G 1,F 0] 2 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qlx0 : f (S (H t)) (Q (L' α)) = 0 := by
    simpa [go,hc,he] using dead [F 2,G 1,F 1] 0 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qlx1 : g (S (H t)) (Q (L' α)) = 0 := by
    simpa [go,hc,he] using dead [F 2,G 1,F 1] 1 (by decide) (by decide) (by decide) (by unfold good; decide)
  have qlx2 : k (S (H t)) (Q (L' α)) = 0 := by
    simpa [go,hc,he] using dead [F 2,G 1,F 1] 2 (by decide) (by decide) (by decide) (by unfold good; decide)

  rw [sw] at rw0 rw1 rw2 qw0 qw1 qw2
  rw [sameT] at rjb0 qjb1 rla0 rjx0 rjx1 rjx2 qjx0 qjx1 qjx2
  rw [sameT] at rlx0 rlx1 rlx2 qlx0 qlx1 qlx2
  -- If β t vanishes then S t = s. Otherwise the three score rows
  -- at S t are independent. In both cases an invisible vector at
  -- S t is invisible at s as well.
  have lift (z : V) (fz : f (S t) z = 0) (gz : g (S t) z = 0) (kz : k (S t) z = 0) :
      f s z = 0 ∧ g s z = 0 := by
    by_cases zero : β t = 0
    · have eq : S t = s := by change S t = T t; rw [sg,zero,zero_smul,add_zero]
      rw [eq] at fz gz
      exact ⟨fz,gz⟩
    have old : k t α = 0 := back (atState k α) (dark _)
    have ke : k e₀ α ≠ 0 := by
      intro ez
      exact green2 (by rw [sg,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,ez,mul_zero,add_zero]; exact old)
    have ka : k (S t) α ≠ 0 := by
      rw [sg,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        show k (T t) α = 0 from dark _,zero_add]
      exact mul_ne_zero zero ke
    have eq := rigid (R ξ) (Q ξ) α (f (S t)) (g (S t)) (k (S t)) rw0 qw0 rw1 qw1 rw2 qw2 ka z fz gz kz
    simp [eq]
  let ρ := (f (T s)).comp R
  let τ := (g (T s)).comp Q
  have hide (i : V)
      (rf : f (S s) (R i) = 0) (rg : g (S s) (R i) = 0) (rk : k (S s) (R i) = 0)
      (qf : f (S s) (Q i) = 0) (qg : g (S s) (Q i) = 0) (qk : k (S s) (Q i) = 0) :
      ρ i = 0 ∧ τ i = 0 := by
    have pull (m : Form) (z : V) (e : m (S s) z = 0) : m (S t) z = 0 :=
      back ((atState m z).comp S) e
    have er := lift _ (pull _ _ rf) (pull _ _ rg) (pull _ _ rk)
    have eq := lift _ (pull _ _ qf) (pull _ _ qg) (pull _ _ qk)
    exact ⟨forward (atState f _) er.1,forward (atState g _) eq.2⟩
  have jhide := hide _ rjx0 rjx1 rjx2 qjx0 qjx1 qjx2
  have lhide := hide _ rlx0 rlx1 rlx2 qlx0 qlx1 qlx2
  have rzero := lift _ rx0 rx1 rx2
  have qzero := lift _ qx0 qx1 qx2
  -- The two old blank images lie on the line n. The marked blank
  -- separates their inputs, so at least one of ρ,τ must detect n.
  have hit : ρ n ≠ 0 ∨ τ n ≠ 0 := by
    by_contra! no
    exact separate P M u v step a b ρ τ rma0 rmb0 qmb1
      (alongN _ _ pa0 pa1 no.1) (alongN _ _ pb0 pb1 no.1) (alongN _ _ pb0 pb1 no.2)
  let θ : Test := τ n • ρ - ρ n • τ
  have cross (z : V) : θ z = τ n * ρ z - ρ n * τ z := by
    change (τ n • ρ - ρ n • τ) z = _
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have θn : θ n = 0 := by rw [cross,mul_comm,sub_self]
  have comb (i : V) (e : ρ i = 0) (z : τ i = 0) : θ i = 0 := by
    rw [cross,e,z,mul_zero,mul_zero,sub_self]
  -- Each marked colour now makes the same cross product vanish
  -- on an input whose two measured coordinates are on its own axis.
  have bj := oneFlag R J u₀ v₀ n b (R a) (Q b) α (f s) (g s) ρ τ θ (k (S w))
    jstep aa0 aa1 bb1 fs gs nn θn hit comb rb0 rb1 rzero.1 rzero.2 jhide.1 jhide.2 jgreen2
  have al := oneFlag Q L' u₁ v₁ n a (R a) (Q b) α (f s) (g s) ρ τ θ (k (S w))
    lstep aa0 aa1 bb1 fs gs nn θn hit comb qa0 qa1 qzero.1 qzero.2 lhide.1 lhide.2 lgreen2
  have er : ρ (J b) = 0 := rjb0
  have en : τ (J b) ≠ 0 := qjb1
  have em : ρ (L' a) ≠ 0 := rla0
  rw [cross,er,mul_zero,zero_sub,neg_eq_zero] at bj
  have rn := (mul_eq_zero.mp bj).resolve_right en
  rw [cross,rn,zero_mul,sub_zero] at al
  exact hit.elim (fun h => h rn) (fun h => h ((mul_eq_zero.mp al).resolve_right em))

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


end TwoMisses

set_option maxHeartbeats 2600000 in
open TwoMisses in
theorem OG.S96b8718b9beca3d7c154d4af7a783423 : let I := Fin 3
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
  fit A ![2,2,1] ![2,1,0] ∧
  fit B ![0,0,1] ![0,0,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → (w.length ≤ 2 ∨ ((∃ e ∈ w, e.2 = true) ∧ ∃ e ∈ w, e.2 = false)) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,⟨u,v,lu,lc⟩,⟨d,r,ru,rc⟩,ok⟩
  have hb : B (F 0) = B D := by
    obtain ⟨a,b,h,e⟩ := rc 0
    funext i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
  have hc : B (F 1) = B D := by
    obtain ⟨a,b,h,e⟩ := rc 1
    funext i j
    simpa [F,D,Fin.sum_univ_succ] using (e i j).1
  have hd : B (G 0) = B U := by
    obtain ⟨a,b,h,e⟩ := rc 0
    funext i j
    have f : B (some 0,false) i j = B (none,false) i j := congrFun (congrFun hb i) j
    simpa [G,U,Fin.sum_univ_succ,f,ru] using (e i j).2
  have he : B (G 1) = B U := by
    obtain ⟨a,b,h,e⟩ := rc 1
    funext i j
    have f : B (some 1,false) i j = B (none,false) i j := congrFun (congrFun hc i) j
    simpa [G,U,Fin.sum_univ_succ,f,ru] using (e i j).2
  obtain ⟨a,b,h,e⟩ := lc 0
  obtain ⟨a',b',h',e'⟩ := lc 1
  obtain ⟨ee,g,q,z⟩ := rc 2
  let u0 : V := fun i => u i
  let v0 : V := fun j => v j + (h 0 * b 0 j + h 1 * b 1 j)
  have f0 : ∀ i j, A (G 0) i j = A (F 0) i j + u0 i * v0 j := by
    intro i j
    simpa [G,F,u0,v0,Fin.sum_univ_succ] using (e i j).2
  let u1 : V := fun i => u i + h' 1 * a' 1 i
  let v1 : V := fun j => v j + h' 0 * b' 0 j
  have f1 : ∀ i j, A (G 1) i j = A (F 1) i j + u1 i * v1 j := by
    intro i j
    simpa [G,F,u1,v1,Fin.sum_univ_succ] using (e' i j).2
  let e1 : V := fun i => d i + q 0 * ee 0 i
  have sf : ∀ i j, B (F 2) i j = B D i j + ee 0 i * g 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (z i j).1
  have wf : ∀ i j, B (G 2) i j = B (F 2) i j + e1 i * r j := by
    intro i j
    simpa [G,F,e1,Fin.sum_univ_succ] using (z i j).2
  apply noMixed (fun l => action (A l)) (fun l => action (B l))
    x u y d (output C) (dot v) (dot r)
    (congrArg action hb) (congrArg action hc) (congrArg action hd) (congrArg action he)
    u0 u1 (ee 0) e1 (dot v0) (dot v1) (dot (g 0))
  · exact update f0
  · exact update f1
  · exact update sf
  · exact update wf
  · exact update lu
  · exact update ru
  · exact ok
