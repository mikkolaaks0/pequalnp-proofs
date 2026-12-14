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
If red, blue and the unmarked blank agree on the right, the
remaining colour must differ from them on the initial state.
This uses only words of length at most two and triples with one
blank in the middle. Right marked green can be arbitrary.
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


-- Span relations over the rational hull, using only integer rows.
def Covers (a b : V) : Prop := ∀ l : Test, l a = 0 → l b = 0

theorem Covers.symm {a b : V} (h : Covers a b) (nb : b ≠ 0) : Covers b a := by
  obtain ⟨q,hq⟩ := witness _ nb
  intro l lb
  let r : Test := q a • l - l a • q
  have act (z : V) : r z = q a * l z - l a * q z := by
    change (q a • l - l a • q) z = _
    rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  have z := h r (by rw [act,mul_comm,sub_self])
  rw [act,lb,mul_zero,zero_sub,neg_eq_zero] at z
  exact (mul_eq_zero.mp z).resolve_right hq

theorem Covers.map {a b : V} (h : Covers a b) (M : EndW 3) : Covers (M a) (M b) :=
  fun l => h (l.comp M)

theorem Covers.zero {a b : V} (h : Covers a b) (e : a = 0) : b = 0 := by
  by_contra n
  obtain ⟨l,hl⟩ := witness _ n
  exact hl (h l (by rw [e,map_zero]))

theorem Covers.only {a b : V} (h : Covers a b) (l : Test)
    (la : l a ≠ 0) (lb : l b = 0) : b = 0 := by
  by_contra ne
  exact la (h.symm ne l lb)

theorem nonzeroOfTest {a : V} (f : Test) (e : f a ≠ 0) : a ≠ 0 := by
  intro z
  exact e (by rw [z,map_zero])



theorem wipe (P M : EndW 3) (u a b n x y : V) (v f g k z w : Test)
    (step : ∀ i, M i = P i + v i • u)
    (fa : f (M a) ≠ 0) (fb : f (M b) = 0)
    (ga : g (M a) = 0) (gb : g (M b) ≠ 0)
    (ka : k (M a) = 0) (kb : k (M b) = 0)
    (pn : Covers n (P a)) (qn : Covers n (P b))
    (zn : z n = 0) (zx : z x ≠ 0) (wn : w n = 0)
    (wx : w x = 0) (wy : w y ≠ 0) : k n = 0 := by
  have dep := dependent (P a) (P b) x y z w (pn _ zn) (qn _ zn) zx
    (pn _ wn) (qn _ wn) wx wy
  have ku := reach P M u a b v f g step fa fb ga gb dep k ka kb
  rw [step,map_add,map_smul,smul_eq_mul,ku,mul_zero,add_zero] at ka kb
  rcases previous P M u v step a b f g fa fb gb with h|h
  · exact pn.symm h k ka
  · exact qn.symm h k kb

set_option maxHeartbeats 20000000 in
theorem mustMove (A B : L → EndW 3) (x u y d : V)
    (C : Out 3) (v r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U)
    (a₂ u₂ : V) (b₂ v₂ : Test)
    (green : B (F 2) y = B D y)
    (base₂ : ∀ z, A (F 2) z = A D z + b₂ z • a₂)
    (mark₂ : ∀ z, A (G 2) z = A (F 2) z + v₂ z • u₂)
    (lm : ∀ z, A U z = A D z + v z • u)
    (rm : ∀ z, B U z = B D z + r z • d)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 →
      w.length ≤ 3 → (w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a,(none,b),c]) →
      ∀ k : K, C k (go B y w.reverse) (go A x w) ≠ 0 ↔ good w k) : False := by
  have live (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 3) (b : w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a,(none,b),c])
      (e : good w k) : C k (go B y w.reverse) (go A x w) ≠ 0 :=
    (ok w h l b k).2 e
  have dead (w : List L) (k : K) (h : (w.filter fun e => e.1.isNone).length ≤ 1)
      (l : w.length ≤ 3) (b : w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a,(none,b),c])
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

  let S := A (F 2)
  let W' := A (G 2)
  let α := S x
  let ξ := B (G 2) y
  let t' := T (H t)
  have st : ∀ z, S z = P z + b₂ z • a₂ := base₂
  have sm : ∀ z, W' z = S z + v₂ z • u₂ := mark₂
  have a0 : f t a ≠ 0 := by
    simpa [go,hb] using live [F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have a1 : g t a = 0 := by
    simpa [go,hb] using dead [F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have a2 : k t a = 0 := by
    simpa [go,hb] using dead [F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have b0 : f t b = 0 := by
    simpa [go,hc] using dead [F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have b1 : g t b ≠ 0 := by
    simpa [go,hc] using live [F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have b2 : k t b = 0 := by
    simpa [go,hc] using dead [F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have p0 : f t p = 0 := by
    simpa [go] using dead [D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have p1 : g t p = 0 := by
    simpa [go] using dead [D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have p2 : k t p = 0 := by
    simpa [go] using dead [D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have c2 : k w c ≠ 0 := by
    simpa [go,hd] using live [G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have q2 : k w q ≠ 0 := by
    simpa [go] using live [U] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have aa0 : f s (R a) ≠ 0 := by
    simpa [go,hb] using live [F 0,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have aa1 : g s (R a) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have aa2 : k s (R a) = 0 := by
    simpa [go,hb] using dead [F 0,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have bb0 : f s (Q b) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have bb1 : g s (Q b) ≠ 0 := by
    simpa [go,hc] using live [F 1,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have bb2 : k s (Q b) = 0 := by
    simpa [go,hc] using dead [F 1,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pa0 : f s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pa1 : g s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pa2 : k s (P a) = 0 := by
    simpa [go,hb] using dead [F 0,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pb0 : f s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pb1 : g s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pb2 : k s (P b) = 0 := by
    simpa [go,hc] using dead [F 1,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have ma0 : f h (M a) ≠ 0 := by
    simpa [go,hb] using live [F 0,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have ma1 : g h (M a) = 0 := by
    simpa [go,hb] using dead [F 0,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have ma2 : k h (M a) = 0 := by
    simpa [go,hb] using dead [F 0,U] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have mb0 : f h (M b) = 0 := by
    simpa [go,hc] using dead [F 1,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have mb1 : g h (M b) ≠ 0 := by
    simpa [go,hc] using live [F 1,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have mb2 : k h (M b) = 0 := by
    simpa [go,hc] using dead [F 1,U] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rc0 : f (H t) (R c) ≠ 0 := by
    simpa [go,hb,hd] using live [G 0,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rc1 : g (H t) (R c) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rc2 : k (H t) (R c) = 0 := by
    simpa [go,hb,hd] using dead [G 0,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qc0 : f (H t) (Q c) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qc1 : g (H t) (Q c) ≠ 0 := by
    simpa [go,hc,hd] using live [G 0,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qc2 : k (H t) (Q c) = 0 := by
    simpa [go,hc,hd] using dead [G 0,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pc0 : f (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pc1 : g (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pc2 : k (H t) (P c) = 0 := by
    simpa [go,hd] using dead [G 0,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rma0 : f (T (H t)) (R (M a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rma1 : g (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rma2 : k (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb0 : f (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb1 : g (T (H t)) (Q (M b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb2 : k (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have x2 : k t α ≠ 0 := by
    simpa [go,green] using live [F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sa0 : f s (S a) = 0 := by
    simpa [go,hb,green] using dead [F 0,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sa1 : g s (S a) = 0 := by
    simpa [go,hb,green] using dead [F 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sb0 : f s (S b) = 0 := by
    simpa [go,hc,green] using dead [F 1,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sb1 : g s (S b) = 0 := by
    simpa [go,hc,green] using dead [F 1,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sc0 : f (H t) (S c) = 0 := by
    simpa [go,hd,green] using dead [G 0,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sc1 : g (H t) (S c) = 0 := by
    simpa [go,hd,green] using dead [G 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sc2 : k (H t) (S c) ≠ 0 := by
    simpa [go,hd,green] using live [G 0,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sq0 : f (H t) (S q) = 0 := by
    simpa [go,green] using dead [U,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sq1 : g (H t) (S q) = 0 := by
    simpa [go,green] using dead [U,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sq2 : k (H t) (S q) ≠ 0 := by
    simpa [go,green] using live [U,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have sma0 : f (T (H t)) (S (M a)) = 0 := by
    simpa [go,hb,green] using dead [F 0,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have sma1 : g (T (H t)) (S (M a)) = 0 := by
    simpa [go,hb,green] using dead [F 0,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have sma2 : k (T (H t)) (S (M a)) = 0 := by
    simpa [go,hb,green] using dead [F 0,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have smb0 : f (T (H t)) (S (M b)) = 0 := by
    simpa [go,hc,green] using dead [F 1,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have smb1 : g (T (H t)) (S (M b)) = 0 := by
    simpa [go,hc,green] using dead [F 1,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have smb2 : k (T (H t)) (S (M b)) = 0 := by
    simpa [go,hc,green] using dead [F 1,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wa0 : f (T ξ) (W' a) ≠ 0 := by
    simpa [go,hb] using live [F 0,G 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wa1 : g (T ξ) (W' a) = 0 := by
    simpa [go,hb] using dead [F 0,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wa2 : k (T ξ) (W' a) = 0 := by
    simpa [go,hb] using dead [F 0,G 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wb0 : f (T ξ) (W' b) = 0 := by
    simpa [go,hc] using dead [F 1,G 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wb1 : g (T ξ) (W' b) ≠ 0 := by
    simpa [go,hc] using live [F 1,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wb2 : k (T ξ) (W' b) = 0 := by
    simpa [go,hc] using dead [F 1,G 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wma0 : f (T (H ξ)) (W' (M a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wma1 : g (T (H ξ)) (W' (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wma2 : k (T (H ξ)) (W' (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,G 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb0 : f (T (H ξ)) (W' (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb1 : g (T (H ξ)) (W' (M b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb2 : k (T (H ξ)) (W' (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,G 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jma2 : k (T (H w)) (J (M a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jmb2 : k (T (H w)) (J (M b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)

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

  -- At a single keep the three colour outputs form a diagonal
  -- table. Thus the original blank kills x. After a marked red
  -- the same reasoning shows that the blank kills c.
  have px : P x = 0 := rigid a b α (f t) (g t) (k t)
    a0 b0 a1 b1 a2 b2 x2 p p0 p1 p2
  have pc : P c = 0 := rigid (R c) (Q c) (S q) (f (H t)) (g (H t)) (k (H t))
    rc0 qc0 rc1 qc1 rc2 qc2 sq2 _ pc0 pc1 pc2
  have qeq : q = v x • u := by change M x = _; rw [step,px,zero_add]
  have αeq : α = b₂ x • a₂ := by change S x = _; rw [st,px,zero_add]
  have bx : b₂ x ≠ 0 := fun e => x2 (by rw [αeq,e,zero_smul,map_zero])
  have fix (m : Test) (e : m α = 0) : m a₂ = 0 := by
    rw [αeq,map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left bx
  have scLine : Covers α (S c) := by
    intro m e
    rw [st,pc,zero_add,map_smul,smul_eq_mul,fix _ e,mul_zero]
  have sqLine : Covers (S c) (S q) :=
    fun m => follows (S c) (S q) (R c) (Q c) (f (H t)) (g (H t)) m
      sc0 sq0 rc0 sc1 sq1 rc1 qc1 (nonzeroOfTest _ sc2)
  have oldq : k h q = 0 := by rw [qeq,map_smul,smul_eq_mul,ku,mul_zero]
  have right := basis s h w (atState f (R a)) (atState l n) (atState k q)
    aa0 ls lh (dark _) oldq q2
  -- At t' the two colour responses remain independent, but the
  -- green images of M a and M b vanish. They also hide S u and
  -- consequently the entire direction of α.
  have unseen (m : Test) (ma : m (S (M a)) = 0) (mb : m (S (M b)) = 0) :
      m α = 0 := by
    have e : m (S u) = 0 := reach P M u a b v (f h) (g h) step
      ma0 mb0 ma1 mb1 dep (m.comp S) ma mb
    have sq : m (S q) = 0 := by rw [qeq,map_smul,map_smul,smul_eq_mul,e,mul_zero]
    exact scLine.symm (nonzeroOfTest _ sc2) m (sqLine.symm (nonzeroOfTest _ sq2) m sq)
  have fx : f t' α = 0 := unseen _ sma0 smb0
  have gx : g t' α = 0 := unseen _ sma1 smb1
  have nα := nonzeroOfTest _ x2
  have atMid (i : V) (fi : f t' i = 0) (gi : g t' i = 0) : Covers α i :=
    fun m => follows α i (R (M a)) (Q (M b)) (f t') (g t') m fx fi rma0 gx gi rma1 qmb1 nα
  have saLine := atMid _ sma0 sma1
  have sbLine := atMid _ smb0 smb1
  have midDark (i : V) : k t' i = 0 :=
    span (R (M a)) (Q (M b)) α (f t') (g t') (k t')
      rma0 qmb0 fx rma1 qmb1 gx nα rma2 qmb2 (unseen _ sma2 smb2) i
  have oldLine (z : V) (fz : f s z = 0) (gz : g s z = 0) : Covers n z :=
    fun m => follows n z (R a) (Q b) (f s) (g s) m fs fz aa0 gs gz aa1 bb1 nn
  have flat (sep : ¬ Covers n α) (z : V) : k h z = 0 := by
    obtain ⟨e,zz,nz⟩ : ∃ e : Form, e t' α = 0 ∧ e s α ≠ 0 := by
      by_cases fn : f s α = 0
      · exact ⟨g,gx,fun gn => sep (oldLine _ fn gn)⟩
      · exact ⟨f,fx,fn⟩
    exact onPlane t' s w (atState f (R (M a))) (atState e α) (atState k q)
      rma0 zz nz (midDark q) (dark q) q2 (atState k z) (midDark z) (dark z) h oldq
  let β := atState k α
  have ks0 : β s = 0 := dark α
  have kh : β h = 0 := by
    by_cases sep : Covers n α
    · exact sep _ kn
    · exact flat sep α
  -- Tracking the green score through a right keep: it ignores
  -- the difference between flagged and unflagged blank.
  have kd : β (T d) = 0 := by
    have e := kh
    rw [hy,map_add,map_smul,smul_eq_mul,ks0,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left ry
  have shift (i : V) : β (T (H i)) = β (T (T i)) := by
    rw [toggle,map_add,map_smul,map_add,map_smul,smul_eq_mul,kd,mul_zero,add_zero]
  have ts : β (T s) = 0 := (shift t).symm.trans (midDark α)
  have th : β (T h) ≠ 0 := by
    intro e
    exact x2 (right (β.comp T) ts e kh y)
  by_cases sep : Covers n α
  · -- The two tests with marked green supply independent states.
    -- Their unmarked predecessors lie on one line. The green row
    -- must vanish on the whole line in both experiments.
    have kn' := wipe S W' u₂ a b n (R a) (Q b) v₂ (f (T ξ)) (g (T ξ)) (k (T ξ))
      (f s) (g s) sm wa0 wb0 wa1 wb1 wa2 wb2 (oldLine _ sa0 sa1)
      (oldLine _ sb0 sb1) fs aa0 gs aa1 bb1
    have k1 : β (T ξ) = 0 := sep _ kn'
    have k2 : β (T (H ξ)) = 0 := wipe S W' u₂ (M a) (M b) α (R (M a)) (Q (M b))
      v₂ (f (T (H ξ))) (g (T (H ξ))) (k (T (H ξ))) (f t') (g t') sm
      wma0 wmb0 wma1 wmb1 wma2 wmb2 saLine sbLine fx rma0 gx rma1 qmb1
    have move : Covers s (T ξ) := fun m =>
      along s (T ξ) h t (β.comp T) β m (atState f (R a))
        ts ((shift ξ).symm.trans k2) th ks0 k1 kh x2 aa0
    exact separate S W' u₂ v₂ sm a b (f (T ξ)) (g (T ξ)) wa0 wb0 wb1
      (move (atState f (S a)) sa0) (move (atState f (S b)) sb0)
      (move (atState g (S b)) sb1)
  · -- Different unseen directions imply an even stronger
    -- restriction: P has rank at most one, and kills M a and M b.
    obtain ⟨m,mn,mα⟩ : ∃ m : Test, m n = 0 ∧ m α ≠ 0 := by
      by_contra! e
      exact sep e
    have non : m a₂ ≠ 0 := by
      intro e
      exact mα (by rw [αeq,map_smul,smul_eq_mul,e,mul_zero])
    have kill (i : V) (pi : m (P i) = 0) (si : m (S i) = 0) : b₂ i = 0 := by
      rw [st,map_add,map_smul,smul_eq_mul,pi,zero_add] at si
      exact (mul_eq_zero.mp si).resolve_right non
    have ha := oldLine _ pa0 pa1
    have hb' := oldLine _ pb0 pb1
    have ba := kill a (ha _ mn) (oldLine _ sa0 sa1 _ mn)
    have bb := kill b (hb' _ mn) (oldLine _ sb0 sb1 _ mn)
    have small (i : V) : Covers n (P i) := by
      intro r' e
      exact basis a b x (f t) (g t) b₂ a0 a1 b1 ba bb bx
        (r'.comp P) (ha _ e) (hb' _ e)
        (show r' (P x) = 0 by rw [px,map_zero]) i
    have kills (i : V) (si : Covers α (S i)) : P i = 0 := by
      have line : Covers α (P i) := by
        intro r' e
        have h' := si _ e
        rw [st,map_add,map_smul,smul_eq_mul,fix _ e,mul_zero,add_zero] at h'
        exact h'
      exact line.only m mα (small i _ mn)
    have pa := kills (M a) saLine
    have pb := kills (M b) sbLine
    have back : k (T (H w)) c = 0 := by
      exact onPlane (M a) (M b) j (f h) (g h) ((l h).comp P)
        ma0 ma1 mb1 (show l h (P (M a)) = 0 by rw [pa,map_zero])
        (show l h (P (M b)) = 0 by rw [pb,map_zero]) lh
        ((k (T (H w))).comp J) jma2 jmb2 x
        (show l h (P x) = 0 by rw [px,map_zero])
    have kw : β (T (H w)) ≠ 0 := fun e => th ((shift w).symm.trans e)
    exact c2 (basis s h (T (H w)) (atState f (R a)) (atState l n) β
      aa0 ls lh ks0 kh kw (atState k c) (dark c) (flat sep c) back w)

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
theorem OG.Seb5d7b62166925ae0a6137503c33297c : let I := Fin 3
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
  fit A ![2,2,1] ![1,0,0] ∧
  fit B ![0,0,1] ![0,0,0] ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a, (none, b), c]) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
  run B y [(some 2, false)] = run B y [(none, false)] := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,⟨u,v,lu,lc⟩,⟨d,r,ru,rc⟩,ok,green⟩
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
  obtain ⟨av,bv,hv,ev⟩ := lc 2
  have f2 : ∀ i j, A (F 2) i j = A D i j + av 0 i * bv 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (ev i j).1
  have g2 : ∀ i j, A (G 2) i j = A (F 2) i j + (u i + hv 0 * av 0 i) * v j := by
    intro i j
    simpa [G,F,Fin.sum_univ_succ] using (ev i j).2

  apply mustMove (fun l => action (A l)) (fun l => action (B l))
    x u y d (output C) (dot v) (dot r)
    (congrArg action hb) (congrArg action hc) (congrArg action hd)
    (av 0) (u + hv 0 • av 0) (dot (bv 0)) (dot v)
  · exact green
  · exact update f2
  · exact update (u := u + hv 0 • av 0) g2
  · exact update lu
  · exact update ru
  · exact fun w h _ k => ok w h k
