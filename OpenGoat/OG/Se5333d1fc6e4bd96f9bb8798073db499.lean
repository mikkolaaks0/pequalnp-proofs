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
Opposite three-coordinate scans with a blank in the middle.
The first part isolates the rank-one green score. The right green update then
either hides the unmarked image or makes the marked third
colour agree with the marked blank on the initial state. Finally the red and blue incidences in
dimension three force incompatible tests on the same vector.

The final incidence deductions are generated, using only
kernel-checked applications of the elementary lemmas above.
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


-- On the line common to both old images, a row that separates
-- the two marked images may vanish only if the other input
-- received no correction.
theorem offAxis (P M : EndW 3) (u a b n : V) (v f : Test)
    (step : ∀ i, M i = P i + v i • u)
    (pa : Covers n (P a)) (pb : Covers n (P b))
    (fa : f (M a) = 0) (fb : f (M b) ≠ 0) (fn : f n = 0) : v a = 0 := by
  have fu : f u ≠ 0 := by
    intro z
    exact fb (by rw [step,map_add,map_smul,smul_eq_mul,z,mul_zero,add_zero]; exact pb _ fn)
  rw [step,map_add,map_smul,smul_eq_mul,pa _ fn,zero_add] at fa
  exact (mul_eq_zero.mp fa).resolve_right fu

theorem untouched (P M : EndW 3) (u a n : V) (v : Test)
    (step : ∀ i, M i = P i + v i • u)
    (pa : Covers n (P a)) (va : v a = 0) (f : Test)
    (fa : f (M a) ≠ 0) (g : Test) (ga : g (M a) = 0) : g n = 0 := by
  have e : M a = P a := by rw [step,va,zero_smul,add_zero]
  rw [e] at fa ga
  exact pa.symm (nonzeroOfTest _ fa) g ga

theorem invisible (R J : EndW 3) (z : V) (m v : Test)
    (step : ∀ i, J i = R i + v i • z)
    (live : m z ≠ 0) (i : V) (ri : m (R i) = 0) (ji : m (J i) = 0) : J i = R i := by
  rw [step,map_add,map_smul,smul_eq_mul,ri,zero_add] at ji
  rw [step,(mul_eq_zero.mp ji).resolve_right live,zero_smul,add_zero]

-- A single unseen plane in the right space determines all
-- vanishings of a bilinear form that is not identically zero.
theorem transfer (s h w : V) (f g : Test) (k : Form) (o : V)
    (fs : f s ≠ 0) (gs : g s = 0) (gh : g h ≠ 0)
    (ks : ∀ i, k s i = 0) (kh : ∀ i, k h i = 0) (kw : k w o ≠ 0)
    (i j : V) (ki : k w i = 0) : k j i = 0 :=
  basis s h w f g (atState k o) fs gs gh (ks _) (kh _) kw
    (atState k i) (ks _) (kh _) ki j



-- Incidence lemmas. Every use below is on three-dimensional
-- integral vectors or their integral dual.
theorem vecNonzero (a : V) (m : Test) (e : m a ≠ 0) : a ≠ 0 :=
  nonzeroOfTest m e

theorem rowNonzero (m : Test) (a : V) (e : m a ≠ 0) : m ≠ 0 := by
  intro z
  exact e (congrArg (fun l : Test => l a) z)

theorem rowWitness (m : Test) (e : m ≠ 0) : ∃ a : V, m a ≠ 0 := by
  by_contra! h
  exact e (LinearMap.ext h)

theorem zeroRow (m : Test) (a : V) (e : m = 0) : m a = 0 := congrArg (fun l : Test => l a) e
theorem zeroVec (a : V) (m : Test) (e : a = 0) : m a = 0 := by rw [e,map_zero]
theorem zeroImage (M : EndW 3) (a : V) (e : a = 0) : M a = 0 := by rw [e,map_zero]

theorem Covers.forward {a b : V} (h : Covers a b) (l : Test) (e : l a = 0) :
    l b = 0 := h l e

theorem Covers.back {a b : V} (h : Covers a b) (l : Test) (e : l b ≠ 0) :
    l a ≠ 0 := fun q => e (h l q)

def RowIncl (m n : Test) : Prop := ∀ i, m i = 0 → n i = 0

theorem RowIncl.forward {m n : Test} (h : RowIncl m n) (i : V) (e : m i = 0) :
    n i = 0 := h i e

theorem RowIncl.back {m n : Test} (h : RowIncl m n) (i : V) (e : n i ≠ 0) :
    m i ≠ 0 := fun q => e (h i q)

theorem RowIncl.only {m n : Test} (h : RowIncl m n) (i : V) (e : m i ≠ 0)
    (z : n i = 0) : n = 0 := by
  apply LinearMap.ext
  intro j
  have t := h (m i • j - m j • i) (by rw [map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,z,mul_zero,sub_zero] at t
  exact (mul_eq_zero.mp t).resolve_left e

theorem vecLine (a : V) (f g : Test) (i j : V) (fa : f a ≠ 0) (ga : g a = 0)
    (ng : g ≠ 0) (fi : f i = 0) (gi : g i = 0) (fj : f j = 0)
    (gj : g j = 0) (ni : i ≠ 0) : Covers i j := by
  obtain ⟨b,gb⟩ := rowWitness _ ng
  exact fun m => follows i j a b f g m fi fj fa gi gj ga gb ni

theorem rowLine (a b : V) (g i j : Test) (na : a ≠ 0) (ga : g a = 0)
    (gb : g b ≠ 0) (ia : i a = 0) (ib : i b = 0) (ja : j a = 0)
    (jb : j b = 0) (ni : i ≠ 0) : RowIncl i j := by
  obtain ⟨f,fa⟩ := witness _ na
  obtain ⟨c,ic⟩ := rowWitness _ ni
  exact onPlane a b c f g i fa ga gb ia ib ic j ja jb

theorem rankNE {p q r : ℤ} (h : p = 0 ↔ q = 0 ∨ r = 0)
    (a : q ≠ 0) (b : r ≠ 0) : p ≠ 0 := fun e => (h.mp e).elim a b

theorem rankR0 {p q r : ℤ} (h : p = 0 ↔ q = 0 ∨ r = 0)
    (a : p = 0) (b : q ≠ 0) : r = 0 := (h.mp a).resolve_left b
theorem rankL0 {p q r : ℤ} (h : p = 0 ↔ q = 0 ∨ r = 0)
    (a : p = 0) (b : r ≠ 0) : q = 0 := (h.mp a).resolve_right b
theorem rankR1 {p q r : ℤ} (h : p = 0 ↔ q = 0 ∨ r = 0)
    (a : p ≠ 0) : r ≠ 0 := fun e => a (h.mpr (Or.inr e))
theorem rankL1 {p q r : ℤ} (h : p = 0 ↔ q = 0 ∨ r = 0)
    (a : p ≠ 0) : q ≠ 0 := fun e => a (h.mpr (Or.inl e))

-- The incidence consequences of adding one outer product.
def Edit (a b z : V) (t : ℤ) := b = a + t • z

section
variable {a b z : V} {t : ℤ}

theorem Edit.map (h : Edit a b z t) (M : EndW 3) : Edit (M a) (M b) (M z) t := by
  unfold Edit at *
  rw [h,map_add,map_smul]

theorem Edit.eqForward (h : Edit a b z t) (e : t = 0) : Covers a b := by
  unfold Edit at h
  rw [e,zero_smul,add_zero] at h
  exact fun m hm => by rw [h]; exact hm

theorem Edit.eqBack (h : Edit a b z t) (e : t = 0) : Covers b a := by
  unfold Edit at h
  rw [e,zero_smul,add_zero] at h
  exact fun m hm => by rw [h] at hm; exact hm

theorem Edit.eval (h : Edit a b z t) (m : Test) : m b = m a + t * m z := by
  unfold Edit at h
  rw [h,map_add,map_smul,smul_eq_mul]

theorem Edit.zeroOffset (h : Edit a b z t) (m : Test)
    (e : t ≠ 0) (x : m a = 0) (y : m b = 0) : m z = 0 := by
  rw [h.eval m,x,zero_add] at y
  exact (mul_eq_zero.mp y).resolve_left e

theorem Edit.scalar00 (h : Edit a b z t) (m : Test)
    (x : m a = 0) (y : m b = 0) (w : m z ≠ 0) : t = 0 := by
  rw [h.eval m,x,zero_add] at y
  exact (mul_eq_zero.mp y).resolve_right w

theorem Edit.scalar01 (h : Edit a b z t) (m : Test)
    (x : m a = 0) (y : m b ≠ 0) : t ≠ 0 := fun e => y (h.eqForward e m x)

theorem Edit.scalar10 (h : Edit a b z t) (m : Test)
    (x : m a ≠ 0) (y : m b = 0) : t ≠ 0 := fun e => x (h.eqBack e m y)

theorem Edit.left0 (h : Edit a b z t) (m : Test)
    (w : m z = 0) (y : m b = 0) : m a = 0 := by
  rw [h.eval m,w,mul_zero,add_zero] at y
  exact y
theorem Edit.left1 (h : Edit a b z t) (m : Test)
    (w : m z = 0) (y : m b ≠ 0) : m a ≠ 0 := by
  rw [h.eval m,w,mul_zero,add_zero] at y
  exact y
theorem Edit.right0 (h : Edit a b z t) (m : Test)
    (w : m z = 0) (x : m a = 0) : m b = 0 := by
  rw [h.eval m,w,mul_zero,add_zero,x]
theorem Edit.right1 (h : Edit a b z t) (m : Test)
    (w : m z = 0) (x : m a ≠ 0) : m b ≠ 0 := by
  rw [h.eval m,w,mul_zero,add_zero]
  exact x

theorem Edit.offset0 (h : Edit a b z t) (m : Test)
    (x : m a = 0) (y : m b ≠ 0) : m z ≠ 0 := fun e => y (h.right0 m e x)
theorem Edit.offset1 (h : Edit a b z t) (m : Test)
    (x : m a ≠ 0) (y : m b = 0) : m z ≠ 0 := fun e => x (h.left0 m e y)

theorem Edit.leftHit (h : Edit a b z t) (m : Test)
    (s : t ≠ 0) (w : m z ≠ 0) (y : m b = 0) : m a ≠ 0 :=
  fun x => w (h.zeroOffset m s x y)
theorem Edit.rightHit (h : Edit a b z t) (m : Test)
    (s : t ≠ 0) (w : m z ≠ 0) (x : m a = 0) : m b ≠ 0 :=
  fun y => w (h.zeroOffset m s x y)
end


set_option maxHeartbeats 300000000 in
theorem noMiddle (A B : L → EndW 3) (x u y d : V)
    (C : Out 3) (v r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U)
    (he : B (G 1) = B U)
    (u₁ a₂ u₂ e₀ e₁ : V) (v₀ v₁ b₂ v₂ β r₂ : Test)
    (jstep : ∀ z, A (G 0) z = A (F 0) z + v₀ z • u)
    (lstep : ∀ z, A (G 1) z = A (F 1) z + v₁ z • u₁)
    (zstep : ∀ i, A (F 2) i = A D i + b₂ i • a₂)
    (wmark : ∀ i, A (G 2) i = A (F 2) i + v i • u₂)
    (wbase : ∀ i, A (G 2) i = A U i + v₂ i • a₂)
    (sstep : ∀ i, B (F 2) i = B D i + β i • e₀)
    (wstep : ∀ i, B (G 2) i = B (F 2) i + r i • e₁)
    (wbaseR : ∀ i, B (G 2) i = B U i + r₂ i • e₀)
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
  let L' := A (G 1)
  let Z := A (F 2)
  let W := A (G 2)
  let S := B (F 2)
  let W' := B (G 2)
  let α := Z x
  let ξ := W x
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
  have cl2 : k w (L' x) ≠ 0 := by
    simpa [go,he] using live [G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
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
  have ja2 : k h (J a) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have jb1 : g h (J b) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have jb2 : k h (J b) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have la0 : f h (L' a) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,G 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have la2 : k h (L' a) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have lb2 : k h (L' b) = 0 := by
    simpa [go,hc,he] using dead [F 1,G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rb0 : f s (R b) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rb1 : g s (R b) = 0 := by
    simpa [go,hb,hc] using dead [F 1,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qa0 : f s (Q a) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qa1 : g s (Q a) = 0 := by
    simpa [go,hb,hc] using dead [F 0,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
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
  have pl0 : f (H t) (P (L' x)) = 0 := by
    simpa [go,he] using dead [G 1,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pl1 : g (H t) (P (L' x)) = 0 := by
    simpa [go,he] using dead [G 1,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have pl2 : k (H t) (P (L' x)) = 0 := by
    simpa [go,he] using dead [G 1,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have jc2 : k (H w) (J c) ≠ 0 := by
    simpa [go,hd] using live [G 0,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have lc2 : k (H w) (L' c) ≠ 0 := by
    simpa [go,hd,he] using live [G 0,G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have jq2 : k (H w) (J q) ≠ 0 := by
    simpa [go,hd] using live [U,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rma0 : f (T (H t)) (R (M a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rma1 : g (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rma2 : k (T (H t)) (R (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rmb0 : f (T (H t)) (R (M b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rmb1 : g (T (H t)) (R (M b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rmb2 : k (T (H t)) (R (M b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qma0 : f (T (H t)) (Q (M a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qma2 : k (T (H t)) (Q (M a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb0 : f (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb1 : g (T (H t)) (Q (M b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qmb2 : k (T (H t)) (Q (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpa0 : f (T s) (R (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpa1 : g (T s) (R (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpa2 : k (T s) (R (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpb0 : f (T s) (R (P b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpb1 : g (T s) (R (P b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rpb2 : k (T s) (R (P b)) = 0 := by
    simpa [go,hb,hc] using dead [F 1,D,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpa0 : f (T s) (Q (P a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpa2 : k (T s) (Q (P a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpb0 : f (T s) (Q (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpb1 : g (T s) (Q (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpb2 : k (T s) (Q (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jpa1 : g (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jpa2 : k (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jpb1 : g (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jpb2 : k (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpa0 : f (T h) (L' (P a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpa2 : k (T h) (L' (P a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpb0 : f (T h) (L' (P b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpb2 : k (T h) (L' (P b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jma1 : g (T (H w)) (J (M a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,U,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jma2 : k (T (H w)) (J (M a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jmb1 : g (T (H w)) (J (M b)) ≠ 0 := by
    simpa [go,hc,hd] using live [F 1,U,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jmb2 : k (T (H w)) (J (M b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lma0 : f (T (H w)) (L' (M a)) ≠ 0 := by
    simpa [go,hb,he] using live [F 0,U,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lma2 : k (T (H w)) (L' (M a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,U,G 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lmb0 : f (T (H w)) (L' (M b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,U,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lmb2 : k (T (H w)) (L' (M b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,U,G 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jmc2 : k (H (H w)) (J (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)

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
  have rt : r t ≠ 0 := by
    intro e
    have et : H t = s := by change H t = T t; rw [toggle,e,zero_smul,add_zero]
    rw [et] at rma0 rmb0 qmb1
    exact separate P M u v step a b ((f (T s)).comp R) ((g (T s)).comp Q)
      rma0 rmb0 qmb1 rpa0 rpb0 qpb1

  have ts : T (H t) = T s + r t • T d := by
    change T (H t) = T (T t) + _
    rw [toggle,map_add,map_smul]
  have th : T (H w) = T h + r w • T d := by
    change T (H w) = T (T w) + _
    rw [toggle,map_add,map_smul]
  have rw' : r w ≠ 0 := by
    intro e
    rw [th,e,zero_smul,add_zero] at jma1 jmb1 lma0 lmb0
    exact separate P M u v step a b ((f (T h)).comp L') ((g (T h)).comp J)
      lma0 lmb0 jmb1 lpa0 lpb0 jpb1
  have oldLine (z : V) (fz : f s z = 0) (gz : g s z = 0) : Covers n z :=
    fun m => follows n z (R a) (Q b) (f s) (g s) m fs fz aa0 gs gz aa1 bb1 nn
  have ca := oldLine _ pa0 pa1
  have cb := oldLine _ pb0 pb1
  have cr := oldLine _ rb0 rb1
  have cq := oldLine _ qa0 qa1
  have old (m : Test) (ma : m (P a) = 0) (mb : m (P b) = 0) : m n = 0 := by
    change m (P j) = 0
    rcases jn with e|e
    · rw [e]; exact ma
    · rw [e]; exact mb
  have viaMarked (m : Test) (ma : m (M a) = 0) (mb : m (M b) = 0) : m n = 0 := by
    have e := reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep m ma mb
    rw [step,map_add,map_smul,smul_eq_mul,e,mul_zero,add_zero] at ma mb
    exact old _ ma mb
  have dropShift (m : Test) (z : m (T s) = 0) (q : m (T (H t)) = 0) : m (T d) = 0 := by
    rw [ts,map_add,map_smul,smul_eq_mul,z,zero_add] at q
    exact (mul_eq_zero.mp q).resolve_left rt
  have dropShift' (m : Test) (z : m (T h) = 0) (q : m (T (H w)) = 0) : m (T d) = 0 := by
    rw [th,map_add,map_smul,smul_eq_mul,z,zero_add] at q
    exact (mul_eq_zero.mp q).resolve_left rw'
  have restoreShift (m : Test) (z : m (T h) = 0) (q : m (T d) = 0) : m (T (H w)) = 0 := by
    rw [th,map_add,map_smul,smul_eq_mul,z,q,mul_zero,add_zero]
  have kd (z : V) (e : k (T d) z = 0) : k h z = 0 := by
    rw [hy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      dark,e,mul_zero,add_zero]
  -- Test n in all four colour maps, at both right states differing
  -- by the change of a single blank.
  have kr0 := old ((k (T s)).comp R) rpa2 rpb2
  have kr1 := viaMarked ((k (T (H t))).comp R) rma2 rmb2
  have kq0 := old ((k (T s)).comp Q) qpa2 qpb2
  have kq1 := viaMarked ((k (T (H t))).comp Q) qma2 qmb2
  have kj0 := old ((k (T h)).comp J) jpa2 jpb2
  have kj1 := viaMarked ((k (T (H w))).comp J) jma2 jmb2
  have kl0 := old ((k (T h)).comp L') lpa2 lpb2
  have kl1 := viaMarked ((k (T (H w))).comp L') lma2 lmb2
  have kr := kd (R n) (dropShift (atState k _) kr0 kr1)
  have kq := kd (Q n) (dropShift (atState k _) kq0 kq1)
  have kj := kd (J n) (dropShift' (atState k _) kj0 kj1)
  have kl := kd (L' n) (dropShift' (atState k _) kl0 kl1)
  have van (e : J n = R n) : v a = 0 := by
    have d0 := old ((g (T s)).comp R) rpa1 rpb1
    have d1 := viaMarked ((g (T (H t))).comp R) rma1 rmb1
    have dn := dropShift (atState g (R n)) d0 d1
    rw [← e] at dn
    exact offAxis P M u a b n v ((g (T (H w))).comp J) step ca cb jma1 jmb1
      (restoreShift (atState g (J n)) (old ((g (T h)).comp J) jpa1 jpb1) dn)
  have vbn (e : L' n = Q n) : v b = 0 := by
    have d0 := old ((f (T s)).comp Q) qpa0 qpb0
    have d1 := viaMarked ((f (T (H t))).comp Q) qma0 qmb0
    have dn := dropShift (atState f (Q n)) d0 d1
    rw [← e] at dn
    exact offAxis P M u b a n v ((f (T (H w))).comp L') step cb ca lmb0 lma0
      (restoreShift (atState f (L' n)) (old ((f (T h)).comp L') lpa0 lpb0) dn)
  -- If k h sees red, the flagged correction must erase this
  -- observation. It must leave the blue input and n unchanged.
  -- This places the unmarked and marked blue outputs on n, while
  -- the middle experiments force n onto the red axis.
  have krA : k h (R a) = 0 := by
    by_contra active
    have hit : k h u ≠ 0 := by
      intro e
      change k h (A (G 0) a) = 0 at ja2
      rw [jstep,map_add,map_smul,smul_eq_mul,e,mul_zero,add_zero] at ja2
      exact active ja2
    have same := invisible R J u (k h) v₀ jstep hit
    have gn := untouched P M u a n v step ca (van (same n kr kj)) (f h) ma0 (g h) ma1
    rw [same b (cr _ kn) jb2] at jb1
    exact jb1 (cr _ gn)
  have kqB : k h (Q b) = 0 := by
    by_contra active
    have hit : k h u₁ ≠ 0 := by
      intro e
      change k h (A (G 1) b) = 0 at lb2
      rw [lstep,map_add,map_smul,smul_eq_mul,e,mul_zero,add_zero] at lb2
      exact active lb2
    have same := invisible Q L' u₁ (k h) v₁ lstep hit
    have fn' := untouched P M u b n v step cb (vbn (same n kq kl)) (g h) mb1 (f h) mb0
    rw [same a (cq _ kn) la2] at la0
    exact la0 (cq _ fn')
  have kh (i : V) : k h i = 0 :=
    span (R a) (Q b) n (f s) (g s) (k h) aa0 bb0 fs aa1 bb1 gs nn krA kqB kn i
  have bil (i z : V) : k i z = 0 ↔ k i q = 0 ∨ k w z = 0 := by
    constructor
    · intro ez
      by_cases e : k i q = 0
      · exact Or.inl e
      · exact Or.inr (basis s h i (atState f (R a)) (atState l n) (atState k q)
          aa0 ls lh (dark _) (kh _) e (atState k z) (dark _) (kh _) ez w)
    · rintro (e|e)
      · exact onPlane s h w (atState f (R a)) (atState l n) (atState k q)
          aa0 ls lh (dark _) (kh _) q2 (atState k z) (dark _) (kh _) i e
      · exact transfer s h w (atState f (R a)) (atState l n) k q
          aa0 ls lh dark kh q2 z i e
  have carry (i z : V) (e : k i z ≠ 0) : k w z ≠ 0 :=
    fun d' => e ((bil _ _).mpr (Or.inr d'))
  have quiet (i : V) (e : k i q = 0) (z : V) : k i z = 0 :=
    (bil _ _).mpr (Or.inl e)
  have seen (i : V) (e : k i q ≠ 0) (z : V) (ez : k i z = 0) : k w z = 0 :=
    ((bil _ _).mp ez).resolve_left e
  have one : k t q ≠ 0 ∨ k (H t) q ≠ 0 := by
    by_contra! e
    have d0 := e.2
    rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show k (T t) q = 0 from dark _,zero_add] at d0
    have d1 := (mul_eq_zero.mp d0).resolve_left rt
    exact q2 (by rw [wy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,d1,mul_zero,add_zero]; exact e.1)
  have both (X Y : EndW 3) (z : V) (m : Test) (e : ∀ i, Y i = X i + m i • z)
      (x₀ : k t (X x) = 0) (x₁ : k w (Y x) ≠ 0)
      (c₀ : k (H t) (X c) = 0) (c₁ : k (H w) (Y c) ≠ 0) : k w z ≠ 0 := by
    intro zz
    rcases one with hit|hit
    · exact x₁ (by rw [e,map_add,map_smul,smul_eq_mul,zz,mul_zero,add_zero]; exact seen _ hit _ x₀)
    · apply carry _ _ c₁
      rw [e,map_add,map_smul,smul_eq_mul,zz,mul_zero,add_zero]
      exact seen _ hit _ c₀
  have ku₀ := both R J u v₀ jstep a2 c2 rc2 jc2
  have ku₁ := both Q L' u₁ v₁ lstep b2 cl2 qc2 lc2
  have kth : k (T h) q = 0 := by
    by_contra hit
    have tsa : k (T s) q = 0 := by
      by_contra active
      have v₀a := van (invisible R J u (k w) v₀ jstep ku₀ n
        (seen _ active _ kr0) (seen _ hit _ kj0))
      have v₁b := vbn (invisible Q L' u₁ (k w) v₁ lstep ku₁ n
        (seen _ active _ kq0) (seen _ hit _ kl0))
      have fn' := untouched P M u b n v step cb v₁b (g h) mb1 (f h) mb0
      rw [step,v₀a,zero_smul,add_zero] at ma0
      exact ma0 (ca _ fn')
    -- The shifted right state t must be on the line s. This
    -- places p on the old blank line and q in the marked plane.
    have d0 : k (T d) q = 0 := by
      have e := kh q
      rw [hy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        dark,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left ry
    have jhit : k (T (H w)) q ≠ 0 := by
      rw [th,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        d0,mul_zero,add_zero]
      exact hit
    have yelim (f0 : f s p = 0) (g0 : g s p = 0) : False := by
      have eu : k (T (H w)) (J u) = 0 :=
        reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep
          ((k (T (H w))).comp J) jma2 jmb2
      have pp : k (T (H w)) (J p) = 0 :=
        oldLine _ f0 g0 ((k (T (H w))).comp J) kj1
      apply carry _ _ jq2
      apply seen _ jhit
      have qeq : q = p + v x • u := step x
      rw [qeq,map_add,map_smul,map_add,map_smul,smul_eq_mul,eu,mul_zero,add_zero]
      exact pp
    have yquiet : k t q = 0 := by
      by_contra active
      have eq := rigid a b q (f t) (g t) (k t) a0 b0 a1 b1 a2 b2 active p p0 p1 p2
      have f0 : f s p = 0 := by rw [eq,map_zero]
      have g0 : g s p = 0 := by rw [eq,map_zero]
      exact yelim f0 g0
    have tsame : Covers t s := fun m =>
      along t s h w ((atState k q).comp T) (atState k q) m (atState f a)
        (dark _) tsa hit yquiet (dark _) (kh _) q2 a0
    exact yelim (tsame (atState f p) p0) (tsame (atState g p) p1)
  have ktw (z : V) : k (T d) z = 0 := by
    have e := kh z
    rw [hy,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      dark,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left ry
  have act : k d q ≠ 0 := by
    intro e
    have nil := quiet d e
    apply jmc2
    rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      nil,mul_zero,add_zero,th,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ktw,mul_zero,add_zero]
    exact quiet _ kth _
  have green : k (H t) q ≠ 0 := by
    rw [toggle,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      show k (T t) q = 0 from dark _,zero_add]
    exact mul_ne_zero rt act
  have empty := rigid (R c) (Q c) q (f (H t)) (g (H t)) (k (H t))
    rc0 qc0 rc1 qc1 rc2 qc2 green
  have jma0 : f (T (H w)) (J (M a)) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,U,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jmb0 : f (T (H w)) (J (M b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,U,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qma1 : g (T (H t)) (Q (M a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have qpa1 : g (T s) (Q (P a)) = 0 := by
    simpa [go,hb,hc] using dead [F 0,D,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zd0 : f (T (S y)) (A (F 2) a) = 0 := by
    simpa [go,hb] using dead [F 0,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have ze0 : f (T (S y)) (A (F 2) b) = 0 := by
    simpa [go,hc] using dead [F 1,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have ze1 : g (T (S y)) (A (F 2) b) = 0 := by
    simpa [go,hc] using dead [F 1,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have wd0 : f (T (W' y)) (A (G 2) a) ≠ 0 := by
    simpa [go,hb] using live [F 0,G 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have we0 : f (T (W' y)) (A (G 2) b) = 0 := by
    simpa [go,hc] using dead [F 1,G 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have we1 : g (T (W' y)) (A (G 2) b) ≠ 0 := by
    simpa [go,hc] using live [F 1,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have zma0 : f (T (H (S y))) (A (F 2) (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zma1 : g (T (H (S y))) (A (F 2) (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zma2 : k (T (H (S y))) (A (F 2) (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zmb0 : f (T (H (S y))) (A (F 2) (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zmb1 : g (T (H (S y))) (A (F 2) (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zmb2 : k (T (H (S y))) (A (F 2) (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wma0 : f (T (H (W' y))) (A (G 2) (M a)) ≠ 0 := by
    simpa [go,hb] using live [F 0,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wma1 : g (T (H (W' y))) (A (G 2) (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wma2 : k (T (H (W' y))) (A (G 2) (M a)) = 0 := by
    simpa [go,hb] using dead [F 0,U,G 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb0 : f (T (H (W' y))) (A (G 2) (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb1 : g (T (H (W' y))) (A (G 2) (M b)) ≠ 0 := by
    simpa [go,hc] using live [F 1,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmb2 : k (T (H (W' y))) (A (G 2) (M b)) = 0 := by
    simpa [go,hc] using dead [F 1,U,G 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wpa0 : f (T (T (W' y))) (A (G 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wpa1 : g (T (T (W' y))) (A (G 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wpb0 : f (T (T (W' y))) (A (G 2) (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wpb1 : g (T (T (W' y))) (A (G 2) (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zmc2 : k (H (H (S y))) (A (F 2) (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have wmc2 : k (H (H (W' y))) (A (G 2) (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have rp0 : f s (R p) = 0 := by
    simpa [go,hb] using dead [D,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rp1 : g s (R p) = 0 := by
    simpa [go,hb] using dead [D,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qp0 : f s (Q p) = 0 := by
    simpa [go,hc] using dead [D,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have qp1 : g s (Q p) = 0 := by
    simpa [go,hc] using dead [D,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rq0 : f (H t) (R q) ≠ 0 := by
    simpa [go,hb] using live [U,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have rq1 : g (H t) (R q) = 0 := by
    simpa [go,hb] using dead [U,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have zq1 : g (H t) (Q q) ≠ 0 := by
    simpa [go,hc] using live [U,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have gp2 : k (S y) α ≠ 0 := by
    simpa [go] using live [F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have jpa0 : f (T h) (J (P a)) = 0 := by
    simpa [go,hb,hd] using dead [F 0,D,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have jpb0 : f (T h) (J (P b)) = 0 := by
    simpa [go,hc,hd] using dead [F 1,D,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpa1 : g (T h) (L' (P a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,D,G 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lpb1 : g (T h) (L' (P b)) = 0 := by
    simpa [go,hc,he] using dead [F 1,D,G 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lma1 : g (T (H w)) (L' (M a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,U,G 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have lmb1 : g (T (H w)) (L' (M b)) ≠ 0 := by
    simpa [go,hc,he] using live [F 1,U,G 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zpa0 : f (T (T (S y))) (A (F 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zpa1 : g (T (T (S y))) (A (F 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zpb0 : f (T (T (S y))) (A (F 2) (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have zpb1 : g (T (T (S y))) (A (F 2) (P b)) = 0 := by
    simpa [go,hc] using dead [F 1,D,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2 : k y x ≠ 0 := live [] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju11 : g (H (H t)) (Q (M c)) ≠ 0 := by
    simpa [go,hc,hd] using live [G 0,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsu02 : k (H t) (R q) = 0 := by
    simpa [go,hb] using dead [U,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju0 : f (H w) (M c) ≠ 0 := by
    simpa [go,hd] using live [G 0,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju01 : g (H (H t)) (R (M c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obslu00 : f (H (H t)) (R (M (L' x))) ≠ 0 := by
    simpa [go,hb,he] using live [G 1,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju00 : f (H (H t)) (R (M c)) ≠ 0 := by
    simpa [go,hb,hd] using live [G 0,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsldj0 : f (H h) (J (P (L' x))) = 0 := by
    simpa [go,hd,he] using dead [G 1,D,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs1l1 : g h (L' b) ≠ 0 := by
    simpa [go,hc,he] using live [F 1,G 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs1j0 : f h (J b) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu10 : f (H t) (Q q) = 0 := by
    simpa [go,hc] using dead [U,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu12 : k (H t) (Q q) = 0 := by
    simpa [go,hc] using dead [U,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdj0 : f h (J p) = 0 := by
    simpa [go,hd] using dead [D,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0l1 : g h (L' a) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2w2 : k (S (W' y)) (A (G 2) α) ≠ 0 := by
    simpa [go] using live [F 2,G 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsj22 : k (H (S y)) (A (F 2) c) ≠ 0 := by
    simpa [go,hd] using live [G 0,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju21 : g (H (H (S y))) (A (F 2) (M c)) = 0 := by
    simpa [go,hd] using dead [G 0,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsu21 : g (H (S y)) (A (F 2) q) = 0 := by
    simpa [go] using dead [U,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs021 : g (T (S y)) (A (F 2) a) = 0 := by
    simpa [go,hb] using dead [F 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdl0 : f h (L' p) = 0 := by
    simpa [go,he] using dead [D,G 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdl1 : g h (L' p) = 0 := by
    simpa [go,he] using dead [D,G 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdj1 : g h (J p) = 0 := by
    simpa [go,hd] using dead [D,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0j0 : f h (J a) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0w1 : g (T (W' y)) (A (G 2) a) = 0 := by
    simpa [go,hb] using dead [F 0,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsl01 : g (H t) (R (L' x)) = 0 := by
    simpa [go,hb,he] using dead [G 1,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsl02 : k (H t) (R (L' x)) = 0 := by
    simpa [go,hb,he] using dead [G 1,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsl00 : f (H t) (R (L' x)) ≠ 0 := by
    simpa [go,hb,he] using live [G 1,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsjuw1 : g (H (H (W' y))) (A (G 2) (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs0j1 : g h (J a) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju20 : f (H (H (S y))) (A (F 2) (M c)) = 0 := by
    simpa [go,hd] using dead [G 0,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsu20 : f (H (S y)) (A (F 2) q) = 0 := by
    simpa [go] using dead [U,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs222 : k (S (S y)) (A (F 2) α) ≠ 0 := by
    simpa [go] using live [F 2,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsj21 : g (H (S y)) (A (F 2) c) = 0 := by
    simpa [go,hd] using dead [G 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsj20 : f (H (S y)) (A (F 2) c) = 0 := by
    simpa [go,hd] using dead [G 0,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs202 : k (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu22 : k (H (S y)) (A (F 2) q) ≠ 0 := by
    simpa [go] using live [U,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d02 : k (S s) (R (P α)) = 0 := by
    simpa [go,hb] using dead [F 2,D,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u02 : k (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u22 : k (S (H (S y))) (A (F 2) (M α)) ≠ 0 := by
    simpa [go] using live [F 2,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswd02 : k (W' s) (R (P ξ)) = 0 := by
    simpa [go,hb] using dead [G 2,D,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu02 : k (W' (H t)) (R (M ξ)) = 0 := by
    simpa [go,hb] using dead [G 2,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu22 : k (W' (H (S y))) (A (F 2) (M ξ)) ≠ 0 := by
    simpa [go] using live [G 2,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs212 : k (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d12 : k (S s) (Q (P α)) = 0 := by
    simpa [go,hc] using dead [F 2,D,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u12 : k (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswd12 : k (W' s) (Q (P ξ)) = 0 := by
    simpa [go,hc] using dead [G 2,D,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu12 : k (W' (H t)) (Q (M ξ)) = 0 := by
    simpa [go,hc] using dead [G 2,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsjuj0 : f (H (H w)) (J (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs200 : f (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs211 : g (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs210 : f (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d1 : g (S t) (P α) = 0 := by
    simpa [go] using dead [F 2,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d0 : f (S t) (P α) = 0 := by
    simpa [go] using dead [F 2,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u20 : f (S (H (S y))) (A (F 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2ul2 : k (S (H w)) (L' (M α)) ≠ 0 := by
    simpa [go,he] using live [F 2,U,G 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsww2 : k (W' (W' y)) (A (G 2) ξ) ≠ 0 := by
    simpa [go] using live [G 2,G 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2ul0 : f (S (H w)) (L' (M α)) = 0 := by
    simpa [go,he] using dead [F 2,U,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs220 : f (S (S y)) (A (F 2) α) = 0 := by
    simpa [go] using dead [F 2,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u21 : g (S (H (S y))) (A (F 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uj2 : k (S (H w)) (J (M α)) ≠ 0 := by
    simpa [go,hd] using live [F 2,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uj1 : g (S (H w)) (J (M α)) = 0 := by
    simpa [go,hd] using dead [F 2,U,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs221 : g (S (S y)) (A (F 2) α) = 0 := by
    simpa [go] using dead [F 2,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswul0 : f (W' (H w)) (L' (M ξ)) ≠ 0 := by
    simpa [go,he] using live [G 2,U,G 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswd0 : f (W' t) (P ξ) = 0 := by
    simpa [go] using dead [G 2,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw22 : k (W' (S y)) (A (F 2) ξ) ≠ 0 := by
    simpa [go] using live [G 2,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdw1 : g (T (W' y)) (A (G 2) p) = 0 := by
    simpa [go] using dead [D,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u2 : k (S w) (M α) ≠ 0 := by
    simpa [go] using live [F 2,U] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsjuw0 : f (H (H (W' y))) (A (G 2) (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uw0 : f (S (H (W' y))) (A (G 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,G 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uw1 : g (S (H (W' y))) (A (G 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs20 : f (S y) α = 0 := by
    simpa [go] using dead [F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u00 : f (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u10 : f (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsd21 : g (T (S y)) (A (F 2) p) = 0 := by
    simpa [go] using dead [D,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju02 : k (H (H t)) (R (M c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju12 : k (H (H t)) (Q (M c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsd20 : f (T (S y)) (A (F 2) p) = 0 := by
    simpa [go] using dead [D,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju10 : f (H (H t)) (Q (M c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu00 : f (W' (H t)) (R (M ξ)) ≠ 0 := by
    simpa [go,hb] using live [G 2,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu11 : g (W' (H t)) (Q (M ξ)) ≠ 0 := by
    simpa [go,hc] using live [G 2,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u11 : g (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u01 : g (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2j2 : k (S w) (J α) ≠ 0 := by
    simpa [go,hd] using live [F 2,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u1 : g (S w) (M α) = 0 := by
    simpa [go] using dead [F 2,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u0 : f (S w) (M α) = 0 := by
    simpa [go] using dead [F 2,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)

  have noJ : P c = 0 := empty _ pc0 pc1 pc2
  have noL : P (L' x) = 0 := empty _ pl0 pl1 pl2
  have qshift : v x ≠ 0 := by
    intro e
    have eq : q = p := by change M x = _; rw [step,e,zero_smul,add_zero]
    rw [eq] at rq0 rq1 zq1
    have rLine := oldLine _ rp0 rp1
    have qLine := oldLine _ qp0 qp1
    exact zq1 (qLine _ (rLine.symm (nonzeroOfTest _ rq0) _ rq1))
  have signal (m : EndW 3) (i : V) (nz : k i (m (M c)) ≠ 0) : k w (m u) ≠ 0 := by
    intro z
    apply carry _ _ nz
    rw [step,noJ,zero_add,map_smul,map_smul,smul_eq_mul,z,mul_zero]
  have uj := signal J _ jmc2
  have uz := signal Z _ zmc2
  have uw := signal W _ wmc2
  have re : r (W' y) ≠ 0 := by
    intro e
    have e' : H (W' y) = T (W' y) := by rw [toggle,e,zero_smul,add_zero]
    rw [e'] at wma0 wmb0 wmb1
    exact separate P M u v step a b ((f (T (T (W' y)))).comp W) ((g (T (T (W' y)))).comp W)
      wma0 wmb0 wmb1 wpa0 wpb0 wpb1
  -- With a marked blank in the middle, both green transitions
  -- miss the marked plane. Their right states must be dark.
  have shiftZero (X : EndW 3) (i : V) (seenX : k w (X u) ≠ 0)
      (za : k (T (H i)) (X (M a)) = 0) (zb : k (T (H i)) (X (M b)) = 0) :
      k (T (T i)) q = 0 := by
    have invis : k (T (H i)) (X u) = 0 :=
      reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep
        ((k (T (H i))).comp X) za zb
    have e := ((bil _ _).mp invis).resolve_right seenX
    rw [toggle,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ktw,mul_zero,add_zero] at e
    exact e
  have zg := shiftZero Z (S y) uz zma2 zmb2
  have wg := shiftZero W (W' y) uw wma2 wmb2
  let δ := ((atState k q).comp T).comp T
  have axisR (m : Test) (ma : m (M a) ≠ 0) (mb : m (M b) = 0) :
      m n = 0 ↔ f h n = 0 := by
    constructor
    · intro z
      exact untouched P M u b n v step cb (offAxis P M u b a n v m step cb ca mb ma z)
        (g h) mb1 (f h) mb0
    · intro z
      exact untouched P M u b n v step cb (offAxis P M u b a n v (f h) step cb ca mb0 ma0 z)
        (g h) mb1 m mb
  have axisB (m : Test) (ma : m (M a) = 0) (mb : m (M b) ≠ 0) :
      m n = 0 ↔ g h n = 0 := by
    constructor
    · intro z
      exact untouched P M u a n v step ca (offAxis P M u a b n v m step ca cb ma mb z)
        (f h) ma0 (g h) ma1
    · intro z
      exact untouched P M u a n v step ca (offAxis P M u a b n v (g h) step ca cb ma1 mb1 z)
        (f h) ma0 m ma
  have moveRight (i : V) (m : Test) (ri : r i ≠ 0) (z : m (T (T i)) = 0) :
      m (T d) = 0 ↔ m (T (H i)) = 0 := by
    rw [toggle,map_add,map_smul,map_add,map_smul,smul_eq_mul,z,zero_add]
    exact ⟨fun e => by rw [e,mul_zero],fun e => (mul_eq_zero.mp e).resolve_left ri⟩
  have rowA : v a = 0 ↔ g h n = 0 :=
    ⟨fun e => untouched P M u a n v step ca e (f h) ma0 (g h) ma1,
     offAxis P M u a b n v (g h) step ca cb ma1 mb1⟩
  have rowB : v b = 0 ↔ f h n = 0 :=
    ⟨fun e => untouched P M u b n v step cb e (g h) mb1 (f h) mb0,
     offAxis P M u b a n v (f h) step cb ca mb0 ma0⟩

  have shiftE (i : V) (z : k (T (T i)) q = 0) : k (T (H i)) q = 0 := by
    rw [toggle,map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ktw,mul_zero,add_zero]
    exact z
  have hideR : k (T s) q = 0 := by
    by_contra active
    -- The right green keep begins off the blank line. Their
    -- twice-shifted difference is visible, so the marked update
    -- in the same direction must vanish on the initial state.
    have de : δ e₀ ≠ 0 := by
      intro e
      change δ (B (F 2) y) = 0 at zg
      rw [sstep,map_add,map_smul,smul_eq_mul,e,mul_zero,add_zero] at zg
      exact active zg
    have eqMark : r₂ y = 0 := by
      change δ (B (G 2) y) = 0 at wg
      rw [wbaseR,map_add,map_smul,smul_eq_mul,show δ (B U y) = 0 from kth,zero_add] at wg
      exact (mul_eq_zero.mp wg).resolve_right de
    have forwardE : Covers (H y) (W' y) := Edit.eqForward (wbaseR y : Edit (H y) (W' y) e₀ (r₂ y)) eqMark
    have backwardE : Covers (W' y) (H y) := Edit.eqBack (wbaseR y : Edit (H y) (W' y) e₀ (r₂ y)) eqMark
    have h' : k (T (H t)) q ≠ 0 := by
      rw [ts,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        ktw,mul_zero,add_zero]
      exact active
    have ru' : k w (R u) = 0 := seen _ h' _ (reach P M u a b v (f h) (g h)
      step ma0 mb0 ma1 mb1 dep ((k (T (H t))).comp R) rma2 rmb2)
    have qu' : k w (Q u) = 0 := seen _ h' _ (reach P M u a b v (f h) (g h)
      step ma0 mb0 ma1 mb1 dep ((k (T (H t))).comp Q) qma2 qmb2)
    by_cases fN : f h n = 0
    · by_cases gN : g h n = 0
      · rcases lk with e|e
        · rw [e] at lh; exact lh fN
        · rw [e] at lh; exact lh gN
      have v2 : (T (W' y)) ≠ 0 := vecNonzero (T (W' y)) (atState f (W (R x))) wd0
      have v4 : Covers (T (H y)) (T (W' y)) := Covers.map forwardE T
      have v6 : (k (T (W' y))) (M x) = 0 := Covers.forward v4 (atState k (M x)) (kh q)
      have v8 : Covers (T (T (H y))) (T (T (W' y))) := Covers.map v4 T
      have v10 : (k (T (T (W' y)))) (M x) = 0 := Covers.forward v8 (atState k (M x)) kth
      have v13 : (f (T (T (W' y)))) (J n) = 0 := Covers.forward v8 (atState f (J n)) (old ((f (T (T (H y)))).comp J) jpa0 jpb0)
      have v15 : Edit (T y) (H y) d (r y) := toggle y
      have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
      have v17 : Edit (T (T (T y))) (T (T (H y))) (T (T d)) (r y) := Edit.map v16 T
      have v19 : (k (T (T d))) (M x) ≠ 0 := Edit.offset1 v17 (atState k (M x)) active kth
      have v20 : ((atState k (M x)).comp T) ≠ 0 := rowNonzero ((atState k (M x)).comp T) (T d) v19
      have v21 : RowIncl ((atState k (M x)).comp T) ((atState f (J n)).comp T) := rowLine (T (W' y)) d (atState k (M x)) ((atState k (M x)).comp T) ((atState f (J n)).comp T) v2 v6 act v10 (ktw q) v13 (((moveRight w (atState f (J n)) rw' (old ((f (T (T (H y)))).comp J) jpa0 jpb0)).trans (axisR ((f (T (H (H y)))).comp J) jma0 jmb0)).mpr fN) v20
      have v22 : ((atState f (J n)).comp T) (W' y) = 0 := RowIncl.forward v21 (W' y) v6
      have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
      have v32 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v26 fs gs pb0 pb1 nn
      have v33 : Covers (J n) (J (P (Q x))) := Covers.map v32 J
      have v34 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
      have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
      have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
      have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
      have v41 : Covers (M (Q x)) (P (Q x)) := Edit.eqBack v40 (rowB.mpr fN)
      have v42 : Covers (R (M (Q x))) (R (P (Q x))) := Covers.map v41 R
      have v44 : (g (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v42 (g (T (H (T y)))) rmb1
      have v45 : (g (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v36 (atState g (R (P (Q x)))) rt rpb1 v44
      have v46 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
      have v47 : Edit (T (T (W' y))) (T (H (W' y))) (T d) (r (W' y)) := Edit.map v46 T
      have v49 : (g (T (T (W' y)))) (J (P (Q x))) = 0 := Covers.forward v8 (atState g (J (P (Q x)))) jpb1
      have v50 : Covers (P (Q x)) (M (Q x)) := Edit.eqForward v40 (rowB.mpr fN)
      have v51 : Covers (J (P (Q x))) (J (M (Q x))) := Covers.map v50 J
      have v53 : Covers (H (W' y)) (H (H y)) := Covers.map backwardE H
      have v54 : Covers (T (H (W' y))) (T (H (H y))) := Covers.map v53 T
      have v56 : (g (T (H (W' y)))) (J (M (Q x))) ≠ 0 := Covers.back v54 (atState g (J (M (Q x)))) jmb1
      have v57 : (g (T (H (W' y)))) (J (P (Q x))) ≠ 0 := Covers.back v51 (g (T (H (W' y)))) v56
      have v58 : (g (T d)) (J (P (Q x))) ≠ 0 := Edit.offset0 v47 (atState g (J (P (Q x)))) v49 v57
      have v59 : v₀ (P (Q x)) ≠ 0 := Edit.scalar01 v34 (g (T d)) v45 v58
      have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
      have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
      have v65 : (f (T (W' y))) n = 0 := Covers.forward v4 (atState f n) fN
      have v66 : (f (T (W' y))) (P (R x)) = 0 := Covers.forward v63 (f (T (W' y))) v65
      have v67 : Covers (T (W' y)) (T (H y)) := Covers.map backwardE T
      have v69 : (f (T (W' y))) (M (R x)) ≠ 0 := Covers.back v67 (atState f (M (R x))) ma0
      have v70 : (f (T (W' y))) u ≠ 0 := Edit.offset0 v60 (f (T (W' y))) v66 v69
      have v73 : (k (T (H (T y)))) (M x) ≠ 0 := Edit.right1 v36 (atState k (M x)) (ktw q) active
      have v74 : (k (H y)) (R (M (R x))) = 0 := rankR0 (bil (T (H (T y))) (R (M (R x)))) rma2 v73
      have v75 : (k y) (R (M (R x))) = 0 := (bil y (R (M (R x)))).mpr (Or.inr v74)
      have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
      have v80 : (k (H y)) (Q (M (Q x))) = 0 := rankR0 (bil (T (H (T y))) (Q (M (Q x)))) qmb2 v73
      have v81 : (k y) (Q (M (Q x))) = 0 := (bil y (Q (M (Q x)))).mpr (Or.inr v80)
      have v83 : (f (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v42 (f (T (H (T y)))) rmb0
      have v85 : (k (H y)) (R (P (Q x))) = 0 := rankR0 (bil (T (T (T y))) (R (P (Q x)))) rpb2 active
      have v86 : (k y) (R (P (Q x))) = 0 := (bil y (R (P (Q x)))).mpr (Or.inr v85)
      have v88 : (Q (M (Q x))) ≠ 0 := vecNonzero (Q (M (Q x))) (g (T (H (T y)))) qmb1
      have v89 : Covers (Q (M (Q x))) (R (P (Q x))) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (M (Q x))) (R (P (Q x))) rma0 v75 v77 qmb0 v81 v83 v86 v88
      have v90 : (R (P (Q x))) = 0 := Covers.only v89 (g (T (H (T y)))) qmb1 v44
      have v91 : (f (T (W' y))) (R (P (Q x))) = 0 := zeroVec (R (P (Q x))) (f (T (W' y))) v90
      have v92 : (f (T (W' y))) (J (P (Q x))) ≠ 0 := Edit.rightHit v34 (f (T (W' y))) v59 v70 v91
      have v93 : (f (T (W' y))) (J n) ≠ 0 := Covers.back v33 (f (T (W' y))) v92
      exact (v93 v22)
    by_cases gN : g h n = 0
    · have v2 : (T (W' y)) ≠ 0 := vecNonzero (T (W' y)) (atState f (W (R x))) wd0
      have v4 : Covers (T (H y)) (T (W' y)) := Covers.map forwardE T
      have v6 : (k (T (W' y))) (M x) = 0 := Covers.forward v4 (atState k (M x)) (kh q)
      have v8 : Covers (T (T (H y))) (T (T (W' y))) := Covers.map v4 T
      have v10 : (k (T (T (W' y)))) (M x) = 0 := Covers.forward v8 (atState k (M x)) kth
      have v15 : Edit (T y) (H y) d (r y) := toggle y
      have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
      have v17 : Edit (T (T (T y))) (T (T (H y))) (T (T d)) (r y) := Edit.map v16 T
      have v19 : (k (T (T d))) (M x) ≠ 0 := Edit.offset1 v17 (atState k (M x)) active kth
      have v20 : ((atState k (M x)).comp T) ≠ 0 := rowNonzero ((atState k (M x)).comp T) (T d) v19
      have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
      have v32 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v26 fs gs pb0 pb1 nn
      have v34 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
      have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
      have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
      have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
      have v46 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
      have v47 : Edit (T (T (W' y))) (T (H (W' y))) (T d) (r (W' y)) := Edit.map v46 T
      have v53 : Covers (H (W' y)) (H (H y)) := Covers.map backwardE H
      have v54 : Covers (T (H (W' y))) (T (H (H y))) := Covers.map v53 T
      have v56 : (g (T (H (W' y)))) (J (M (Q x))) ≠ 0 := Covers.back v54 (atState g (J (M (Q x)))) jmb1
      have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
      have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
      have v67 : Covers (T (W' y)) (T (H y)) := Covers.map backwardE T
      have v69 : (f (T (W' y))) (M (R x)) ≠ 0 := Covers.back v67 (atState f (M (R x))) ma0
      have v73 : (k (T (H (T y)))) (M x) ≠ 0 := Edit.right1 v36 (atState k (M x)) (ktw q) active
      have v74 : (k (H y)) (R (M (R x))) = 0 := rankR0 (bil (T (H (T y))) (R (M (R x)))) rma2 v73
      have v75 : (k y) (R (M (R x))) = 0 := (bil y (R (M (R x)))).mpr (Or.inr v74)
      have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
      have v80 : (k (H y)) (Q (M (Q x))) = 0 := rankR0 (bil (T (H (T y))) (Q (M (Q x)))) qmb2 v73
      have v81 : (k y) (Q (M (Q x))) = 0 := (bil y (Q (M (Q x)))).mpr (Or.inr v80)
      have v85 : (k (H y)) (R (P (Q x))) = 0 := rankR0 (bil (T (T (T y))) (R (P (Q x)))) rpb2 active
      have v86 : (k y) (R (P (Q x))) = 0 := (bil y (R (P (Q x)))).mpr (Or.inr v85)
      have v88 : (Q (M (Q x))) ≠ 0 := vecNonzero (Q (M (Q x))) (g (T (H (T y)))) qmb1
      have v96 : (k (T (H y))) x = 0 := (bil (T (H y)) x).mpr (Or.inl (kh q))
      have v97 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
      have v99 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (dark q))
      have v100 : (R (R x)) ≠ 0 := vecNonzero (R (R x)) (f (T (T y))) aa0
      have v101 : Edit (R x) (J x) u (v₀ x) := jstep x
      have v102 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v101 R
      have v105 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v35 (atState k (M x)) rt act (dark q)
      have v106 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v105
      have v107 : (k (H y)) (R (R x)) = 0 := Edit.left0 v102 (k (H y)) ru' v106
      have v109 : Edit (Q (P (R x))) (L' (P (R x))) u₁ (v₁ (P (R x))) := lstep (P (R x))
      have v112 : Covers (M (R x)) (P (R x)) := Edit.eqBack v60 (rowA.mpr gN)
      have v113 : Covers (Q (M (R x))) (Q (P (R x))) := Covers.map v112 Q
      have v115 : (f (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v113 (f (T (H (T y)))) qma0
      have v116 : (f (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v36 (atState f (Q (P (R x)))) rt qpa0 v115
      have v118 : (f (T (T (W' y)))) (L' (P (R x))) = 0 := Covers.forward v8 (atState f (L' (P (R x)))) lpa0
      have v119 : Covers (P (R x)) (M (R x)) := Edit.eqForward v60 (rowA.mpr gN)
      have v120 : Covers (L' (P (R x))) (L' (M (R x))) := Covers.map v119 L'
      have v122 : (f (T (H (W' y)))) (L' (M (R x))) ≠ 0 := Covers.back v54 (atState f (L' (M (R x)))) lma0
      have v123 : (f (T (H (W' y)))) (L' (P (R x))) ≠ 0 := Covers.back v120 (f (T (H (W' y)))) v122
      have v124 : (f (T d)) (L' (P (R x))) ≠ 0 := Edit.offset0 v47 (atState f (L' (P (R x)))) v118 v123
      have v125 : v₁ (P (R x)) ≠ 0 := Edit.scalar01 v109 (f (T d)) v116 v124
      have v127 : (k (H y)) (Q (P (R x))) = 0 := rankR0 (bil (T (T (T y))) (Q (P (R x)))) qpa2 active
      have v128 : (k y) (Q (P (R x))) = 0 := (bil y (Q (P (R x)))).mpr (Or.inr v127)
      have v129 : Covers (Q (M (Q x))) (Q (P (R x))) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (M (Q x))) (Q (P (R x))) rma0 v75 v77 qmb0 v81 v115 v128 v88
      have v131 : (g (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v113 (g (T (H (T y)))) qma1
      have v132 : (Q (P (R x))) = 0 := Covers.only v129 (g (T (H (T y)))) qmb1 v131
      have v133 : (g (T (T y))) (Q (P (R x))) = 0 := zeroVec (Q (P (R x))) (g (T (T y))) v132
      have v134 : Covers (L' n) (L' (P (R x))) := Covers.map v63 L'
      have v136 : (g (T (T (W' y)))) (L' n) = 0 := Covers.forward v8 (atState g (L' n)) (old ((g (T (T (H y)))).comp L') lpa1 lpb1)
      have v138 : RowIncl ((atState k (M x)).comp T) ((atState g (L' n)).comp T) := rowLine (T (W' y)) d (atState k (M x)) ((atState k (M x)).comp T) ((atState g (L' n)).comp T) v2 v6 act v10 (ktw q) v136 (((moveRight w (atState g (L' n)) rw' (old ((g (T (T (H y)))).comp L') lpa1 lpb1)).trans (axisB ((g (T (H (H y)))).comp L') lma1 lmb1)).mpr gN) v20
      have v139 : ((atState g (L' n)).comp T) (T y) = 0 := RowIncl.forward v138 (T y) (dark q)
      have v140 : (g (T (T y))) (L' (P (R x))) = 0 := Covers.forward v134 (g (T (T y))) v139
      have v141 : (g (T (T y))) u₁ = 0 := Edit.zeroOffset v109 (g (T (T y))) v125 v133 v140
      have v144 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v105
      have v145 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v144)
      have v147 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
      have v148 : Edit (Q (P (J x))) (Q (M (J x))) (Q u) (v (J x)) := Edit.map v147 Q
      have v150 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr qu')
      have v152 : ((k (H y)).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp Q) noJ
      have v153 : (k y) (Q (P (J x))) = 0 := (bil y (Q (P (J x)))).mpr (Or.inr v152)
      have v154 : (k y) (Q (M (J x))) = 0 := Edit.right0 v148 (k y) v150 v153
      have v157 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v105
      have v158 : (k y) (R (M x)) = 0 := (bil y (R (M x))).mpr (Or.inr v157)
      have v160 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v106)
      have v162 : (R (M x)) ≠ 0 := vecNonzero (R (M x)) (f (H (T y))) rq0
      have v163 : Covers (R (M x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M x)) (R (J x)) qc1 v145 v77 rq1 v158 rc1 v160 v162
      have v164 : Edit (P x) (M x) u (v x) := step x
      have v165 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v164 R
      have v166 : Edit (R (P (J x))) (R (M (J x))) (R u) (v (J x)) := Edit.map v147 R
      have v167 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
      have v169 : v (J x) ≠ 0 := Edit.scalar01 v147 (f (H (H y))) v167 obsju0
      have v170 : ((g (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp R) noJ
      have v172 : (g (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v166 (g (H (H (T y)))) v169 v170 obsju01
      have v173 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
      have v174 : (k y) u₁ ≠ 0 := rankNE (bil y u₁) v173 ku₁
      have v175 : (k y) (L' (P (R x))) ≠ 0 := Edit.rightHit v109 (k y) v125 v174 v128
      have v176 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr ru')
      have v177 : (k y) (R (R x)) = 0 := Edit.left0 v102 (k y) v176 v160
      have v178 : (k y) (R (P x)) = 0 := Edit.left0 v165 (k y) v176 v158
      have v180 : Covers (R (R x)) (R (P x)) := vecLine (L' (P (R x))) (k y) (g (T (T y))) (R (R x)) (R (P x)) v175 v140 v26 v177 aa1 v178 rp1 v100
      have v182 : (R (P x)) = 0 := Covers.only v180 (f (T (T y))) aa0 rp0
      have v183 : (g (H (H (T y)))) (R (P x)) = 0 := zeroVec (R (P x)) (g (H (H (T y)))) v182
      have v184 : (g (H (H (T y)))) (R (M x)) = 0 := Edit.right0 v165 (g (H (H (T y)))) v172 v183
      have v185 : (g (H (H (T y)))) (R (J x)) = 0 := Covers.forward v163 (g (H (H (T y)))) v184
      have v186 : Edit (Q x) (L' x) u₁ (v₁ x) := lstep x
      have v187 : Edit (P (Q x)) (P (L' x)) (P u₁) (v₁ x) := Edit.map v186 P
      have v188 : Edit (R (P (Q x))) (R (P (L' x))) (R (P u₁)) (v₁ x) := Edit.map v187 R
      have v189 : Edit (M (Q x)) (M (L' x)) (M u₁) (v₁ x) := Edit.map v186 M
      have v190 : Edit (R (M (Q x))) (R (M (L' x))) (R (M u₁)) (v₁ x) := Edit.map v189 R
      have v192 : (k (H y)) (R (M (Q x))) = 0 := rankR0 (bil (T (H (T y))) (R (M (Q x)))) rmb2 v73
      have v193 : (k y) (R (M (Q x))) = 0 := (bil y (R (M (Q x)))).mpr (Or.inr v192)
      have v194 : Covers (Q (M (Q x))) (R (M (Q x))) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (M (Q x))) (R (M (Q x))) rma0 v75 v77 qmb0 v81 rmb0 v193 v88
      have v195 : (R (M (Q x))) = 0 := Covers.only v194 (g (T (H (T y)))) qmb1 rmb1
      have v196 : (f (H (H (T y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (H (H (T y)))) v195
      have v198 : v₁ x ≠ 0 := Edit.scalar01 v190 (f (H (H (T y)))) v196 obslu00
      have v201 : ((g (T (H (T y)))).comp R) (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
      have v202 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v40 ((g (T (H (T y)))).comp R) (fun e => fN (rowB.mp e)) v201 rmb1
      have v203 : ((g (T (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (T y)))).comp R) noJ
      have v204 : ((g (T (H (T y)))).comp R) (M (J x)) = 0 := Edit.right0 v147 ((g (T (H (T y)))).comp R) v202 v203
      have v205 : ((k (H y)).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp R) noJ
      have v206 : (k y) (R (P (J x))) = 0 := (bil y (R (P (J x)))).mpr (Or.inr v205)
      have v207 : (k y) (R (M (J x))) = 0 := Edit.right0 v166 (k y) v176 v206
      have v209 : (R (M (J x))) ≠ 0 := vecNonzero (R (M (J x))) (f (H (H (T y)))) obsju00
      have v210 : Covers (R (M (J x))) (R (P (Q x))) := vecLine (Q (M (Q x))) (g (T (H (T y)))) (k y) (R (M (J x))) (R (P (Q x))) qmb1 v81 v77 v204 v207 v201 v86 v209
      have v211 : (g (H (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v210 (g (H (H (T y)))) obsju01
      have v213 : ((g (H (H (T y)))).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((g (H (H (T y)))).comp R) noL
      have v214 : (g (H (H (T y)))) (R (P u₁)) = 0 := Edit.zeroOffset v188 (g (H (H (T y)))) v198 v211 v213
      have v215 : ((k (H y)).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((k (H y)).comp R) noL
      have v216 : (k y) (R (P (L' x))) = 0 := (bil y (R (P (L' x)))).mpr (Or.inr v215)
      have v217 : (k y) (R (P u₁)) = 0 := Edit.zeroOffset v188 (k y) v198 v86 v216
      have v219 : (R (J x)) ≠ 0 := vecNonzero (R (J x)) (f (H (T y))) rc0
      have v220 : Covers (R (J x)) (R (P u₁)) := vecLine (Q (M (J x))) (g (H (H (T y)))) (k y) (R (J x)) (R (P u₁)) obsju11 v154 v77 v185 v160 v214 v217 v219
      have v221 : (g (H (T y))) (R (P u₁)) = 0 := Covers.forward v220 (g (H (T y))) rc1
      have v223 : (g (H (T y))) (R (P x)) = 0 := zeroVec (R (P x)) (g (H (T y))) v182
      have v224 : (g (H (T y))) (R u) = 0 := Edit.zeroOffset v165 (g (H (T y))) qshift v223 rq1
      have v225 : (g (H (T y))) (R (R x)) = 0 := Edit.left0 v102 (g (H (T y))) v224 rc1
      have v226 : Edit (R (P (Q x))) (R (M (Q x))) (R u) (v (Q x)) := Edit.map v40 R
      have v227 : (f (T (W' y))) (P (R x)) ≠ 0 := Covers.back v119 (f (T (W' y))) v69
      have v228 : (P (R x)) ≠ 0 := vecNonzero (P (R x)) (f (T (W' y))) v227
      have v229 : Covers (P (R x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (R x)) n aa0 aa1 v26 pa0 pa1 fs gs v228
      have v230 : Covers (R (P (R x))) (R n) := Covers.map v229 R
      have v232 : (k (H y)) (R (P (R x))) = 0 := rankR0 (bil (T (T (T y))) (R (P (R x)))) rpa2 active
      have v233 : (k y) (R (P (R x))) = 0 := (bil y (R (P (R x)))).mpr (Or.inr v232)
      have v234 : (k y) (R n) = 0 := Covers.forward v230 (k y) v233
      have v235 : ((f (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp R) noJ
      have v236 : (f (H (H (T y)))) (R u) ≠ 0 := Edit.offset0 v166 (f (H (H (T y)))) v235 obsju00
      have v237 : (R u) ≠ 0 := vecNonzero (R u) (f (H (H (T y)))) v236
      have v238 : Covers (R u) (R n) := vecLine (Q (M (Q x))) (g (T (H (T y)))) (k y) (R u) (R n) qmb1 v81 v77 v202 v176 (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1) v234 v237
      have v240 : (f (T d)) (R u) ≠ 0 := Covers.back v238 (f (T d)) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
      have v241 : (f (T d)) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T d)) v195
      have v242 : (f (T d)) (R (P (Q x))) ≠ 0 := Edit.leftHit v226 (f (T d)) (fun e => fN (rowB.mp e)) v240 v241
      have v243 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
      have v244 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v243 T
      have v246 : ((f (T (T (H y)))).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((f (T (T (H y)))).comp R) noL
      have v247 : ((f (T (H (H y)))).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((f (T (H (H y)))).comp R) noL
      have v248 : (f (T d)) (R (P (L' x))) = 0 := Edit.zeroOffset v244 (atState f (R (P (L' x)))) rw' v246 v247
      have v249 : (f (T d)) (R (P u₁)) ≠ 0 := Edit.offset1 v188 (f (T d)) v242 v248
      have v250 : (R (P u₁)) ≠ 0 := vecNonzero (R (P u₁)) (f (T d)) v249
      have v251 : Covers (R (P u₁)) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (P u₁)) (R (R x)) qc1 v145 v77 v221 v217 v225 v177 v250
      have v252 : Covers (R (J x)) (R (P (Q x))) := vecLine (Q (M (J x))) (g (H (H (T y)))) (k y) (R (J x)) (R (P (Q x))) obsju11 v154 v77 v185 v160 v211 v86 v219
      have v253 : (g (H (T y))) (R (P (Q x))) = 0 := Covers.forward v252 (g (H (T y))) rc1
      have v254 : Covers (R (R x)) (R (P (Q x))) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (R x)) (R (P (Q x))) qc1 v145 v77 v225 v177 v253 v86 v100
      have v255 : (g (T (T (T y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (T (T y)))) v195
      have v256 : (g (T (T (T y)))) (R u) = 0 := Edit.zeroOffset v226 (g (T (T (T y)))) (fun e => fN (rowB.mp e)) rpb1 v255
      have v257 : (g (T d)) (R u) = 0 := Edit.zeroOffset v36 (atState g (R u)) rt v256 v202
      have v258 : Covers n (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (P x)) aa0 aa1 v26 fs gs rp0 rp1 nn
      have v261 : (g (T d)) n = 0 := Edit.zeroOffset v16 (atState g n) ry gs gN
      have v262 : (g (T d)) (R (P x)) = 0 := Covers.forward v258 (g (T d)) v261
      have v263 : (g (T d)) (R (M x)) = 0 := Edit.right0 v165 (g (T d)) v257 v262
      have v264 : (g (T d)) (R (J x)) = 0 := Covers.forward v163 (g (T d)) v263
      have v265 : (g (T d)) (R (R x)) = 0 := Edit.left0 v102 (g (T d)) v257 v264
      have v266 : (g (T (H y))) (R (R x)) = 0 := Edit.right0 v16 (atState g (R (R x))) v265 aa1
      have v267 : (g (T (W' y))) (R (R x)) = 0 := Covers.forward v4 (atState g (R (R x))) v266
      have v268 : (g d) (R (R x)) = 0 := Edit.zeroOffset v35 (atState g (R (R x))) rt aa1 v225
      have v269 : RowIncl ((atState k (M x)).comp T) (atState g (R (R x))) := rowLine (T (W' y)) d (atState k (M x)) ((atState k (M x)).comp T) (atState g (R (R x))) v2 v6 act v10 (ktw q) v267 v268 v20
      have v270 : (atState g (R (R x))) = 0 := RowIncl.only v269 (T (T y)) active aa1
      have v271 : (g (T (H (W' y)))) (R (R x)) = 0 := zeroRow (atState g (R (R x))) (T (H (W' y))) v270
      have v272 : (g (T (H (W' y)))) (R (P (Q x))) = 0 := Covers.forward v254 (g (T (H (W' y)))) v271
      have v273 : Covers (H (H y)) (H (W' y)) := Covers.map forwardE H
      have v274 : Covers (T (H (H y))) (T (H (W' y))) := Covers.map v273 T
      have v276 : (g (T (H (W' y)))) (J n) = 0 := Covers.forward v274 (atState g (J n)) ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mpr gN)
      have v277 : ((g (T (H (W' y)))).comp J) (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (W' y)))).comp J) v276
      have v278 : Edit (R (M (Q x))) (J (M (Q x))) u (v₀ (M (Q x))) := jstep (M (Q x))
      have v279 : (g (T (H (W' y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (H (W' y)))) v195
      have v280 : (g (T (H (W' y)))) u ≠ 0 := Edit.offset0 v278 (g (T (H (W' y)))) v279 v56
      have v281 : v₀ (P (Q x)) = 0 := Edit.scalar00 v34 (g (T (H (W' y)))) v272 v277 v280
      have v282 : Covers (J (P (Q x))) (R (P (Q x))) := Edit.eqBack v34 v281
      have v284 : (f (T (T (W' y)))) (J (P (Q x))) = 0 := Covers.forward v8 (atState f (J (P (Q x)))) jpb0
      have v285 : (f (T (T (W' y)))) (R (P (Q x))) = 0 := Covers.forward v282 (f (T (T (W' y)))) v284
      have v286 : Edit (T (T (W' y))) (H (T (W' y))) d (r (T (W' y))) := toggle (T (W' y))
      have v288 : ((f (T (W' y))).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((f (T (W' y))).comp R) noL
      have v289 : ((f (H (W' y))).comp R) (P (L' x)) = 0 := zeroVec (P (L' x)) ((f (H (W' y))).comp R) noL
      have v290 : (f d) (R (P (L' x))) = 0 := Edit.zeroOffset v46 (atState f (R (P (L' x)))) re v288 v289
      have v291 : v₀ (P (L' x)) = 0 := zeroVec (P (L' x)) v₀ noL
      have v292 : Edit (R (P (L' x))) (J (P (L' x))) u (v₀ (P (L' x))) := jstep (P (L' x))
      have v293 : Covers (J (P (L' x))) (R (P (L' x))) := Edit.eqBack v292 v291
      have v294 : Covers (H (T (H y))) (H (T (W' y))) := Covers.map v4 H
      have v296 : (f (H (T (W' y)))) (J (P (L' x))) = 0 := Covers.forward v294 (atState f (J (P (L' x)))) obsldj0
      have v297 : (f (H (T (W' y)))) (R (P (L' x))) = 0 := Covers.forward v293 (f (H (T (W' y)))) v296
      have v298 : (f (T (T (W' y)))) (R (P (L' x))) = 0 := Edit.left0 v286 (atState f (R (P (L' x)))) v290 v297
      have v299 : (f (T (T (W' y)))) (R (P u₁)) = 0 := Edit.zeroOffset v188 (f (T (T (W' y)))) v198 v285 v298
      have v300 : (f (T (T (W' y)))) (R (R x)) = 0 := Covers.forward v251 (f (T (T (W' y)))) v299
      have v301 : (f (T (T (W' y)))) (Q (P (R x))) = 0 := zeroVec (Q (P (R x))) (f (T (T (W' y)))) v132
      have v302 : (f (T (T (W' y)))) u₁ = 0 := Edit.zeroOffset v109 (f (T (T (W' y)))) v125 v301 v118
      have v303 : RowIncl (g (T (T y))) (f (T (T (W' y)))) := rowLine (R (R x)) u₁ (k (H y)) (g (T (T y))) (f (T (T (W' y)))) v100 v107 ku₁ aa1 v141 v300 v302 v26
      have v304 : (f (T (T (W' y)))) n = 0 := RowIncl.forward v303 n gs
      have v305 : (k (T (T (W' y)))) x = 0 := (bil (T (T (W' y))) x).mpr (Or.inl v10)
      have v306 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
      have v307 : Covers (T (T y)) (T (T (W' y))) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (T (W' y))) fN v96 v97 fs v99 v304 v305 v306
      have v308 : Edit (R (P (R x))) (J (P (R x))) u (v₀ (P (R x))) := jstep (P (R x))
      have v309 : Covers (R n) (R (P (R x))) := Covers.map v63 R
      have v310 : (g (H (T y))) (R n) = 0 := Covers.forward v238 (g (H (T y))) v224
      have v311 : (g (H (T y))) (R (P (R x))) = 0 := Covers.forward v309 (g (H (T y))) v310
      have v312 : Covers (R (R x)) (R (P (R x))) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (R x)) (R (P (R x))) qc1 v145 v77 v225 v177 v311 v233 v100
      have v313 : (g (T (H (W' y)))) (R (P (R x))) = 0 := Covers.forward v312 (g (T (H (W' y)))) v271
      have v314 : Covers (J (M (R x))) (J (P (R x))) := Covers.map v112 J
      have v316 : (g (T (H (W' y)))) (J (M (R x))) = 0 := Covers.forward v274 (atState g (J (M (R x)))) jma1
      have v317 : (g (T (H (W' y)))) (J (P (R x))) = 0 := Covers.forward v314 (g (T (H (W' y)))) v316
      have v318 : v₀ (P (R x)) = 0 := Edit.scalar00 v308 (g (T (H (W' y)))) v313 v317 v280
      have v319 : Covers (J (P (R x))) (R (P (R x))) := Edit.eqBack v308 v318
      have v320 : Covers (R (P (R x))) (R (M (R x))) := Covers.map v119 R
      have v321 : (f (T (H (T y)))) (R (P (R x))) ≠ 0 := Covers.back v320 (f (T (H (T y)))) rma0
      have v322 : (R (P (R x))) ≠ 0 := vecNonzero (R (P (R x))) (f (T (H (T y)))) v321
      have v323 : Covers (R (P (R x))) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (P (R x))) (R (R x)) qc1 v145 v77 v311 v233 v225 v177 v322
      have v324 : (f (T (T y))) (R (P (R x))) ≠ 0 := Covers.back v323 (f (T (T y))) aa0
      have v325 : (f (T (T y))) (J (P (R x))) ≠ 0 := Covers.back v319 (f (T (T y))) v324
      have v327 : (f (T (T (W' y)))) (J (P (R x))) = 0 := Covers.forward v8 (atState f (J (P (R x)))) jpa0
      have v328 : (T (T (W' y))) = 0 := Covers.only v307 (atState f (J (P (R x)))) v325 v327
      have v329 : (f (T (T (W' y)))) u = 0 := zeroVec (T (T (W' y))) (atState f u) v328
      have v330 : (g (T (H (H y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (H (H y)))) v195
      have v331 : v₀ (M (Q x)) ≠ 0 := Edit.scalar01 v278 (g (T (H (H y)))) v330 jmb1
      have v332 : (f (T (H (W' y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (H (W' y)))) v195
      have v334 : (f (T (H (W' y)))) (J (M (Q x))) = 0 := Covers.forward v274 (atState f (J (M (Q x)))) jmb0
      have v335 : (f (T (H (W' y)))) u = 0 := Edit.zeroOffset v278 (f (T (H (W' y)))) v331 v332 v334
      have v336 : (f (T d)) u = 0 := Edit.zeroOffset v47 (atState f u) re v329 v335
      have v337 : RowIncl ((atState k (M x)).comp T) ((atState f u).comp T) := rowLine (T (W' y)) d (atState k (M x)) ((atState k (M x)).comp T) ((atState f u).comp T) v2 v6 act v10 (ktw q) v329 v336 v20
      have v338 : Edit (Q (Q x)) (L' (Q x)) u₁ (v₁ (Q x)) := lstep (Q x)
      have v339 : (g (T (W' y))) (Q (P (R x))) = 0 := zeroVec (Q (P (R x))) (g (T (W' y))) v132
      have v340 : ((atState g (L' n)).comp T) (W' y) = 0 := RowIncl.forward v138 (W' y) v6
      have v341 : (g (T (W' y))) (L' (P (R x))) = 0 := Covers.forward v134 (g (T (W' y))) v340
      have v342 : (g (T (W' y))) u₁ = 0 := Edit.zeroOffset v109 (g (T (W' y))) v125 v339 v341
      have v344 : (g (T (W' y))) (L' (Q x)) ≠ 0 := Covers.back v67 (atState g (L' (Q x))) obs1l1
      have v345 : (g (T (W' y))) (Q (Q x)) ≠ 0 := Edit.left1 v338 (g (T (W' y))) v342 v344
      have v347 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
      have v348 : (g (T (W' y))) n = 0 := Covers.forward v4 (atState g n) gN
      have v349 : (g (T (W' y))) (P (Q x)) = 0 := Covers.forward v32 (g (T (W' y))) v348
      have v350 : ((f (H (H (T y)))).comp R) u ≠ 0 := Edit.offset0 v147 ((f (H (H (T y)))).comp R) v235 obsju00
      have v351 : ((f (H (H (T y)))).comp R) (P (Q x)) ≠ 0 := Edit.leftHit v40 ((f (H (H (T y)))).comp R) (fun e => fN (rowB.mp e)) v350 v196
      have v352 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) ((f (H (H (T y)))).comp R) v351
      have v353 : Covers (P (Q x)) n := vecLine (Q (Q x)) (g (T (W' y))) (f (T (T y))) (P (Q x)) n v345 bb0 v347 v349 pb0 v348 fs v352
      have v354 : (f (T (W' y))) n ≠ 0 := Covers.back v67 (atState f n) fN
      have v355 : (f (T (W' y))) (P (Q x)) ≠ 0 := Covers.back v353 (f (T (W' y))) v354
      have v357 : (f (T (W' y))) (M (Q x)) = 0 := Covers.forward v4 (atState f (M (Q x))) mb0
      have v358 : (f (T (W' y))) u ≠ 0 := Edit.offset1 v40 (f (T (W' y))) v355 v357
      have v359 : ((atState k (M x)).comp T) (W' y) ≠ 0 := RowIncl.back v337 (W' y) v358
      exact (v359 v6)
    have v4 : Covers (T (H y)) (T (W' y)) := Covers.map forwardE T
    have v6 : (k (T (W' y))) (M x) = 0 := Covers.forward v4 (atState k (M x)) (kh q)
    have v15 : Edit (T y) (H y) d (r y) := toggle y
    have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
    have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
    have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
    have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
    have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
    have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
    have v67 : Covers (T (W' y)) (T (H y)) := Covers.map backwardE T
    have v73 : (k (T (H (T y)))) (M x) ≠ 0 := Edit.right1 v36 (atState k (M x)) (ktw q) active
    have v74 : (k (H y)) (R (M (R x))) = 0 := rankR0 (bil (T (H (T y))) (R (M (R x)))) rma2 v73
    have v75 : (k y) (R (M (R x))) = 0 := (bil y (R (M (R x)))).mpr (Or.inr v74)
    have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
    have v80 : (k (H y)) (Q (M (Q x))) = 0 := rankR0 (bil (T (H (T y))) (Q (M (Q x)))) qmb2 v73
    have v81 : (k y) (Q (M (Q x))) = 0 := (bil y (Q (M (Q x)))).mpr (Or.inr v80)
    have v88 : (Q (M (Q x))) ≠ 0 := vecNonzero (Q (M (Q x))) (g (T (H (T y)))) qmb1
    have v101 : Edit (R x) (J x) u (v₀ x) := jstep x
    have v105 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v35 (atState k (M x)) rt act (dark q)
    have v106 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v105
    have v144 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v105
    have v145 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v144)
    have v147 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
    have v148 : Edit (Q (P (J x))) (Q (M (J x))) (Q u) (v (J x)) := Edit.map v147 Q
    have v160 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v106)
    have v164 : Edit (P x) (M x) u (v x) := step x
    have v166 : Edit (R (P (J x))) (R (M (J x))) (R u) (v (J x)) := Edit.map v147 R
    have v167 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
    have v169 : v (J x) ≠ 0 := Edit.scalar01 v147 (f (H (H y))) v167 obsju0
    have v170 : ((g (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp R) noJ
    have v172 : (g (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v166 (g (H (H (T y)))) v169 v170 obsju01
    have v173 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
    have v174 : (k y) u₁ ≠ 0 := rankNE (bil y u₁) v173 ku₁
    have v176 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr ru')
    have v192 : (k (H y)) (R (M (Q x))) = 0 := rankR0 (bil (T (H (T y))) (R (M (Q x)))) rmb2 v73
    have v193 : (k y) (R (M (Q x))) = 0 := (bil y (R (M (Q x)))).mpr (Or.inr v192)
    have v194 : Covers (Q (M (Q x))) (R (M (Q x))) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (M (Q x))) (R (M (Q x))) rma0 v75 v77 qmb0 v81 rmb0 v193 v88
    have v195 : (R (M (Q x))) = 0 := Covers.only v194 (g (T (H (T y)))) qmb1 rmb1
    have v196 : (f (H (H (T y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (H (H (T y)))) v195
    have v226 : Edit (R (P (Q x))) (R (M (Q x))) (R u) (v (Q x)) := Edit.map v40 R
    have v235 : ((f (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp R) noJ
    have v236 : (f (H (H (T y)))) (R u) ≠ 0 := Edit.offset0 v166 (f (H (H (T y)))) v235 obsju00
    have v237 : (R u) ≠ 0 := vecNonzero (R u) (f (H (H (T y)))) v236
    have v255 : (g (T (T (T y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (T (T y)))) v195
    have v256 : (g (T (T (T y)))) (R u) = 0 := Edit.zeroOffset v226 (g (T (T (T y)))) (fun e => fN (rowB.mp e)) rpb1 v255
    have v273 : Covers (H (H y)) (H (W' y)) := Covers.map forwardE H
    have v274 : Covers (T (H (H y))) (T (H (W' y))) := Covers.map v273 T
    have v278 : Edit (R (M (Q x))) (J (M (Q x))) u (v₀ (M (Q x))) := jstep (M (Q x))
    have v330 : (g (T (H (H y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (H (H y)))) v195
    have v331 : v₀ (M (Q x)) ≠ 0 := Edit.scalar01 v278 (g (T (H (H y)))) v330 jmb1
    have v332 : (f (T (H (W' y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (H (W' y)))) v195
    have v334 : (f (T (H (W' y)))) (J (M (Q x))) = 0 := Covers.forward v274 (atState f (J (M (Q x)))) jmb0
    have v335 : (f (T (H (W' y)))) u = 0 := Edit.zeroOffset v278 (f (T (H (W' y)))) v331 v332 v334
    have v347 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
    have v350 : ((f (H (H (T y)))).comp R) u ≠ 0 := Edit.offset0 v147 ((f (H (H (T y)))).comp R) v235 obsju00
    have v351 : ((f (H (H (T y)))).comp R) (P (Q x)) ≠ 0 := Edit.leftHit v40 ((f (H (H (T y)))).comp R) (fun e => fN (rowB.mp e)) v350 v196
    have v352 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) ((f (H (H (T y)))).comp R) v351
    have v354 : (f (T (W' y))) n ≠ 0 := Covers.back v67 (atState f n) fN
    have v357 : (f (T (W' y))) (M (Q x)) = 0 := Covers.forward v4 (atState f (M (Q x))) mb0
    have v362 : (g (T d)) n ≠ 0 := Edit.offset0 v16 (atState g n) gs gN
    have v364 : ((g (T (H (T y)))).comp R) (P (R x)) = 0 := Covers.forward v63 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v366 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v60 ((g (T (H (T y)))).comp R) (fun e => gN (rowA.mp e)) v364 rma1
    have v367 : (g (T d)) (R u) = 0 := Edit.zeroOffset v36 (atState g (R u)) rt v256 v366
    have v369 : (Q x) ≠ 0 := vecNonzero (Q x) (g (T y)) b1
    have v371 : Covers (P (Q x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (Q x)) n aa0 aa1 v26 pb0 pb1 fs gs v352
    have v372 : (f (T (H y))) (P (Q x)) ≠ 0 := Covers.back v371 (f (T (H y))) fN
    have v373 : (f (T (H y))) u ≠ 0 := Edit.offset1 v40 (f (T (H y))) v372 mb0
    have v374 : (f (T (H y))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (H y))) v195
    have v375 : (f (T (H y))) (J (M (Q x))) ≠ 0 := Edit.rightHit v278 (f (T (H y))) v331 v373 v374
    have v377 : (f (T (T y))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (T y))) v195
    have v379 : (g (T (T y))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (g (T (T y))) v195
    have v380 : ((f (T (T y))).comp R) ≠ 0 := rowNonzero ((f (T (T y))).comp R) (R x) aa0
    have v381 : RowIncl ((f (T (T y))).comp R) ((g (T (T y))).comp R) := rowLine (Q x) (M (Q x)) ((f (T (H y))).comp J) ((f (T (T y))).comp R) ((g (T (T y))).comp R) v369 obs1j0 v375 rb0 v377 rb1 v379 v380
    have v382 : ((g (T (T y))).comp R) = 0 := RowIncl.only v381 (R x) aa0 aa1
    have v383 : ((g (T (T y))).comp R) u = 0 := zeroRow ((g (T (T y))).comp R) u v382
    have v385 : (T (H (W' y))) ≠ 0 := vecNonzero (T (H (W' y))) (atState f (W (M (R x)))) wma0
    have v386 : (f (T (W' y))) (P (Q x)) ≠ 0 := Covers.back v371 (f (T (W' y))) v354
    have v387 : (f (T (W' y))) u ≠ 0 := Edit.offset1 v40 (f (T (W' y))) v386 v357
    have v389 : Edit (Q (M (R x))) (L' (M (R x))) u₁ (v₁ (M (R x))) := lstep (M (R x))
    have v391 : (k (H y)) (Q (M (R x))) = 0 := rankR0 (bil (T (H (T y))) (Q (M (R x)))) qma2 v73
    have v392 : (k y) (Q (M (R x))) = 0 := (bil y (Q (M (R x)))).mpr (Or.inr v391)
    have v393 : Covers (Q (M (Q x))) (Q (M (R x))) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (M (Q x))) (Q (M (R x))) rma0 v75 v77 qmb0 v81 qma0 v392 v88
    have v394 : (Q (M (R x))) = 0 := Covers.only v393 (g (T (H (T y)))) qmb1 qma1
    have v395 : (f (T (H (H y)))) (Q (M (R x))) = 0 := zeroVec (Q (M (R x))) (f (T (H (H y)))) v394
    have v396 : v₁ (M (R x)) ≠ 0 := Edit.scalar01 v389 (f (T (H (H y)))) v395 lma0
    have v397 : (g (T (H (W' y)))) (Q (M (R x))) = 0 := zeroVec (Q (M (R x))) (g (T (H (W' y)))) v394
    have v399 : (g (T (H (W' y)))) (L' (M (R x))) = 0 := Covers.forward v274 (atState g (L' (M (R x)))) lma1
    have v400 : (g (T (H (W' y)))) u₁ = 0 := Edit.zeroOffset v389 (g (T (H (W' y)))) v396 v397 v399
    have v401 : Edit (Q (R x)) (L' (R x)) u₁ (v₁ (R x)) := lstep (R x)
    have v402 : Edit (Q (R x)) (Q (J x)) (Q u) (v₀ x) := Edit.map v101 Q
    have v403 : Edit (Q (P (R x))) (Q (M (R x))) (Q u) (v (R x)) := Edit.map v60 Q
    have v404 : (f (T (T (T y)))) (Q (M (R x))) = 0 := zeroVec (Q (M (R x))) (f (T (T (T y)))) v394
    have v405 : (f (T (T (T y)))) (Q u) = 0 := Edit.zeroOffset v403 (f (T (T (T y)))) (fun e => gN (rowA.mp e)) qpa0 v404
    have v407 : ((f (T (H (T y)))).comp Q) (P (R x)) = 0 := Covers.forward v63 ((f (T (H (T y)))).comp Q) (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)
    have v408 : ((f (T (H (T y)))).comp Q) u = 0 := Edit.zeroOffset v60 ((f (T (H (T y)))).comp Q) (fun e => gN (rowA.mp e)) v407 qma0
    have v409 : (f (T d)) (Q u) = 0 := Edit.zeroOffset v36 (atState f (Q u)) rt v405 v408
    have v412 : (k (H y)) (Q (M x)) = 0 := rankR0 (bil (H (T y)) (Q (M x))) obsu12 v105
    have v413 : (k y) (Q (M x)) = 0 := (bil y (Q (M x))).mpr (Or.inr v412)
    have v416 : (Q (M x)) ≠ 0 := vecNonzero (Q (M x)) (g (H (T y))) zq1
    have v417 : Covers (Q (M x)) (Q (J x)) := vecLine (R (J x)) (f (H (T y))) (k y) (Q (M x)) (Q (J x)) rc0 v160 v77 obsu10 v413 qc0 v145 v416
    have v418 : ((g (H (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp Q) noJ
    have v419 : (g (H (H (T y)))) (Q u) ≠ 0 := Edit.offset0 v148 (g (H (H (T y)))) v418 obsju11
    have v420 : (k (H (T y))) (R u) = 0 := (bil (H (T y)) (R u)).mpr (Or.inr ru')
    have v421 : (k (H (T y))) (Q u) = 0 := (bil (H (T y)) (Q u)).mpr (Or.inr qu')
    have v423 : (f (T (T (T y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (T (T y)))) v195
    have v424 : (f (T (T (T y)))) (R u) = 0 := Edit.zeroOffset v226 (f (T (T (T y)))) (fun e => fN (rowB.mp e)) rpb0 v423
    have v425 : (k (H (T y))) ≠ 0 := rowNonzero (k (H (T y))) (M x) v105
    have v426 : RowIncl (k (H (T y))) (f (T (T (T y)))) := rowLine (R u) (Q u) (g (H (H (T y)))) (k (H (T y))) (f (T (T (T y)))) v237 v172 v419 v420 v421 v424 v405 v425
    have v427 : (f (T (T (T y)))) (Q (M x)) = 0 := RowIncl.forward v426 (Q (M x)) obsu12
    have v429 : Covers (Q x) (P x) := vecLine (M (Q x)) ((f (T (H y))).comp J) ((f (T (T y))).comp R) (Q x) (P x) v375 v377 v380 obs1j0 rb0 obsdj0 rp0 v369
    have v431 : (P x) = 0 := Covers.only v429 (g (T y)) b1 p1
    have v432 : ((f (T (H (T y)))).comp Q) (P x) = 0 := zeroVec (P x) ((f (T (H (T y)))).comp Q) v431
    have v433 : ((f (T (H (T y)))).comp Q) (M x) = 0 := Edit.right0 v164 ((f (T (H (T y)))).comp Q) v408 v432
    have v434 : (f (T d)) (Q (M x)) = 0 := Edit.zeroOffset v36 (atState f (Q (M x))) rt v427 v433
    have v435 : (f (T d)) (Q (J x)) = 0 := Covers.forward v417 (f (T d)) v434
    have v436 : (f (T d)) (Q (R x)) = 0 := Edit.left0 v402 (f (T d)) v409 v435
    have v438 : (f (T (H y))) (Q (R x)) = 0 := Edit.right0 v16 (atState f (Q (R x))) v436 qa0
    have v440 : v₁ (R x) ≠ 0 := Edit.scalar01 v401 (f (T (H y))) v438 la0
    have v442 : Covers n (Q (R x)) := vecLine (Q (Q x)) (g (T (T y))) (f (T (T y))) n (Q (R x)) bb1 bb0 v347 gs fs qa1 qa0 nn
    have v443 : (Q (R x)) = 0 := Covers.only v442 (f (T (H y))) fN v438
    have v444 : (g (T (W' y))) (Q (R x)) = 0 := zeroVec (Q (R x)) (g (T (W' y))) v443
    have v446 : (g (T (W' y))) (L' (R x)) = 0 := Covers.forward v4 (atState g (L' (R x))) obs0l1
    have v447 : (g (T (W' y))) u₁ = 0 := Edit.zeroOffset v401 (g (T (W' y))) v440 v444 v446
    have v449 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
    have v450 : RowIncl (atState k (M x)) (atState g u₁) := rowLine (T (H (W' y))) (T (W' y)) (atState f u) (atState k (M x)) (atState g u₁) v385 v335 v387 (shiftE (W' y) wg) v6 v400 v447 v449
    have v451 : (g (T d)) u₁ = 0 := RowIncl.forward v450 (T d) (ktw q)
    have v452 : (g (T (T y))) u₁ = 0 := RowIncl.forward v450 (T (T y)) (dark q)
    have v453 : Covers (R u) u₁ := vecLine n (g (T d)) (g (T (T y))) (R u) u₁ v362 gs v26 v367 v383 v451 v452 v237
    have v454 : (k y) u₁ = 0 := Covers.forward v453 (k y) v176
    exact (v174 v454)

  have quietT (i : V) : k (T i) q = 0 :=
    basis s h w (atState f (R a)) (atState l n) (atState k q)
      aa0 ls lh (dark _) (kh _) q2 ((atState k q).comp T) hideR kth (kh _) i
  have by' : β y ≠ 0 := by
    intro e
    change k (B (F 2) y) (Z x) ≠ 0 at gp2
    rw [sstep,e,zero_smul,add_zero] at gp2
    exact gp2 (quiet _ (quietT y) _)
  by_cases fN : f h n = 0
  · by_cases gN : g h n = 0
    · rcases lk with e|e
      · rw [e] at lh; exact lh fN
      · rw [e] at lh; exact lh gN
    have v15 : Edit (T y) (H y) d (r y) := toggle y
    have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
    have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
    have v34 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
    have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
    have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
    have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v41 : Covers (M (Q x)) (P (Q x)) := Edit.eqBack v40 (rowB.mpr fN)
    have v42 : Covers (R (M (Q x))) (R (P (Q x))) := Covers.map v41 R
    have v44 : (g (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v42 (g (T (H (T y)))) rmb1
    have v45 : (g (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v36 (atState g (R (P (Q x)))) rt rpb1 v44
    have v50 : Covers (P (Q x)) (M (Q x)) := Edit.eqForward v40 (rowB.mpr fN)
    have v51 : Covers (J (P (Q x))) (J (M (Q x))) := Covers.map v50 J
    have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
    have v101 : Edit (R x) (J x) u (v₀ x) := jstep x
    have v105 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v35 (atState k (M x)) rt act (dark q)
    have v106 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v105
    have v144 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v105
    have v145 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v144)
    have v160 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v106)
    have v164 : Edit (P x) (M x) u (v x) := step x
    have v219 : (R (J x)) ≠ 0 := vecNonzero (R (J x)) (f (H (T y))) rc0
    have v243 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
    have v244 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v243 T
    have v306 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
    have v362 : (g (T d)) n ≠ 0 := Edit.offset0 v16 (atState g n) gs gN
    have v369 : (Q x) ≠ 0 := vecNonzero (Q x) (g (T y)) b1
    have v449 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
    have v469 : (g (T (T y))) (M (Q x)) = 0 := Covers.forward v50 (g (T (T y))) pb1
    have v492 : (g (T (H y))) (P (Q x)) ≠ 0 := Covers.back v50 (g (T (H y))) mb1
    have v510 : (g (T (H (H y)))) (J (P (Q x))) ≠ 0 := Covers.back v51 (g (T (H (H y)))) jmb1
    have v511 : (g (T d)) (J (P (Q x))) ≠ 0 := Edit.offset0 v244 (atState g (J (P (Q x)))) jpb1 v510
    have v512 : v₀ (P (Q x)) ≠ 0 := Edit.scalar01 v34 (g (T d)) v45 v511
    have v518 : (f (T y)) ≠ 0 := rowNonzero (f (T y)) (R x) a0
    have v519 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
    have v520 : (f (T (T y))) (M (Q x)) = 0 := Covers.forward v50 (f (T (T y))) pb0
    have v521 : (M (Q x)) ≠ 0 := vecNonzero (M (Q x)) (g (T (H y))) mb1
    have v522 : Covers (M (Q x)) (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (Q x)) (R (Q x)) aa0 aa1 v26 v520 v469 rb0 rb1 v521
    have v523 : (f (T (H y))) (R (Q x)) = 0 := Covers.forward v522 (f (T (H y))) mb0
    have v524 : Covers (M (Q x)) (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (Q x)) (P (R x)) aa0 aa1 v26 v520 v469 pa0 pa1 v521
    have v525 : (f (T (H y))) (P (R x)) = 0 := Covers.forward v524 (f (T (H y))) mb0
    have v526 : (f (T (H y))) u ≠ 0 := Edit.offset0 v60 (f (T (H y))) v525 ma0
    have v527 : v₀ (Q x) = 0 := Edit.scalar00 v519 (f (T (H y))) v523 obs1j0 v526
    have v529 : Edit (R (P x)) (J (P x)) u (v₀ (P x)) := jstep (P x)
    have v530 : Covers (M (Q x)) (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (Q x)) (R (P x)) aa0 aa1 v26 v520 v469 rp0 rp1 v521
    have v531 : (f (T (H y))) (R (P x)) = 0 := Covers.forward v530 (f (T (H y))) mb0
    have v532 : v₀ (P x) = 0 := Edit.scalar00 v529 (f (T (H y))) v531 obsdj0 v526
    by_cases ctttv : (T (T (T y))) = 0
    · have v46 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
      have v99 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (dark q))
      have v147 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
      have v167 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
      have v169 : v (J x) ≠ 0 := Edit.scalar01 v147 (f (H (H y))) v167 obsju0
      have v456 : Edit (T (W' y)) (S (W' y)) e₀ (β (W' y)) := sstep (W' y)
      have v458 : (k (T (W' y))) x = 0 := (bil (T (W' y)) x).mpr (Or.inl (quietT (W' y)))
      have v459 : (k (S (W' y))) (R (J x)) = 0 := (bil (S (W' y)) (R (J x))).mpr (Or.inr v106)
      have v460 : (k (S (W' y))) (Q (J x)) = 0 := (bil (S (W' y)) (Q (J x))).mpr (Or.inr v144)
      have v462 : (k (S (W' y))) ≠ 0 := rowNonzero (k (S (W' y))) (W (Z x)) obs2w2
      have v463 : RowIncl (k (S (W' y))) (k y) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k y) v219 rc1 qc1 v459 v460 v160 v145 v462
      have v464 : (k (S (W' y))) x ≠ 0 := RowIncl.back v463 x obs2
      have v465 : (k e₀) x ≠ 0 := Edit.offset0 v456 (atState k x) v458 v464
      have v467 : (f (T (T (T y)))) (R (R x)) = 0 := zeroVec (T (T (T y))) (atState f (R (R x))) ctttv
      have v468 : (g (T (T (T y)))) (M (Q x)) = 0 := zeroVec (T (T (T y))) (atState g (M (Q x))) ctttv
      have v471 : (k (T y)) x = 0 := (bil (T y) x).mpr (Or.inl (quietT y))
      have v473 : (g (T d)) (M (Q x)) ≠ 0 := Edit.offset0 v16 (atState g (M (Q x))) v469 mb1
      have v474 : ((atState g (M (Q x))).comp T) ≠ 0 := rowNonzero ((atState g (M (Q x))).comp T) d v473
      have v475 : RowIncl ((atState g (M (Q x))).comp T) (atState k x) := rowLine (T (T y)) (T y) ((atState f (R (R x))).comp T) ((atState g (M (Q x))).comp T) (atState k x) v306 v467 aa0 v468 v469 v99 v471 v474
      have v476 : Edit (T y) (S y) e₀ (β y) := sstep y
      have v477 : Edit (T (T y)) (T (S y)) (T e₀) (β y) := Edit.map v476 T
      have v479 : Edit (M (Q x)) (W (Q x)) a₂ (v₂ (Q x)) := wbase (Q x)
      have v480 : Edit (P (J x)) (Z (J x)) a₂ (b₂ (J x)) := zstep (J x)
      have v481 : (k (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (k (H (S y))) noJ
      have v483 : b₂ (J x) ≠ 0 := Edit.scalar01 v480 (k (H (S y))) v481 obsj22
      have v484 : (g (T (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (T (S y))) noJ
      have v485 : Edit (Z (R x)) (Z (J x)) (Z u) (v₀ x) := Edit.map v101 Z
      have v486 : Edit (T (S y)) (H (S y)) d (r (S y)) := toggle (S y)
      have v487 : Edit (T (H (S y))) (H (H (S y))) d (r (H (S y))) := toggle (H (S y))
      have v489 : (k (T (H (S y)))) (Z (M (J x))) = 0 := (bil (T (H (S y))) (Z (M (J x)))).mpr (Or.inl (shiftE (S y) zg))
      have v491 : r (H (S y)) ≠ 0 := Edit.scalar01 v487 (atState k (Z (M (J x)))) v489 zmc2
      have v493 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) (g (T (H y))) v492
      have v494 : Covers (P (Q x)) (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (Q x)) (P (R x)) aa0 aa1 v26 pb0 pb1 pa0 pa1 v493
      have v495 : Covers (Z (M (Q x))) (Z (P (Q x))) := Covers.map v41 Z
      have v497 : (g (T (H (S y)))) (Z (P (Q x))) = 0 := Covers.forward v495 (g (T (H (S y)))) zmb1
      have v498 : ((g (T (H (S y)))).comp Z) (P (R x)) = 0 := Covers.forward v494 ((g (T (H (S y)))).comp Z) v497
      have v500 : ((g (T (H (S y)))).comp Z) u = 0 := Edit.zeroOffset v60 ((g (T (H (S y)))).comp Z) (fun e => gN (rowA.mp e)) v498 zma1
      have v501 : Edit (Z (P (J x))) (Z (M (J x))) (Z u) (v (J x)) := Edit.map v147 Z
      have v502 : ((g (T (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (W' y))).comp Z) noJ
      have v503 : ((g (H (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (W' y))).comp Z) noJ
      have v504 : (g d) (Z (P (J x))) = 0 := Edit.zeroOffset v46 (atState g (Z (P (J x)))) re v502 v503
      have v505 : ((g (T (H (S y)))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (S y)))).comp Z) noJ
      have v506 : (g (H (H (S y)))) (Z (P (J x))) = 0 := Edit.right0 v487 (atState g (Z (P (J x)))) v504 v505
      have v508 : (g (H (H (S y)))) (Z u) = 0 := Edit.zeroOffset v501 (g (H (H (S y)))) v169 v506 obsju21
      have v509 : (g d) (Z u) = 0 := Edit.zeroOffset v487 (atState g (Z u)) v491 v500 v508
      have v513 : (f (T (H y))) (P (Q x)) = 0 := Covers.forward v41 (f (T (H y))) mb0
      have v514 : (f (T d)) (P (Q x)) = 0 := Edit.zeroOffset v16 (atState f (P (Q x))) ry pb0 v513
      have v515 : RowIncl (atState k (M x)) (atState f (P (Q x))) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f (P (Q x))) v306 gs v362 (dark q) (ktw q) pb0 v514 v449
      have v516 : (f (T y)) (P (Q x)) = 0 := RowIncl.forward v515 (T y) (quietT y)
      have v534 : Covers (Q x) (P x) := vecLine (P (Q x)) v₀ (f (T y)) (Q x) (P x) v512 v516 v518 v527 b0 v532 p0 v369
      have v535 : (P x) = 0 := Covers.only v534 (g (T y)) b1 p1
      have v536 : ((g (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((g (H (S y))).comp Z) v535
      have v538 : ((g (H (S y))).comp Z) u = 0 := Edit.zeroOffset v164 ((g (H (S y))).comp Z) qshift v536 obsu21
      have v539 : (g (T (S y))) (Z u) = 0 := Edit.left0 v486 (atState g (Z u)) v509 v538
      have v541 : (g (T (S y))) (Z (J x)) = 0 := Edit.right0 v485 (g (T (S y))) v539 obs021
      have v542 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v480 (g (T (S y))) v483 v484 v541
      have v543 : Edit (Z (Q x)) (W (Q x)) u₂ (v (Q x)) := wmark (Q x)
      have v544 : Covers (Z (Q x)) (W (Q x)) := Edit.eqForward v543 (rowB.mpr fN)
      have v546 : (g (T (S y))) (W (Q x)) = 0 := Covers.forward v544 (g (T (S y))) ze1
      have v547 : (g (T (S y))) (M (Q x)) = 0 := Edit.left0 v479 (g (T (S y))) v542 v546
      have v548 : (g (T e₀)) (M (Q x)) = 0 := Edit.zeroOffset v477 (atState g (M (Q x))) by' v469 v547
      have v549 : (k e₀) x = 0 := RowIncl.forward v475 e₀ v548
      exact (v465 v549)
    have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
    have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
    have v83 : (f (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v42 (f (T (H (T y)))) rmb0
    have v96 : (k (T (H y))) x = 0 := (bil (T (H y)) x).mpr (Or.inl (kh q))
    have v97 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
    have v102 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v101 R
    have v157 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v105
    have v158 : (k y) (R (M x)) = 0 := (bil y (R (M x))).mpr (Or.inr v157)
    have v162 : (R (M x)) ≠ 0 := vecNonzero (R (M x)) (f (H (T y))) rq0
    have v163 : Covers (R (M x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M x)) (R (J x)) qc1 v145 v77 rq1 v158 rc1 v160 v162
    have v165 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v164 R
    have v173 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
    have v174 : (k y) u₁ ≠ 0 := rankNE (bil y u₁) v173 ku₁
    have v186 : Edit (Q x) (L' x) u₁ (v₁ x) := lstep x
    have v187 : Edit (P (Q x)) (P (L' x)) (P u₁) (v₁ x) := Edit.map v186 P
    have v258 : Covers n (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (P x)) aa0 aa1 v26 fs gs rp0 rp1 nn
    have v291 : v₀ (P (L' x)) = 0 := zeroVec (P (L' x)) v₀ noL
    have v364 : ((g (T (H (T y)))).comp R) (P (R x)) = 0 := Covers.forward v63 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v366 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v60 ((g (T (H (T y)))).comp R) (fun e => gN (rowA.mp e)) v364 rma1
    have v401 : Edit (Q (R x)) (L' (R x)) u₁ (v₁ (R x)) := lstep (R x)
    have v402 : Edit (Q (R x)) (Q (J x)) (Q u) (v₀ x) := Edit.map v101 Q
    have v412 : (k (H y)) (Q (M x)) = 0 := rankR0 (bil (H (T y)) (Q (M x))) obsu12 v105
    have v413 : (k y) (Q (M x)) = 0 := (bil y (Q (M x))).mpr (Or.inr v412)
    have v555 : (f (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v36 (atState f (R (P (Q x)))) rt rpb0 v83
    have v556 : RowIncl (atState k (M x)) (atState f (R (P (Q x)))) := rowLine (T (T (T y))) (T d) (atState g (Q n)) (atState k (M x)) (atState f (R (P (Q x)))) ctttv (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) hideR (ktw q) rpb0 v555 v449
    have v558 : (f (T (H (H y)))) (R (P (Q x))) = 0 := RowIncl.forward v556 (T (H (H y))) (quietT (H (H y)))
    have v559 : Covers (J (M (Q x))) (J (P (Q x))) := Covers.map v41 J
    have v560 : (f (T (H (H y)))) (J (P (Q x))) = 0 := Covers.forward v559 (f (T (H (H y)))) jmb0
    have v561 : (f (T (H (H y)))) u = 0 := Edit.zeroOffset v34 (f (T (H (H y)))) v512 v558 v560
    have v562 : (k (T (H (H y)))) x = 0 := (bil (T (H (H y))) x).mpr (Or.inl (quietT (H (H y))))
    have v563 : (f (T (T (H y)))) (R (P (Q x))) = 0 := RowIncl.forward v556 (T (T (H y))) kth
    have v564 : (f (T (T (H y)))) u = 0 := Edit.zeroOffset v34 (f (T (T (H y)))) v512 v563 jpb0
    have v565 : (k (T (T (H y)))) x = 0 := (bil (T (T (H y))) x).mpr (Or.inl kth)
    have v567 : (T (H (H y))) ≠ 0 := vecNonzero (T (H (H y))) (atState f (J (M (R x)))) jma0
    have v568 : Covers (T (H (H y))) (T (T (H y))) := vecLine (T (H y)) (atState f u) (atState k x) (T (H (H y))) (T (T (H y))) v526 v96 v97 v561 v562 v564 v565 v567
    have v569 : (T (T (H y))) = 0 := Covers.only v568 (atState g (J (P (Q x)))) v510 jpb1
    have v570 : (f (T (T (H y)))) (R x) = 0 := zeroVec (T (T (H y))) (atState f (R x)) v569
    have v571 : (k (T (T (T y)))) (L' (R x)) = 0 := (bil (T (T (T y))) (L' (R x))).mpr (Or.inl hideR)
    have v572 : (k (T d)) (L' (R x)) = 0 := (bil (T d) (L' (R x))).mpr (Or.inl (ktw q))
    have v575 : Covers (M (Q x)) (Q (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (Q x)) (Q (R x)) aa0 aa1 v26 v520 v469 qa0 qa1 v521
    have v576 : (f (T (H y))) (Q (R x)) = 0 := Covers.forward v575 (f (T (H y))) mb0
    have v577 : v₁ (R x) ≠ 0 := Edit.scalar01 v401 (f (T (H y))) v576 la0
    have v578 : Edit (Q (P x)) (Q (M x)) (Q u) (v x) := Edit.map v164 Q
    have v579 : Covers (R (Q x)) (J (Q x)) := Edit.eqForward v519 v527
    have v580 : (f (T (T y))) (J (Q x)) = 0 := Covers.forward v579 (f (T (T y))) rb0
    have v581 : (g (T (T y))) (J (Q x)) = 0 := Covers.forward v579 (g (T (T y))) rb1
    have v585 : (J (Q x)) ≠ 0 := vecNonzero (J (Q x)) (g (T (H y))) jb1
    have v586 : Covers (J (Q x)) (Q (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (J (Q x)) (Q (P x)) aa0 aa1 v26 v580 v581 qp0 qp1 v585
    have v587 : Edit (Q (P x)) (L' (P x)) u₁ (v₁ (P x)) := lstep (P x)
    have v588 : Covers (M (Q x)) (Q (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (Q x)) (Q (P x)) aa0 aa1 v26 v520 v469 qp0 qp1 v521
    have v589 : (f (T (H y))) (Q (P x)) = 0 := Covers.forward v588 (f (T (H y))) mb0
    have v591 : (f (T (H y))) u₁ ≠ 0 := Edit.offset0 v401 (f (T (H y))) v576 la0
    have v592 : v₁ (P x) = 0 := Edit.scalar00 v587 (f (T (H y))) v589 obsdl0 v591
    have v593 : Covers (L' (P x)) (Q (P x)) := Edit.eqBack v587 v592
    have v595 : (g (T (H y))) (Q (P x)) = 0 := Covers.forward v593 (g (T (H y))) obsdl1
    have v596 : (Q (P x)) = 0 := Covers.only v586 (g (T (H y))) jb1 v595
    have v597 : (k y) (Q (P x)) = 0 := zeroVec (Q (P x)) (k y) v596
    have v598 : (k y) (Q u) = 0 := Edit.zeroOffset v578 (k y) qshift v597 v413
    have v599 : (k y) (Q (R x)) = 0 := Edit.left0 v402 (k y) v598 v145
    have v600 : (k y) (L' (R x)) ≠ 0 := Edit.rightHit v401 (k y) v577 v174 v599
    have v601 : (atState k (L' (R x))) ≠ 0 := rowNonzero (atState k (L' (R x))) y v600
    have v602 : RowIncl (atState k (L' (R x))) (atState g (R n)) := rowLine (T (T (T y))) (T d) (atState g (Q n)) (atState k (L' (R x))) (atState g (R n)) ctttv (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v571 v572 (old ((g (T (T (T y)))).comp R) rpa1 rpb1) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v601
    have v604 : (g (T (H y))) (R n) = 0 := RowIncl.forward v602 (T (H y)) la2
    have v605 : (g (T (H y))) (R (Q x)) ≠ 0 := Covers.back v579 (g (T (H y))) jb1
    have v608 : RowIncl (atState k (M x)) (atState f (R n)) := rowLine (T (T (T y))) (T d) (atState g (Q n)) (atState k (M x)) (atState f (R n)) ctttv (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) hideR (ktw q) (old ((f (T (T (T y)))).comp R) rpa0 rpb0) (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mpr fN) v449
    have v609 : (f (T (H (H y)))) (R n) = 0 := RowIncl.forward v608 (T (H (H y))) (quietT (H (H y)))
    have v610 : Covers n (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (Q x)) aa0 aa1 v26 fs gs rb0 rb1 nn
    have v611 : (f (T d)) n = 0 := Edit.zeroOffset v16 (atState f n) ry fs fN
    have v612 : RowIncl (atState k (M x)) (atState f n) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f n) v306 gs v362 (dark q) (ktw q) fs v611 v449
    have v613 : (f (T (H (H y)))) n = 0 := RowIncl.forward v612 (T (H (H y))) (quietT (H (H y)))
    have v614 : (f (T (H (H y)))) (R (Q x)) = 0 := Covers.forward v610 (f (T (H (H y)))) v613
    have v615 : (f (T y)) (R n) = 0 := RowIncl.forward v608 (T y) (quietT y)
    have v616 : (f (T y)) n = 0 := RowIncl.forward v612 (T y) (quietT y)
    have v617 : (f (T y)) (R (Q x)) = 0 := Covers.forward v610 (f (T y)) v616
    have v618 : Edit (R (J x)) (J (J x)) u (v₀ (J x)) := jstep (J x)
    have v619 : (g (T (H y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T (H y))) noL
    have v620 : v₁ x ≠ 0 := Edit.scalar10 v187 (g (T (H y))) v492 v619
    have v621 : (f (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (T y))) noL
    have v622 : (f (T (T y))) (P u₁) = 0 := Edit.zeroOffset v187 (f (T (T y))) v620 pb0 v621
    have v623 : (g (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T (T y))) noL
    have v624 : (g (T (T y))) (P u₁) = 0 := Edit.zeroOffset v187 (g (T (T y))) v620 pb1 v623
    have v625 : Covers n (P u₁) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P u₁) aa0 aa1 v26 fs gs v622 v624 nn
    have v626 : v₀ (P u₁) ≠ 0 := Edit.offset1 v187 v₀ v512 v291
    have v627 : v₀ n ≠ 0 := Covers.back v625 v₀ v626
    have v628 : (f (T (H (H y)))) (J (Q x)) = 0 := Covers.forward v579 (f (T (H (H y)))) v614
    have v631 : (f (T (H (T y)))) n = 0 := RowIncl.forward v612 (T (H (T y))) (quietT (H (T y)))
    have v632 : (f (T (H (T y)))) (R (Q x)) = 0 := Covers.forward v610 (f (T (H (T y)))) v631
    have v634 : ((f (T (H (H y)))).comp J) ≠ 0 := rowNonzero ((f (T (H (H y)))).comp J) (M (R x)) jma0
    have v635 : RowIncl ((f (T (H (H y)))).comp J) ((f (T (H (T y)))).comp R) := rowLine (Q x) n v₀ ((f (T (H (H y)))).comp J) ((f (T (H (T y)))).comp R) v369 v527 v627 v628 ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mpr fN) v632 ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mpr fN) v634
    have v636 : Covers (R (J x)) (R (M x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (J x)) (R (M x)) qc1 v145 v77 rc1 v160 rq1 v158 v219
    have v637 : ((f (T (H (T y)))).comp R) (P (R x)) = 0 := Covers.forward v63 ((f (T (H (T y)))).comp R) ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mpr fN)
    have v638 : ((f (T (H (T y)))).comp R) u ≠ 0 := Edit.offset0 v60 ((f (T (H (T y)))).comp R) v637 rma0
    have v639 : (f (T (H (T y)))) (R (P x)) = 0 := Covers.forward v258 (f (T (H (T y)))) v631
    have v640 : (f (T (H (T y)))) (R (M x)) ≠ 0 := Edit.rightHit v165 (f (T (H (T y)))) qshift v638 v639
    have v641 : (f (T (H (T y)))) (R (J x)) ≠ 0 := Covers.back v636 (f (T (H (T y)))) v640
    have v642 : ((f (T (H (H y)))).comp J) (J x) ≠ 0 := RowIncl.back v635 (J x) v641
    have v643 : (f (T (H (H y)))) (R (J x)) ≠ 0 := Edit.left1 v618 (f (T (H (H y)))) v561 v642
    have v644 : ((f (T (H (H y)))).comp R) ≠ 0 := rowNonzero ((f (T (H (H y)))).comp R) (J x) v643
    have v645 : RowIncl ((f (T (H (H y)))).comp R) ((f (T y)).comp R) := rowLine n (Q x) ((g (T (H y))).comp R) ((f (T (H (H y)))).comp R) ((f (T y)).comp R) nn v604 v605 v609 v614 v615 v617 v644
    have v646 : ((f (T (H (H y)))).comp R) x ≠ 0 := RowIncl.back v645 x a0
    have v647 : (f (T d)) (R x) ≠ 0 := Edit.offset0 v244 (atState f (R x)) v570 v646
    have v648 : RowIncl (f (T y)) ((f (T (H (H y)))).comp J) := rowLine (Q x) n v₀ (f (T y)) ((f (T (H (H y)))).comp J) v369 v527 v627 b0 v616 v628 ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mpr fN) v518
    have v649 : ((f (T (H (H y)))).comp J) (P (R x)) = 0 := Covers.forward v63 ((f (T (H (H y)))).comp J) ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mpr fN)
    have v650 : ((f (T (H (H y)))).comp J) u ≠ 0 := Edit.offset0 v60 ((f (T (H (H y)))).comp J) v649 jma0
    have v651 : (f (T y)) u ≠ 0 := RowIncl.back v648 u v650
    have v652 : (f (T (H (H y)))) ≠ 0 := rowNonzero (f (T (H (H y)))) (J (M (R x))) jma0
    have v655 : RowIncl (atState k (M x)) (atState f (Q n)) := rowLine (T (T (T y))) (T d) (atState g (Q n)) (atState k (M x)) (atState f (Q n)) ctttv (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) hideR (ktw q) (old ((f (T (T (T y)))).comp Q) qpa0 qpb0) ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v449
    have v656 : (f (T y)) (Q n) = 0 := RowIncl.forward v655 (T y) (quietT y)
    have v657 : (f (T (H (H y)))) (Q n) = 0 := RowIncl.forward v655 (T (H (H y))) (quietT (H (H y)))
    have v658 : (R (Q x)) ≠ 0 := vecNonzero (R (Q x)) (g (T (H y))) v605
    have v659 : Covers (R (Q x)) (Q n) := vecLine u (f (T y)) (f (T (H (H y)))) (R (Q x)) (Q n) v651 v561 v652 v617 v614 v656 v657 v658
    have v660 : (g (T (T y))) (Q n) = 0 := Covers.forward v659 (g (T (T y))) rb1
    have v661 : (T d) ≠ 0 := vecNonzero (T d) (atState g (Q n)) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
    have v662 : (f (T d)) (J (P (Q x))) = 0 := Edit.zeroOffset v244 (atState f (J (P (Q x)))) rw' jpb0 v560
    have v663 : (f (T d)) u = 0 := Edit.zeroOffset v34 (f (T d)) v512 v555 v662
    have v664 : Covers (J (P x)) (R (P x)) := Edit.eqBack v529 v532
    have v666 : (g (T (H y))) (R (P x)) = 0 := Covers.forward v664 (g (T (H y))) obsdj1
    have v667 : (g (T d)) (R (P x)) = 0 := Edit.zeroOffset v16 (atState g (R (P x))) ry rp1 v666
    have v668 : RowIncl (atState k (M x)) (atState g (R (P x))) := rowLine (T d) (T (H y)) (atState f u) (atState k (M x)) (atState g (R (P x))) v661 v663 v526 (ktw q) (kh q) v667 v666 v449
    have v669 : (g (T (H (T y)))) (R (P x)) = 0 := RowIncl.forward v668 (T (H (T y))) (quietT (H (T y)))
    have v670 : (g (T (H (T y)))) (R (M x)) = 0 := Edit.right0 v165 (g (T (H (T y)))) v366 v669
    have v671 : (g (T (H (T y)))) (R (J x)) = 0 := Covers.forward v163 (g (T (H (T y)))) v670
    have v672 : (g (T (H (T y)))) (R (R x)) = 0 := Edit.left0 v102 (g (T (H (T y)))) v366 v671
    have v673 : Covers (Q (P (Q x))) (Q (M (Q x))) := Covers.map v50 Q
    have v675 : (f (T (T (T y)))) (Q (M (Q x))) = 0 := Covers.forward v673 (f (T (T (T y)))) qpb0
    have v676 : (f (T d)) (Q (M (Q x))) = 0 := Edit.zeroOffset v36 (atState f (Q (M (Q x)))) rt v675 qmb0
    have v677 : RowIncl (atState k (M x)) (atState f (Q (M (Q x)))) := rowLine (T (T (T y))) (T d) (atState g (Q n)) (atState k (M x)) (atState f (Q (M (Q x)))) ctttv (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) hideR (ktw q) v675 v676 v449
    have v678 : (f (T y)) (Q (M (Q x))) = 0 := RowIncl.forward v677 (T y) (quietT y)
    have v679 : (f (T (H (H y)))) (Q (M (Q x))) = 0 := RowIncl.forward v677 (T (H (H y))) (quietT (H (H y)))
    have v680 : Covers (R (Q x)) (Q (M (Q x))) := vecLine u (f (T y)) (f (T (H (H y)))) (R (Q x)) (Q (M (Q x))) v651 v561 v652 v617 v614 v678 v679 v658
    have v681 : (g (T (H (T y)))) (R (Q x)) ≠ 0 := Covers.back v680 (g (T (H (T y)))) qmb1
    have v682 : ((g (T (H (T y)))).comp R) ≠ 0 := rowNonzero ((g (T (H (T y)))).comp R) (Q x) v681
    have v683 : RowIncl ((g (T (H (T y)))).comp R) ((g (T (T y))).comp Q) := rowLine n (R x) (f (T y)) ((g (T (H (T y)))).comp R) ((g (T (T y))).comp Q) nn v616 a0 (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1) v672 v660 qa1 v682
    have v684 : ((g (T (T y))).comp Q) u = 0 := RowIncl.forward v683 u v366
    have v685 : ((g (T (T y))).comp Q) ≠ 0 := rowNonzero ((g (T (T y))).comp Q) (Q x) bb1
    have v686 : RowIncl ((g (T (T y))).comp Q) (f (T d)) := rowLine n u (f (T (H y))) ((g (T (T y))).comp Q) (f (T d)) nn fN v526 v660 v684 v611 v663 v685
    have v687 : (f (T d)) (R x) = 0 := RowIncl.forward v686 (R x) qa1
    exact (v647 v687)
  by_cases gN : g h n = 0
  · have v15 : Edit (T y) (H y) d (r y) := toggle y
    have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
    have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
    have v32 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v26 fs gs pb0 pb1 nn
    have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
    have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
    have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v46 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
    have v47 : Edit (T (T (W' y))) (T (H (W' y))) (T d) (r (W' y)) := Edit.map v46 T
    have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
    have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
    have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
    have v97 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
    have v101 : Edit (R x) (J x) u (v₀ x) := jstep x
    have v102 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v101 R
    have v105 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v35 (atState k (M x)) rt act (dark q)
    have v106 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v105
    have v109 : Edit (Q (P (R x))) (L' (P (R x))) u₁ (v₁ (P (R x))) := lstep (P (R x))
    have v112 : Covers (M (R x)) (P (R x)) := Edit.eqBack v60 (rowA.mpr gN)
    have v113 : Covers (Q (M (R x))) (Q (P (R x))) := Covers.map v112 Q
    have v115 : (f (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v113 (f (T (H (T y)))) qma0
    have v116 : (f (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v36 (atState f (Q (P (R x)))) rt qpa0 v115
    have v119 : Covers (P (R x)) (M (R x)) := Edit.eqForward v60 (rowA.mpr gN)
    have v120 : Covers (L' (P (R x))) (L' (M (R x))) := Covers.map v119 L'
    have v131 : (g (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v113 (g (T (H (T y)))) qma1
    have v144 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v105
    have v145 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v144)
    have v157 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v105
    have v158 : (k y) (R (M x)) = 0 := (bil y (R (M x))).mpr (Or.inr v157)
    have v160 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v106)
    have v162 : (R (M x)) ≠ 0 := vecNonzero (R (M x)) (f (H (T y))) rq0
    have v163 : Covers (R (M x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M x)) (R (J x)) qc1 v145 v77 rq1 v158 rc1 v160 v162
    have v164 : Edit (P x) (M x) u (v x) := step x
    have v165 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v164 R
    have v201 : ((g (T (H (T y)))).comp R) (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v202 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v40 ((g (T (H (T y)))).comp R) (fun e => fN (rowB.mp e)) v201 rmb1
    have v243 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
    have v244 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v243 T
    have v258 : Covers n (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (P x)) aa0 aa1 v26 fs gs rp0 rp1 nn
    have v261 : (g (T d)) n = 0 := Edit.zeroOffset v16 (atState g n) ry gs gN
    have v306 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
    have v401 : Edit (Q (R x)) (L' (R x)) u₁ (v₁ (R x)) := lstep (R x)
    have v449 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
    have v486 : Edit (T (S y)) (H (S y)) d (r (S y)) := toggle (S y)
    have v689 : (R x) ≠ 0 := vecNonzero (R x) (f (T y)) a0
    have v690 : Edit (Z (P (R x))) (W (P (R x))) u₂ (v (P (R x))) := wmark (P (R x))
    have v691 : Edit (T (T (S y))) (T (H (S y))) (T d) (r (S y)) := Edit.map v486 T
    have v693 : (k (T (S y))) (Z (J x)) = 0 := (bil (T (S y)) (Z (J x))).mpr (Or.inl (quietT (S y)))
    have v694 : r (S y) ≠ 0 := Edit.scalar01 v486 (atState k (Z (J x))) v693 obsj22
    have v696 : Covers (Z (M (R x))) (Z (P (R x))) := Covers.map v112 Z
    have v698 : (f (T (H (S y)))) (Z (P (R x))) = 0 := Covers.forward v696 (f (T (H (S y)))) zma0
    have v699 : (f (T d)) (Z (P (R x))) = 0 := Edit.zeroOffset v691 (atState f (Z (P (R x)))) v694 zpa0 v698
    have v701 : Covers (W (P (R x))) (W (M (R x))) := Covers.map v119 W
    have v702 : (f (T (H (W' y)))) (W (P (R x))) ≠ 0 := Covers.back v701 (f (T (H (W' y)))) wma0
    have v703 : (f (T d)) (W (P (R x))) ≠ 0 := Edit.offset0 v47 (atState f (W (P (R x)))) wpa0 v702
    have v704 : v (P (R x)) ≠ 0 := Edit.scalar01 v690 (f (T d)) v699 v703
    have v705 : v n ≠ 0 := Covers.back v63 v v704
    have v711 : (f (T d)) n ≠ 0 := Edit.offset0 v16 (atState f n) fs fN
    have v712 : RowIncl (atState k (M x)) (atState g n) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g n) v306 fs v711 (dark q) (ktw q) gs v261 v449
    have v713 : (g (T y)) n = 0 := RowIncl.forward v712 (T y) (quietT y)
    have v714 : Covers n (Q (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (Q (R x)) aa0 aa1 v26 fs gs qa0 qa1 nn
    have v715 : (g (T (H (T y)))) n = 0 := RowIncl.forward v712 (T (H (T y))) (quietT (H (T y)))
    have v716 : (g (T (H (T y)))) (Q (R x)) = 0 := Covers.forward v714 (g (T (H (T y)))) v715
    have v718 : (g (T (H (T y)))) (R (P x)) = 0 := Covers.forward v258 (g (T (H (T y)))) v715
    have v719 : (g (T (H (T y)))) (R (M x)) = 0 := Edit.right0 v165 (g (T (H (T y)))) v202 v718
    have v720 : (g (T (H (T y)))) (R (J x)) = 0 := Covers.forward v163 (g (T (H (T y)))) v719
    have v721 : (g (T (H (T y)))) (R (R x)) = 0 := Edit.left0 v102 (g (T (H (T y)))) v202 v720
    have v722 : ((g (T (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (T (H (T y)))).comp Q) (M (Q x)) qmb1
    have v723 : RowIncl ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) := rowLine (R x) n v ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) v689 (rowA.mpr gN) v705 v716 ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN) v721 (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1) v722
    have v724 : ((g (T (H (T y)))).comp R) = 0 := RowIncl.only v723 (M (Q x)) qmb1 rmb1
    have v725 : ((g (T (H (T y)))).comp R) x = 0 := zeroRow ((g (T (H (T y)))).comp R) x v724
    have v727 : (g (T (H (T y)))) ≠ 0 := rowNonzero (g (T (H (T y)))) (Q (M (Q x))) qmb1
    have v728 : RowIncl (g (T (H (T y)))) (g (T y)) := rowLine (R x) n v (g (T (H (T y)))) (g (T y)) v689 (rowA.mpr gN) v705 v725 v715 a1 v713 v727
    have v729 : (g (T y)) (R (R x)) = 0 := RowIncl.forward v728 (R (R x)) v721
    have v730 : (g (T y)) ≠ 0 := rowNonzero (g (T y)) (Q x) b1
    have v731 : RowIncl (g (T y)) (g (T (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T y)) (g (T (T y))) nn fs aa0 v713 v729 gs aa1 v730
    have v739 : RowIncl (g (T (H (T y)))) (g (T (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g (T (T y))) nn fs aa0 v715 v721 gs aa1 v727
    have v746 : (f (T (H (H y)))) (L' (P (R x))) ≠ 0 := Covers.back v120 (f (T (H (H y)))) lma0
    have v747 : (f (T d)) (L' (P (R x))) ≠ 0 := Edit.offset0 v244 (atState f (L' (P (R x)))) lpa0 v746
    have v748 : v₁ (P (R x)) ≠ 0 := Edit.scalar01 v109 (f (T d)) v116 v747
    have v749 : (g (T (T y))) (Q (P (R x))) = 0 := RowIncl.forward v739 (Q (P (R x))) v131
    have v751 : (g (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v36 (atState g (Q (P (R x)))) rt qpa1 v131
    have v752 : RowIncl (atState k (M x)) (atState g (Q (P (R x)))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (Q (P (R x)))) v306 fs v711 (dark q) (ktw q) v749 v751 v449
    have v754 : Covers (L' (M (R x))) (L' (P (R x))) := Covers.map v112 L'
    have v755 : (g (T (H (H y)))) (L' (P (R x))) = 0 := Covers.forward v754 (g (T (H (H y)))) lma1
    have v758 : (g (T d)) (L' (P (R x))) = 0 := Edit.zeroOffset v244 (atState g (L' (P (R x)))) rw' lpa1 v755
    have v759 : (g (T d)) u₁ = 0 := Edit.zeroOffset v109 (g (T d)) v748 v751 v758
    have v760 : (g (T d)) (Q (R x)) = 0 := Covers.forward v714 (g (T d)) v261
    have v761 : (g (T d)) (L' (R x)) = 0 := Edit.right0 v401 (g (T d)) v759 v760
    have v762 : (g (T (T y))) (L' (R x)) = 0 := Edit.left0 v16 (atState g (L' (R x))) v761 obs0l1
    have v763 : RowIncl (atState k (M x)) (atState g (L' (R x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (L' (R x))) v306 fs v711 (dark q) (ktw q) v762 v761 v449
    have v764 : (g (T (H (H y)))) (L' (R x)) = 0 := RowIncl.forward v763 (T (H (H y))) (quietT (H (H y)))
    have v778 : (g (T (H (S y)))) (Z (P (R x))) = 0 := Covers.forward v696 (g (T (H (S y)))) zma1
    have v779 : (g (T d)) (Z (P (R x))) = 0 := Edit.zeroOffset v691 (atState g (Z (P (R x)))) v694 zpa1 v778
    have v781 : Covers (W (M (R x))) (W (P (R x))) := Covers.map v112 W
    have v783 : (g (T (H (W' y)))) (W (P (R x))) = 0 := Covers.forward v781 (g (T (H (W' y)))) wma1
    have v784 : (g (T d)) (W (P (R x))) = 0 := Edit.zeroOffset v47 (atState g (W (P (R x)))) re wpa1 v783
    have v785 : (g (T d)) u₂ = 0 := Edit.zeroOffset v690 (g (T d)) v704 v779 v784
    have v788 : Edit (P (R x)) (Z (R x)) a₂ (b₂ (R x)) := zstep (R x)
    have v789 : (f (T (H y))) (P (R x)) ≠ 0 := Covers.back v119 (f (T (H y))) ma0
    have v790 : (P (R x)) ≠ 0 := vecNonzero (P (R x)) (f (T (H y))) v789
    have v803 : (g (T (H y))) (P (R x)) = 0 := Covers.forward v112 (g (T (H y))) ma1
    have v804 : (g (T d)) (P (R x)) = 0 := Edit.zeroOffset v16 (atState g (P (R x))) ry pa1 v803
    have v805 : RowIncl (atState k (M x)) (atState g (P (R x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (P (R x))) v306 fs v711 (dark q) (ktw q) pa1 v804 v449
    have v806 : (g (T y)) (P (R x)) = 0 := RowIncl.forward v805 (T y) (quietT y)
    have v808 : (g (T (W' y))) n = 0 := RowIncl.forward v712 (T (W' y)) (quietT (W' y))
    have v810 : (g (T (W' y))) ≠ 0 := rowNonzero (g (T (W' y))) (W (Q x)) we1
    have v812 : Edit (Z (R x)) (W (R x)) u₂ (v (R x)) := wmark (R x)
    have v813 : Covers (W (R x)) (Z (R x)) := Edit.eqBack v812 (rowA.mpr gN)
    have v815 : (g (T (W' y))) (Z (R x)) = 0 := Covers.forward v813 (g (T (W' y))) obs0w1
    by_cases chttv : (T (T (H y))) = 0
    · have v96 : (k (T (H y))) x = 0 := (bil (T (H y)) x).mpr (Or.inl (kh q))
      have v338 : Edit (Q (Q x)) (L' (Q x)) u₁ (v₁ (Q x)) := lstep (Q x)
      have v471 : (k (T y)) x = 0 := (bil (T y) x).mpr (Or.inl (quietT y))
      have v543 : Edit (Z (Q x)) (W (Q x)) u₂ (v (Q x)) := wmark (Q x)
      have v707 : (T (H y)) ≠ 0 := vecNonzero (T (H y)) (atState f (J (R x))) obs0j0
      have v709 : (f (T (T (H y)))) (R (R x)) = 0 := zeroVec (T (T (H y))) (atState f (R (R x))) chttv
      have v710 : (g (T (T (H y)))) (R x) = 0 := zeroVec (T (T (H y))) (atState g (R x)) chttv
      have v732 : (g (T (T y))) (R x) = 0 := RowIncl.forward v731 (R x) a1
      have v733 : RowIncl (atState k x) ((atState g (R x)).comp T) := rowLine (T (H y)) (T y) ((atState f (R (R x))).comp T) (atState k x) ((atState g (R x)).comp T) v707 v709 aa0 v96 v471 v710 v732 v97
      have v734 : ((atState g (R x)).comp T) = 0 := RowIncl.only v733 y obs2 a1
      have v735 : ((atState g (R x)).comp T) d = 0 := zeroRow ((atState g (R x)).comp T) d v734
      have v736 : (g (T (T (H y)))) (Q x) = 0 := zeroVec (T (T (H y))) (atState g (Q x)) chttv
      have v737 : (g (T (H (H y)))) n = 0 := RowIncl.forward v712 (T (H (H y))) (quietT (H (H y)))
      have v738 : (g (T (H (H y)))) (Q (R x)) = 0 := Covers.forward v714 (g (T (H (H y)))) v737
      have v740 : (g (T (T y))) (Q n) = 0 := RowIncl.forward v739 (Q n) ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN)
      have v742 : RowIncl (atState k (M x)) (atState g (Q n)) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (Q n)) v306 fs v711 (dark q) (ktw q) v740 (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mpr gN) v449
      have v743 : (g (T (H (H y)))) (Q n) = 0 := RowIncl.forward v742 (T (H (H y))) (quietT (H (H y)))
      have v744 : (g (T y)) (Q (R x)) = 0 := Covers.forward v714 (g (T y)) v713
      have v745 : (g (T y)) (Q n) = 0 := RowIncl.forward v742 (T y) (quietT y)
      have v753 : (g (T (H (H y)))) (Q (P (R x))) = 0 := RowIncl.forward v752 (T (H (H y))) (quietT (H (H y)))
      have v756 : (g (T (H (H y)))) u₁ = 0 := Edit.zeroOffset v109 (g (T (H (H y)))) v748 v753 v755
      have v767 : ((g (T (H (H y)))).comp L') ≠ 0 := rowNonzero ((g (T (H (H y)))).comp L') (M (Q x)) lmb1
      have v768 : RowIncl ((g (T (H (H y)))).comp L') (g (T y)) := rowLine (R x) n v ((g (T (H (H y)))).comp L') (g (T y)) v689 (rowA.mpr gN) v705 v764 ((axisB ((g (T (H (H y)))).comp L') lma1 lmb1).mpr gN) a1 v713 v767
      have v769 : ((g (T (H (H y)))).comp L') (Q x) ≠ 0 := RowIncl.back v768 (Q x) b1
      have v770 : (g (T (H (H y)))) (Q (Q x)) ≠ 0 := Edit.left1 v338 (g (T (H (H y)))) v756 v769
      have v771 : ((g (T (H (H y)))).comp Q) ≠ 0 := rowNonzero ((g (T (H (H y)))).comp Q) (Q x) v770
      have v772 : RowIncl ((g (T (H (H y)))).comp Q) ((g (T y)).comp Q) := rowLine (R x) n v ((g (T (H (H y)))).comp Q) ((g (T y)).comp Q) v689 (rowA.mpr gN) v705 v738 v743 v744 v745 v771
      have v773 : ((g (T (H (H y)))).comp Q) x ≠ 0 := RowIncl.back v772 x b1
      have v774 : (g (T d)) (Q x) ≠ 0 := Edit.offset0 v244 (atState g (Q x)) v736 v773
      have v775 : (g (T d)) ≠ 0 := rowNonzero (g (T d)) (Q x) v774
      have v776 : RowIncl (g (T d)) (g (T y)) := rowLine (R x) n v (g (T d)) (g (T y)) v689 (rowA.mpr gN) v705 v735 v261 a1 v713 v775
      have v786 : (g (T y)) u₂ = 0 := RowIncl.forward v776 u₂ v785
      have v787 : Edit (P (Q x)) (Z (Q x)) a₂ (b₂ (Q x)) := zstep (Q x)
      have v791 : Covers (P (R x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (R x)) n aa0 aa1 v26 pa0 pa1 fs gs v790
      have v792 : (f (T (T (H y)))) n = 0 := zeroVec (T (T (H y))) (atState f n) chttv
      have v793 : (k (T (H y))) (Z x) = 0 := (bil (T (H y)) (Z x)).mpr (Or.inl (kh q))
      have v794 : (k (T y)) (Z x) = 0 := (bil (T y) (Z x)).mpr (Or.inl (quietT y))
      have v795 : ((atState f n).comp T) ≠ 0 := rowNonzero ((atState f n).comp T) d v711
      have v796 : RowIncl ((atState f n).comp T) (atState k (Z x)) := rowLine (T (H y)) (T y) ((atState f (R (R x))).comp T) ((atState f n).comp T) (atState k (Z x)) v707 v709 aa0 v792 fs v793 v794 v795
      have v798 : ((atState f n).comp T) (S y) ≠ 0 := RowIncl.back v796 (S y) gp2
      have v799 : (f (T (S y))) (P (R x)) ≠ 0 := Covers.back v791 (f (T (S y))) v798
      have v801 : b₂ (R x) ≠ 0 := Edit.scalar10 v788 (f (T (S y))) v799 zd0
      have v807 : ((atState g (R x)).comp T) (W' y) = 0 := zeroRow ((atState g (R x)).comp T) (W' y) v734
      have v811 : RowIncl (g (T (W' y))) (g (T y)) := rowLine (R x) n v (g (T (W' y))) (g (T y)) v689 (rowA.mpr gN) v705 v807 v808 a1 v713 v810
      have v816 : (g (T y)) (Z (R x)) = 0 := RowIncl.forward v811 (Z (R x)) v815
      have v817 : (g (T y)) a₂ = 0 := Edit.zeroOffset v788 (g (T y)) v801 v806 v816
      have v818 : (g (T y)) (P (Q x)) = 0 := Covers.forward v32 (g (T y)) v713
      have v819 : (g (T y)) (Z (Q x)) = 0 := Edit.right0 v787 (g (T y)) v817 v818
      have v820 : RowIncl (g (T y)) (g (T (W' y))) := rowLine (R x) n v (g (T y)) (g (T (W' y))) v689 (rowA.mpr gN) v705 a1 v713 v807 v808 v730
      have v821 : (g (T y)) (W (Q x)) ≠ 0 := RowIncl.back v820 (W (Q x)) we1
      have v822 : (g (T y)) u₂ ≠ 0 := Edit.offset0 v543 (g (T y)) v819 v821
      exact (v822 v786)
    have v17 : Edit (T (T (T y))) (T (T (H y))) (T (T d)) (r y) := Edit.map v16 T
    have v99 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (dark q))
    have v186 : Edit (Q x) (L' x) u₁ (v₁ x) := lstep x
    have v308 : Edit (R (P (R x))) (J (P (R x))) u (v₀ (P (R x))) := jstep (P (R x))
    have v309 : Covers (R n) (R (P (R x))) := Covers.map v63 R
    have v314 : Covers (J (M (R x))) (J (P (R x))) := Covers.map v112 J
    have v320 : Covers (R (P (R x))) (R (M (R x))) := Covers.map v119 R
    have v321 : (f (T (H (T y)))) (R (P (R x))) ≠ 0 := Covers.back v320 (f (T (H (T y)))) rma0
    have v322 : (R (P (R x))) ≠ 0 := vecNonzero (R (P (R x))) (f (T (H (T y)))) v321
    have v347 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
    have v519 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
    have v529 : Edit (R (P x)) (J (P x)) u (v₀ (P x)) := jstep (P x)
    have v565 : (k (T (T (H y)))) x = 0 := (bil (T (T (H y))) x).mpr (Or.inl kth)
    have v825 : (k (T e₁)) x = 0 := (bil (T e₁) x).mpr (Or.inl (quietT e₁))
    have v826 : Edit (M x) (W x) a₂ (v₂ x) := wbase x
    have v827 : RowIncl (g (T y)) (g (T (H (T y)))) := rowLine (R x) n v (g (T y)) (g (T (H (T y)))) v689 (rowA.mpr gN) v705 a1 v713 v725 v715 v730
    have v828 : RowIncl ((g (T (H (T y)))).comp Q) (g (T y)) := rowLine (R x) n v ((g (T (H (T y)))).comp Q) (g (T y)) v689 (rowA.mpr gN) v705 v716 ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN) a1 v713 v722
    have v829 : ((g (T (H (T y)))).comp Q) (Q x) ≠ 0 := RowIncl.back v828 (Q x) b1
    have v830 : (g (T y)) (Q (Q x)) ≠ 0 := RowIncl.back v827 (Q (Q x)) v829
    have v831 : (g (T (T y))) (R n) = 0 := RowIncl.forward v739 (R n) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v832 : RowIncl (atState k (M x)) (atState g (R n)) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (R n)) v306 fs v711 (dark q) (ktw q) v831 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v449
    have v833 : (g (T y)) (R n) = 0 := RowIncl.forward v832 (T y) (quietT y)
    have v834 : Edit (P (R x)) (P (J x)) (P u) (v₀ x) := Edit.map v101 P
    have v835 : (f (T (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (H y))) noJ
    have v836 : v₀ x ≠ 0 := Edit.scalar10 v834 (f (T (H y))) v789 v835
    have v837 : (f (T (T y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (T y))) noJ
    have v838 : (f (T (T y))) (P u) = 0 := Edit.zeroOffset v834 (f (T (T y))) v836 pa0 v837
    have v839 : (g (T (T y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (T (T y))) noJ
    have v840 : (g (T (T y))) (P u) = 0 := Edit.zeroOffset v834 (g (T (T y))) v836 pa1 v839
    have v841 : (f (T (H y))) (P u) ≠ 0 := Edit.offset1 v834 (f (T (H y))) v789 v835
    have v842 : (P u) ≠ 0 := vecNonzero (P u) (f (T (H y))) v841
    have v843 : Covers (P u) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P u) n aa0 aa1 v26 v838 v840 fs gs v842
    have v844 : Covers (R (P u)) (R n) := Covers.map v843 R
    have v845 : Covers n (P u) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P u) aa0 aa1 v26 fs gs v838 v840 nn
    have v846 : Covers (R n) (R (P u)) := Covers.map v845 R
    have v847 : (f (T (T (T y)))) (R (P u)) = 0 := Covers.forward v846 (f (T (T (T y)))) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
    have v848 : Edit (R (P (R x))) (R (P (J x))) (R (P u)) (v₀ x) := Edit.map v834 R
    have v849 : Covers (R (M (R x))) (R (P (R x))) := Covers.map v112 R
    have v850 : (g (T (H (T y)))) (R (P (R x))) = 0 := Covers.forward v849 (g (T (H (T y)))) rma1
    have v854 : (g (T (H (H y)))) (J (P (R x))) = 0 := Covers.forward v314 (g (T (H (H y)))) jma1
    have v855 : (g (T d)) (J (P (R x))) = 0 := Edit.zeroOffset v244 (atState g (J (P (R x)))) rw' jpa1 v854
    have v856 : RowIncl (atState k (M x)) (atState g (J (P (R x)))) := rowLine (T (T (H y))) (T d) (atState f (J n)) (atState k (M x)) (atState g (J (P (R x)))) chttv (old ((f (T (T (H y)))).comp J) jpa0 jpb0) (fun e => fN (((moveRight w (atState f (J n)) rw' (old ((f (T (T (H y)))).comp J) jpa0 jpb0)).trans (axisR ((f (T (H (H y)))).comp J) jma0 jmb0)).mp e)) kth (ktw q) jpa1 v855 v449
    have v857 : (g (T (H (T y)))) (J (P (R x))) = 0 := RowIncl.forward v856 (T (H (T y))) (quietT (H (T y)))
    have v858 : RowIncl (g (T (H (T y)))) ((g (T (H (H y)))).comp L') := rowLine (R x) n v (g (T (H (T y)))) ((g (T (H (H y)))).comp L') v689 (rowA.mpr gN) v705 v725 v715 v764 ((axisB ((g (T (H (H y)))).comp L') lma1 lmb1).mpr gN) v727
    have v859 : ((g (T (H (H y)))).comp L') (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (H y)))).comp L') ((axisB ((g (T (H (H y)))).comp L') lma1 lmb1).mpr gN)
    have v860 : ((g (T (H (H y)))).comp L') u ≠ 0 := Edit.offset0 v40 ((g (T (H (H y)))).comp L') v859 lmb1
    have v861 : (g (T (H (T y)))) u ≠ 0 := RowIncl.back v858 u v860
    have v862 : v₀ (P (R x)) = 0 := Edit.scalar00 v308 (g (T (H (T y)))) v850 v857 v861
    have v863 : Covers (J (P (R x))) (R (P (R x))) := Edit.eqBack v308 v862
    have v864 : (f (T (T (H y)))) (R (P (R x))) = 0 := Covers.forward v863 (f (T (T (H y)))) jpa0
    have v865 : ((f (T (T (H y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (T (H y)))).comp R) noJ
    have v866 : (f (T (T (H y)))) (R (P u)) = 0 := Edit.zeroOffset v848 (f (T (T (H y)))) v836 v864 v865
    have v867 : (f (T (T d))) (R (P u)) = 0 := Edit.zeroOffset v17 (atState f (R (P u))) ry v847 v866
    have v868 : (f (T (T d))) (R n) = 0 := Covers.forward v844 (f (T (T d))) v867
    have v869 : RowIncl (atState k (M x)) ((atState f (R n)).comp T) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) ((atState f (R n)).comp T) v306 fs v711 (dark q) (ktw q) (old ((f (T (T (T y)))).comp R) rpa0 rpb0) v868 v449
    have v870 : ((atState f (R n)).comp T) (T y) = 0 := RowIncl.forward v869 (T y) (quietT y)
    have v871 : Covers (P (R x)) (R n) := vecLine (Q (Q x)) (g (T y)) (f (T (T y))) (P (R x)) (R n) v830 bb0 v347 v806 pa0 v833 v870 v790
    have v872 : (k (T (T y))) (Z x) = 0 := (bil (T (T y)) (Z x)).mpr (Or.inl (dark q))
    have v873 : (k (T d)) (Z x) = 0 := (bil (T d) (Z x)).mpr (Or.inl (ktw q))
    have v874 : ((atState f (R n)).comp T) ≠ 0 := rowNonzero ((atState f (R n)).comp T) d (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
    have v875 : RowIncl ((atState f (R n)).comp T) (atState k (Z x)) := rowLine (T (T y)) (T d) (atState f n) ((atState f (R n)).comp T) (atState k (Z x)) v306 fs v711 (old ((f (T (T (T y)))).comp R) rpa0 rpb0) v868 v872 v873 v874
    have v876 : ((atState f (R n)).comp T) (S y) ≠ 0 := RowIncl.back v875 (S y) gp2
    have v877 : (f (T (S y))) (P (R x)) ≠ 0 := Covers.back v871 (f (T (S y))) v876
    have v878 : b₂ (R x) ≠ 0 := Edit.scalar10 v788 (f (T (S y))) v877 zd0
    have v879 : (T (S y)) ≠ 0 := vecNonzero (T (S y)) (atState f (R n)) v876
    have v880 : Edit (S y) (W' y) e₁ (r y) := wstep y
    have v881 : Edit (T (S y)) (T (W' y)) (T e₁) (r y) := Edit.map v880 T
    have v882 : Covers (Z (R x)) (W (R x)) := Edit.eqForward v812 (rowA.mpr gN)
    have v883 : (f (T (W' y))) (Z (R x)) ≠ 0 := Covers.back v882 (f (T (W' y))) wd0
    have v884 : (f (T e₁)) (Z (R x)) ≠ 0 := Edit.offset0 v881 (atState f (Z (R x))) zd0 v883
    have v885 : (g (T e₁)) (Z (R x)) = 0 := Edit.zeroOffset v881 (atState g (Z (R x))) ry obs021 v815
    have v886 : RowIncl (atState k (M x)) (atState g (Z (R x))) := rowLine (T (S y)) (T e₁) (atState f (Z (R x))) (atState k (M x)) (atState g (Z (R x))) v879 zd0 v884 (quietT (S y)) (quietT e₁) obs021 v885 v449
    have v887 : (g (T d)) (Z (R x)) = 0 := RowIncl.forward v886 (T d) (ktw q)
    have v888 : (g (T d)) a₂ = 0 := Edit.zeroOffset v788 (g (T d)) v878 v804 v887
    have v889 : Edit (Z x) (W x) u₂ (v x) := wmark x
    have v890 : Edit (P x) (Z x) a₂ (b₂ x) := zstep x
    have v891 : (k (T d)) x = 0 := (bil (T d) x).mpr (Or.inl (ktw q))
    have v892 : RowIncl ((atState f (R n)).comp T) (atState k x) := rowLine (T (T y)) (T d) (atState f n) ((atState f (R n)).comp T) (atState k x) v306 fs v711 (old ((f (T (T (T y)))).comp R) rpa0 rpb0) v868 v99 v891 v874
    have v893 : ((atState f (R n)).comp T) y ≠ 0 := RowIncl.back v892 y obs2
    have v894 : (g (T (T y))) (P x) = 0 := RowIncl.forward v731 (P x) p1
    have v895 : RowIncl (atState k (M x)) (atState g (P x)) := rowLine (T (T y)) (T y) (atState f (R n)) (atState k (M x)) (atState g (P x)) v306 v870 v893 (dark q) (quietT y) v894 p1 v449
    have v896 : (g (T d)) (P x) = 0 := RowIncl.forward v895 (T d) (ktw q)
    have v897 : (g (T d)) (Z x) = 0 := Edit.right0 v890 (g (T d)) v888 v896
    have v898 : (g (T d)) (W x) = 0 := Edit.right0 v889 (g (T d)) v785 v897
    have v899 : (g (T d)) (M x) = 0 := Edit.left0 v826 (g (T d)) v888 v898
    have v900 : RowIncl (g (T (H (T y)))) ((g (T (H (T y)))).comp Q) := rowLine (R x) n v (g (T (H (T y)))) ((g (T (H (T y)))).comp Q) v689 (rowA.mpr gN) v705 v725 v715 v716 ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN) v727
    have v901 : ((g (T (H (T y)))).comp Q) (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (T y)))).comp Q) ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN)
    have v902 : ((g (T (H (T y)))).comp Q) u ≠ 0 := Edit.offset0 v40 ((g (T (H (T y)))).comp Q) v901 qmb1
    have v903 : Covers n (Q (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (Q (P x)) aa0 aa1 v26 fs gs qp0 qp1 nn
    have v904 : (g (T (H (T y)))) (Q (P x)) = 0 := Covers.forward v903 (g (T (H (T y)))) v715
    have v905 : ((g (T (H (T y)))).comp Q) (M x) ≠ 0 := Edit.rightHit v164 ((g (T (H (T y)))).comp Q) qshift v902 v904
    have v906 : (g (T (H (T y)))) (M x) ≠ 0 := RowIncl.back v900 (M x) v905
    have v907 : (g (T (T (T y)))) (M x) ≠ 0 := Edit.left1 v36 (atState g (M x)) v899 v906
    have v908 : (T (T (T y))) ≠ 0 := vecNonzero (T (T (T y))) (atState g (M x)) v907
    have v909 : (k (T (T (T y)))) x = 0 := (bil (T (T (T y))) x).mpr (Or.inl hideR)
    have v910 : (k (T (S y))) x = 0 := (bil (T (S y)) x).mpr (Or.inl (quietT (S y)))
    have v911 : Edit (R (Q x)) (R (L' x)) (R u₁) (v₁ x) := Edit.map v186 R
    have v914 : (k (H y)) (R (L' x)) = 0 := rankR0 (bil (H (T y)) (R (L' x))) obsl02 v105
    have v915 : (k y) (R (L' x)) = 0 := (bil y (R (L' x))).mpr (Or.inr v914)
    have v916 : (f (T (T y))) (M (R x)) = 0 := Covers.forward v119 (f (T (T y))) pa0
    have v917 : (g (T (T y))) (M (R x)) = 0 := Covers.forward v119 (g (T (T y))) pa1
    have v918 : (M (R x)) ≠ 0 := vecNonzero (M (R x)) (f (T (H y))) ma0
    have v919 : Covers (M (R x)) (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (R x)) (R (P x)) aa0 aa1 v26 v916 v917 rp0 rp1 v918
    have v920 : (g (T (H y))) (R (P x)) = 0 := Covers.forward v919 (g (T (H y))) ma1
    have v921 : Covers (M (R x)) (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (M (R x)) (R (Q x)) aa0 aa1 v26 v916 v917 rb0 rb1 v918
    have v922 : (g (T (H y))) (R (Q x)) = 0 := Covers.forward v921 (g (T (H y))) ma1
    have v923 : (g (T (H y))) u ≠ 0 := Edit.offset0 v519 (g (T (H y))) v922 jb1
    have v924 : v₀ (P x) = 0 := Edit.scalar00 v529 (g (T (H y))) v920 obsdj1 v923
    have v925 : Covers (J (P x)) (R (P x)) := Edit.eqBack v529 v924
    have v926 : (f (T (H y))) (R (P x)) = 0 := Covers.forward v925 (f (T (H y))) obsdj0
    have v927 : (R (P x)) = 0 := Covers.only v919 (f (T (H y))) ma0 v926
    have v928 : (g (H (T y))) (R (P x)) = 0 := zeroVec (R (P x)) (g (H (T y))) v927
    have v929 : (g (H (T y))) (R u) = 0 := Edit.zeroOffset v165 (g (H (T y))) qshift v928 rq1
    have v930 : (g (H (T y))) (R (R x)) = 0 := Edit.left0 v102 (g (H (T y))) v929 rc1
    have v931 : (k y) (R (P x)) = 0 := zeroVec (R (P x)) (k y) v927
    have v932 : (k y) (R u) = 0 := Edit.zeroOffset v165 (k y) qshift v931 v158
    have v933 : (k y) (R (R x)) = 0 := Edit.left0 v102 (k y) v932 v160
    have v935 : (R (L' x)) ≠ 0 := vecNonzero (R (L' x)) (f (H (T y))) obsl00
    have v936 : Covers (R (L' x)) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (L' x)) (R (R x)) qc1 v145 v77 obsl01 v915 v930 v933 v935
    have v937 : (f (T (T y))) (R (L' x)) ≠ 0 := Covers.back v936 (f (T (T y))) aa0
    have v938 : (f (T (T y))) (R u₁) ≠ 0 := Edit.offset0 v911 (f (T (T y))) rb0 v937
    have v939 : (g (T (T (H y)))) (Q (P (R x))) = 0 := RowIncl.forward v752 (T (T (H y))) kth
    have v940 : (g (T (T (H y)))) u₁ = 0 := Edit.zeroOffset v109 (g (T (T (H y)))) v748 v939 lpa1
    have v941 : RowIncl (atState k (M x)) (atState g u₁) := rowLine (T (T (H y))) (T d) (atState f (J n)) (atState k (M x)) (atState g u₁) chttv (old ((f (T (T (H y)))).comp J) jpa0 jpb0) (fun e => fN (((moveRight w (atState f (J n)) rw' (old ((f (T (T (H y)))).comp J) jpa0 jpb0)).trans (axisR ((f (T (H (H y)))).comp J) jma0 jmb0)).mp e)) kth (ktw q) v940 v759 v449
    have v942 : (g (T (W' y))) u₁ = 0 := RowIncl.forward v941 (T (W' y)) (quietT (W' y))
    have v943 : (g (T (T y))) (R (P (R x))) = 0 := RowIncl.forward v739 (R (P (R x))) v850
    have v945 : (g (T d)) (R (P (R x))) = 0 := Edit.zeroOffset v36 (atState g (R (P (R x)))) rt rpa1 v850
    have v946 : RowIncl (atState k (M x)) (atState g (R (P (R x)))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (R (P (R x)))) v306 fs v711 (dark q) (ktw q) v943 v945 v449
    have v947 : (g (T y)) (R (P (R x))) = 0 := RowIncl.forward v946 (T y) (quietT y)
    have v948 : (f (T (T y))) (R (P (R x))) = 0 := Covers.forward v309 (f (T (T y))) v870
    have v949 : Covers (R (P (R x))) n := vecLine (Q (Q x)) (g (T y)) (f (T (T y))) (R (P (R x))) n v830 bb0 v347 v947 v948 v713 fs v322
    have v951 : (f (T (T (T y)))) n = 0 := Covers.forward v949 (f (T (T (T y)))) rpa0
    have v952 : (f (T (T (H y)))) (R n) = 0 := Covers.forward v844 (f (T (T (H y)))) v866
    have v953 : Covers (T (T (H y))) (T (T (T y))) := vecLine (T d) (atState f (R n)) (atState k x) (T (T (H y))) (T (T (T y))) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v891 v97 v952 v565 (old ((f (T (T (T y)))).comp R) rpa0 rpb0) v909 chttv
    have v954 : (f (T (T (T y)))) (L' (P (R x))) = 0 := Covers.forward v953 (atState f (L' (P (R x)))) lpa0
    have v955 : (f (T (T (T y)))) u₁ = 0 := Edit.zeroOffset v109 (f (T (T (T y)))) v748 qpa0 v954
    have v956 : RowIncl (g (T (W' y))) (f (T (T (T y)))) := rowLine n u₁ ((f (T (T y))).comp R) (g (T (W' y))) (f (T (T (T y)))) nn v870 v938 v808 v942 v951 v955 v810
    have v957 : (f (T (T (T y)))) (Z (R x)) = 0 := RowIncl.forward v956 (Z (R x)) v815
    have v958 : RowIncl (atState k x) (atState f (Z (R x))) := rowLine (T (T (T y))) (T (S y)) (atState f (R n)) (atState k x) (atState f (Z (R x))) v908 (old ((f (T (T (T y)))).comp R) rpa0 rpb0) v876 v909 v910 v957 zd0 v97
    have v959 : (k (T e₁)) x ≠ 0 := RowIncl.back v958 (T e₁) v884
    exact (v959 v825)
  have v15 : Edit (T y) (H y) d (r y) := toggle y
  have v16 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v15 T
  have v26 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
  have v32 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v26 fs gs pb0 pb1 nn
  have v34 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
  have v35 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
  have v36 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v35 T
  have v40 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
  have v46 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
  have v60 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
  have v63 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v26 fs gs pa0 pa1 nn
  have v77 : (k y) ≠ 0 := rowNonzero (k y) x obs2
  have v96 : (k (T (H y))) x = 0 := (bil (T (H y)) x).mpr (Or.inl (kh q))
  have v97 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
  have v99 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (dark q))
  have v100 : (R (R x)) ≠ 0 := vecNonzero (R (R x)) (f (T (T y))) aa0
  have v101 : Edit (R x) (J x) u (v₀ x) := jstep x
  have v102 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v101 R
  have v105 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v35 (atState k (M x)) rt act (dark q)
  have v106 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v105
  have v144 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v105
  have v145 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v144)
  have v147 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
  have v148 : Edit (Q (P (J x))) (Q (M (J x))) (Q u) (v (J x)) := Edit.map v147 Q
  have v152 : ((k (H y)).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp Q) noJ
  have v157 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v105
  have v160 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v106)
  have v164 : Edit (P x) (M x) u (v x) := step x
  have v166 : Edit (R (P (J x))) (R (M (J x))) (R u) (v (J x)) := Edit.map v147 R
  have v167 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
  have v169 : v (J x) ≠ 0 := Edit.scalar01 v147 (f (H (H y))) v167 obsju0
  have v170 : ((g (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp R) noJ
  have v172 : (g (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v166 (g (H (H (T y)))) v169 v170 obsju01
  have v201 : ((g (T (H (T y)))).comp R) (P (Q x)) = 0 := Covers.forward v32 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v205 : ((k (H y)).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp R) noJ
  have v219 : (R (J x)) ≠ 0 := vecNonzero (R (J x)) (f (H (T y))) rc0
  have v226 : Edit (R (P (Q x))) (R (M (Q x))) (R u) (v (Q x)) := Edit.map v40 R
  have v235 : ((f (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp R) noJ
  have v236 : (f (H (H (T y)))) (R u) ≠ 0 := Edit.offset0 v166 (f (H (H (T y)))) v235 obsju00
  have v237 : (R u) ≠ 0 := vecNonzero (R u) (f (H (H (T y)))) v236
  have v243 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
  have v278 : Edit (R (M (Q x))) (J (M (Q x))) u (v₀ (M (Q x))) := jstep (M (Q x))
  have v306 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
  have v347 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
  have v362 : (g (T d)) n ≠ 0 := Edit.offset0 v16 (atState g n) gs gN
  have v364 : ((g (T (H (T y)))).comp R) (P (R x)) = 0 := Covers.forward v63 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v366 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v60 ((g (T (H (T y)))).comp R) (fun e => gN (rowA.mp e)) v364 rma1
  have v369 : (Q x) ≠ 0 := vecNonzero (Q x) (g (T y)) b1
  have v402 : Edit (Q (R x)) (Q (J x)) (Q u) (v₀ x) := Edit.map v101 Q
  have v407 : ((f (T (H (T y)))).comp Q) (P (R x)) = 0 := Covers.forward v63 ((f (T (H (T y)))).comp Q) (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)
  have v408 : ((f (T (H (T y)))).comp Q) u = 0 := Edit.zeroOffset v60 ((f (T (H (T y)))).comp Q) (fun e => gN (rowA.mp e)) v407 qma0
  have v412 : (k (H y)) (Q (M x)) = 0 := rankR0 (bil (H (T y)) (Q (M x))) obsu12 v105
  have v418 : ((g (H (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp Q) noJ
  have v419 : (g (H (H (T y)))) (Q u) ≠ 0 := Edit.offset0 v148 (g (H (H (T y)))) v418 obsju11
  have v456 : Edit (T (W' y)) (S (W' y)) e₀ (β (W' y)) := sstep (W' y)
  have v458 : (k (T (W' y))) x = 0 := (bil (T (W' y)) x).mpr (Or.inl (quietT (W' y)))
  have v459 : (k (S (W' y))) (R (J x)) = 0 := (bil (S (W' y)) (R (J x))).mpr (Or.inr v106)
  have v460 : (k (S (W' y))) (Q (J x)) = 0 := (bil (S (W' y)) (Q (J x))).mpr (Or.inr v144)
  have v462 : (k (S (W' y))) ≠ 0 := rowNonzero (k (S (W' y))) (W (Z x)) obs2w2
  have v463 : RowIncl (k (S (W' y))) (k y) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k y) v219 rc1 qc1 v459 v460 v160 v145 v462
  have v464 : (k (S (W' y))) x ≠ 0 := RowIncl.back v463 x obs2
  have v465 : (k e₀) x ≠ 0 := Edit.offset0 v456 (atState k x) v458 v464
  have v471 : (k (T y)) x = 0 := (bil (T y) x).mpr (Or.inl (quietT y))
  have v476 : Edit (T y) (S y) e₀ (β y) := sstep y
  have v477 : Edit (T (T y)) (T (S y)) (T e₀) (β y) := Edit.map v476 T
  have v480 : Edit (P (J x)) (Z (J x)) a₂ (b₂ (J x)) := zstep (J x)
  have v481 : (k (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (k (H (S y))) noJ
  have v483 : b₂ (J x) ≠ 0 := Edit.scalar01 v480 (k (H (S y))) v481 obsj22
  have v484 : (g (T (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (T (S y))) noJ
  have v485 : Edit (Z (R x)) (Z (J x)) (Z u) (v₀ x) := Edit.map v101 Z
  have v486 : Edit (T (S y)) (H (S y)) d (r (S y)) := toggle (S y)
  have v487 : Edit (T (H (S y))) (H (H (S y))) d (r (H (S y))) := toggle (H (S y))
  have v489 : (k (T (H (S y)))) (Z (M (J x))) = 0 := (bil (T (H (S y))) (Z (M (J x)))).mpr (Or.inl (shiftE (S y) zg))
  have v491 : r (H (S y)) ≠ 0 := Edit.scalar01 v487 (atState k (Z (M (J x)))) v489 zmc2
  have v501 : Edit (Z (P (J x))) (Z (M (J x))) (Z u) (v (J x)) := Edit.map v147 Z
  have v502 : ((g (T (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (W' y))).comp Z) noJ
  have v503 : ((g (H (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (W' y))).comp Z) noJ
  have v504 : (g d) (Z (P (J x))) = 0 := Edit.zeroOffset v46 (atState g (Z (P (J x)))) re v502 v503
  have v505 : ((g (T (H (S y)))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (S y)))).comp Z) noJ
  have v506 : (g (H (H (S y)))) (Z (P (J x))) = 0 := Edit.right0 v487 (atState g (Z (P (J x)))) v504 v505
  have v508 : (g (H (H (S y)))) (Z u) = 0 := Edit.zeroOffset v501 (g (H (H (S y)))) v169 v506 obsju21
  have v518 : (f (T y)) ≠ 0 := rowNonzero (f (T y)) (R x) a0
  have v685 : ((g (T (T y))).comp Q) ≠ 0 := rowNonzero ((g (T (T y))).comp Q) (Q x) bb1
  have v693 : (k (T (S y))) (Z (J x)) = 0 := (bil (T (S y)) (Z (J x))).mpr (Or.inl (quietT (S y)))
  have v694 : r (S y) ≠ 0 := Edit.scalar01 v486 (atState k (Z (J x))) v693 obsj22
  have v711 : (f (T d)) n ≠ 0 := Edit.offset0 v16 (atState f n) fs fN
  have v727 : (g (T (H (T y)))) ≠ 0 := rowNonzero (g (T (H (T y)))) (Q (M (Q x))) qmb1
  have v787 : Edit (P (Q x)) (Z (Q x)) a₂ (b₂ (Q x)) := zstep (Q x)
  have v788 : Edit (P (R x)) (Z (R x)) a₂ (b₂ (R x)) := zstep (R x)
  have v795 : ((atState f n).comp T) ≠ 0 := rowNonzero ((atState f n).comp T) d v711
  have v890 : Edit (P x) (Z x) a₂ (b₂ x) := zstep x
  have v910 : (k (T (S y))) x = 0 := (bil (T (S y)) x).mpr (Or.inl (quietT (S y)))
  have v975 : (g (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v36 (atState g (R (P (Q x)))) rt rpb1 v201
  have v986 : (g d) (Z u) = 0 := Edit.zeroOffset v487 (atState g (Z u)) v491 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v508
  have v1038 : (f (T (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (S y))) noJ
  have v1040 : ((f (T (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (W' y))).comp Z) noJ
  have v1041 : ((f (H (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (W' y))).comp Z) noJ
  have v1042 : (f d) (Z (P (J x))) = 0 := Edit.zeroOffset v46 (atState f (Z (P (J x)))) re v1040 v1041
  have v1043 : ((f (T (H (S y)))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (H (S y)))).comp Z) noJ
  have v1044 : (f (H (H (S y)))) (Z (P (J x))) = 0 := Edit.right0 v487 (atState f (Z (P (J x)))) v1042 v1043
  have v1046 : (f (H (H (S y)))) (Z u) = 0 := Edit.zeroOffset v501 (f (H (H (S y)))) v169 v1044 obsju20
  have v1047 : (f d) (Z u) = 0 := Edit.zeroOffset v487 (atState f (Z u)) v491 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1046
  have v1082 : (g (H (T y))) ≠ 0 := rowNonzero (g (H (T y))) (Q (J x)) qc1
  have v1089 : (g (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (H (S y))) noJ
  have v1091 : (g (H (S y))) a₂ = 0 := Edit.zeroOffset v480 (g (H (S y))) v483 v1089 obsj21
  have v1102 : (f (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (S y))) noJ
  have v1104 : (f (H (S y))) a₂ = 0 := Edit.zeroOffset v480 (f (H (S y))) v483 v1102 obsj20
  have v1140 : (Z u) ≠ 0 := vecNonzero (Z u) (k (H y)) uz
  have v1157 : Edit (H (T y)) (H (H y)) (H d) (r y) := Edit.map v15 H
  have v1162 : Edit (H (T y)) (H (S y)) (H e₀) (β y) := Edit.map v476 H
  have v1187 : (k (T e₀)) x = 0 := (bil (T e₀) x).mpr (Or.inl (quietT e₀))
  have v1245 : (k (S (W' y))) (M x) ≠ 0 := rankL1 (bil (S (W' y)) (W (Z x))) obs2w2
  have v1246 : (k e₀) (M x) ≠ 0 := Edit.offset0 v456 (atState k (M x)) (quietT (W' y)) v1245
  have v1304 : (R n) ≠ 0 := vecNonzero (R n) (f (T d)) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
  have v1306 : d ≠ 0 := vecNonzero d (atState k (M x)) act
  have v1313 : (atState f n) ≠ 0 := rowNonzero (atState f n) (T (H y)) fN
  have v1318 : (Q n) ≠ 0 := vecNonzero (Q n) (g (T d)) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
  have v1362 : (Q (J x)) ≠ 0 := vecNonzero (Q (J x)) (g (H (T y))) qc1
  have v1379 : (g (T d)) (R (P (R x))) = 0 := Edit.zeroOffset v36 (atState g (R (P (R x)))) rt rpa1 v364
  have v1439 : Edit (T (H (T y))) (H (H (T y))) d (r (H (T y))) := toggle (H (T y))
  have v1461 : (Q u) ≠ 0 := vecNonzero (Q u) (g (H (H (T y)))) v419
  have v1506 : ((g (H (T y))).comp Q) ≠ 0 := rowNonzero ((g (H (T y))).comp Q) (J x) qc1
  have v1579 : (k (W' (W' y))) ≠ 0 := rowNonzero (k (W' (W' y))) (W (W x)) obsww2
  have v1623 : (k (W' (W' y))) (Q (J x)) = 0 := (bil (W' (W' y)) (Q (J x))).mpr (Or.inr v144)
  have v1640 : (T y) ≠ 0 := vecNonzero (T y) (atState f (R x)) a0
  have v1653 : Edit (R (M (Z x))) (J (M (Z x))) u (v₀ (M (Z x))) := jstep (M (Z x))
  have v1709 : (f (H (T y))) ≠ 0 := rowNonzero (f (H (T y))) (R (J x)) rc0
  have v1743 : Edit (Z (P x)) (Z (M x)) (Z u) (v x) := Edit.map v164 Z
  have v1846 : Edit (T (H (T y))) (S (H (T y))) e₀ (β (H (T y))) := sstep (H (T y))
  by_cases cdv : (P x) = 0
  · have v173 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
    have v244 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v243 T
    have v984 : (k y) (Z u) ≠ 0 := rankNE (bil y (Z u)) v173 uz
    have v987 : Edit (T (H (W' y))) (H (H (W' y))) d (r (H (W' y))) := toggle (H (W' y))
    have v990 : Edit (W (P (J x))) (W (M (J x))) (W u) (v (J x)) := Edit.map v147 W
    have v1000 : ((k (H y)).comp R) (P x) = 0 := zeroVec (P x) ((k (H y)).comp R) cdv
    have v1001 : ((k (H y)).comp R) u = 0 := Edit.zeroOffset v164 ((k (H y)).comp R) qshift v1000 v157
    have v1002 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr v1001)
    have v1003 : (k y) (R (R x)) = 0 := Edit.left0 v102 (k y) v1002 v160
    have v1004 : ((g (H (T y))).comp R) (P x) = 0 := zeroVec (P x) ((g (H (T y))).comp R) cdv
    have v1005 : ((g (H (T y))).comp R) u = 0 := Edit.zeroOffset v164 ((g (H (T y))).comp R) qshift v1004 rq1
    have v1006 : (g (H (T y))) (R (R x)) = 0 := Edit.left0 v102 (g (H (T y))) v1005 rc1
    have v1007 : (g d) (R (R x)) = 0 := Edit.zeroOffset v35 (atState g (R (R x))) rt aa1 v1006
    have v1011 : Covers (R (R x)) (R u) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (R x)) (R u) qc1 v145 v77 v1006 v1003 v1005 v1002 v100
    have v1012 : (g (T (T y))) (R u) = 0 := Covers.forward v1011 (g (T (T y))) aa1
    have v1048 : ((f (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((f (H (S y))).comp Z) cdv
    have v1050 : ((f (H (S y))).comp Z) u = 0 := Edit.zeroOffset v164 ((f (H (S y))).comp Z) qshift v1048 obsu20
    have v1051 : (f (T (S y))) (Z u) = 0 := Edit.left0 v486 (atState f (Z u)) v1047 v1050
    have v1052 : (f (T (S y))) (Z (J x)) = 0 := Edit.right0 v485 (f (T (S y))) v1051 zd0
    have v1053 : (f (T (S y))) a₂ = 0 := Edit.zeroOffset v480 (f (T (S y))) v483 v1038 v1052
    have v1055 : (f (T (S y))) (P (Q x)) = 0 := Edit.left0 v787 (f (T (S y))) v1053 ze0
    have v1063 : ((k (H y)).comp Q) (P x) = 0 := zeroVec (P x) ((k (H y)).comp Q) cdv
    have v1064 : ((k (H y)).comp Q) u = 0 := Edit.zeroOffset v164 ((k (H y)).comp Q) qshift v1063 v412
    by_cases c0dv : (P (R x)) = 0
    · have v707 : (T (H y)) ≠ 0 := vecNonzero (T (H y)) (atState f (J (R x))) obs0j0
      have v961 : Edit (R (M (R x))) (J (M (R x))) u (v₀ (M (R x))) := jstep (M (R x))
      have v963 : v₀ (P x) = 0 := zeroVec (P x) v₀ cdv
      have v964 : Edit (R (M x)) (J (M x)) u (v₀ (M x)) := jstep (M x)
      have v966 : (k (H y)) (J (M x)) ≠ 0 := rankR1 (bil (H (H y)) (J (M x))) jq2
      have v967 : (k (H (T y))) (J (M x)) ≠ 0 := rankNE (bil (H (T y)) (J (M x))) v105 v966
      have v968 : v₀ (M x) ≠ 0 := Edit.scalar01 v964 (k (H (T y))) obsu02 v967
      have v969 : v₀ u ≠ 0 := Edit.offset0 v164 v₀ v963 v968
      have v971 : v₀ (P (R x)) = 0 := zeroVec (P (R x)) v₀ c0dv
      have v972 : v₀ (M (R x)) ≠ 0 := Edit.rightHit v60 v₀ (fun e => gN (rowA.mp e)) v969 v971
      have v973 : (g (T (H y))) (P (R x)) = 0 := zeroVec (P (R x)) (g (T (H y))) c0dv
      have v974 : (g (T (H y))) u = 0 := Edit.zeroOffset v60 (g (T (H y))) (fun e => gN (rowA.mp e)) v973 ma1
      have v976 : ((g (T (H (H y)))).comp J) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (H y)))).comp J) c0dv
      have v977 : ((g (T (H (H y)))).comp J) u = 0 := Edit.zeroOffset v60 ((g (T (H (H y)))).comp J) (fun e => gN (rowA.mp e)) v976 jma1
      have v978 : ((g (T (H (H y)))).comp J) (P (Q x)) ≠ 0 := Edit.left1 v40 ((g (T (H (H y)))).comp J) v977 jmb1
      have v979 : (g (T d)) (J (P (Q x))) ≠ 0 := Edit.offset0 v244 (atState g (J (P (Q x)))) jpb1 v978
      have v980 : (g (T d)) u ≠ 0 := Edit.offset0 v34 (g (T d)) v975 v979
      have v981 : (k (T (H y))) (J (M (R x))) = 0 := (bil (T (H y)) (J (M (R x)))).mpr (Or.inl (kh q))
      have v982 : (k (T d)) (J (M (R x))) = 0 := (bil (T d) (J (M (R x)))).mpr (Or.inl (ktw q))
      have v988 : ((g (T (H (W' y)))).comp W) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (W' y)))).comp W) c0dv
      have v989 : ((g (T (H (W' y)))).comp W) u = 0 := Edit.zeroOffset v60 ((g (T (H (W' y)))).comp W) (fun e => gN (rowA.mp e)) v988 wma1
      have v991 : ((g (T (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (W' y))).comp W) noJ
      have v992 : ((g (H (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (W' y))).comp W) noJ
      have v993 : (g d) (W (P (J x))) = 0 := Edit.zeroOffset v46 (atState g (W (P (J x)))) re v991 v992
      have v994 : ((g (T (H (W' y)))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (W' y)))).comp W) noJ
      have v995 : (g (H (H (W' y)))) (W (P (J x))) = 0 := Edit.right0 v987 (atState g (W (P (J x)))) v993 v994
      have v997 : (g (H (H (W' y)))) (W u) ≠ 0 := Edit.offset0 v990 (g (H (H (W' y)))) v995 obsjuw1
      have v998 : (g d) (W u) ≠ 0 := Edit.offset0 v987 (atState g (W u)) v989 v997
      have v999 : (g d) ≠ 0 := rowNonzero (g d) (W u) v998
      have v1008 : ((k (H y)).comp R) (P (R x)) = 0 := zeroVec (P (R x)) ((k (H y)).comp R) c0dv
      have v1009 : ((k (H y)).comp R) (M (R x)) = 0 := Edit.right0 v60 ((k (H y)).comp R) v1001 v1008
      have v1010 : (k y) (R (M (R x))) = 0 := (bil y (R (M (R x)))).mpr (Or.inr v1009)
      have v1013 : ((g (T (T y))).comp R) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (T y))).comp R) c0dv
      have v1014 : ((g (T (T y))).comp R) (M (R x)) = 0 := Edit.right0 v60 ((g (T (T y))).comp R) v1012 v1013
      have v1015 : ((g (H (T y))).comp R) (P (R x)) = 0 := zeroVec (P (R x)) ((g (H (T y))).comp R) c0dv
      have v1016 : ((g (H (T y))).comp R) (M (R x)) = 0 := Edit.right0 v60 ((g (H (T y))).comp R) v1005 v1015
      have v1017 : (g d) (R (M (R x))) = 0 := Edit.zeroOffset v35 (atState g (R (M (R x)))) rt v1014 v1016
      have v1018 : Covers (R (R x)) (R (M (R x))) := vecLine (Z u) (k y) (g d) (R (R x)) (R (M (R x))) v984 v986 v999 v1003 v1007 v1010 v1017 v100
      have v1019 : Edit (R (R x)) (J (R x)) u (v₀ (R x)) := jstep (R x)
      have v1021 : (g (T (H y))) (R (R x)) = 0 := Edit.left0 v1019 (g (T (H y))) v974 obs0j1
      have v1022 : (g (T (H y))) (R (M (R x))) = 0 := Covers.forward v1018 (g (T (H y))) v1021
      have v1023 : (g (T d)) (R (R x)) = 0 := Edit.zeroOffset v16 (atState g (R (R x))) ry aa1 v1021
      have v1024 : (g (T d)) (R (M (R x))) = 0 := Covers.forward v1018 (g (T d)) v1023
      have v1026 : ((k (H y)).comp J) (P (R x)) = 0 := zeroVec (P (R x)) ((k (H y)).comp J) c0dv
      have v1027 : ((k (H y)).comp J) (M (R x)) ≠ 0 := Edit.rightHit v60 ((k (H y)).comp J) (fun e => gN (rowA.mp e)) uj v1026
      have v1028 : (atState k (J (M (R x)))) ≠ 0 := rowNonzero (atState k (J (M (R x)))) (H y) v1027
      have v1029 : RowIncl (atState k (J (M (R x)))) (atState g (R (M (R x)))) := rowLine (T (H y)) (T d) (atState g u) (atState k (J (M (R x)))) (atState g (R (M (R x)))) v707 v974 v980 v981 v982 v1022 v1024 v1028
      have v1031 : (g (T (H (H y)))) (R (M (R x))) = 0 := RowIncl.forward v1029 (T (H (H y))) jma2
      have v1032 : (g (T (H (H y)))) u = 0 := Edit.zeroOffset v961 (g (T (H (H y)))) v972 v1031 jma1
      have v1033 : (f (T (H y))) (P (R x)) = 0 := zeroVec (P (R x)) (f (T (H y))) c0dv
      have v1034 : (f (T (H y))) u ≠ 0 := Edit.offset0 v60 (f (T (H y))) v1033 ma0
      have v1035 : (f (T (H y))) (P (Q x)) ≠ 0 := Edit.leftHit v40 (f (T (H y))) (fun e => fN (rowB.mp e)) v1034 mb0
      have v1036 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) (f (T (H y))) v1035
      have v1037 : Covers (P (Q x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (Q x)) n aa0 aa1 v26 pb0 pb1 fs gs v1036
      have v1056 : (f (T (S y))) n = 0 := Covers.forward v1037 (f (T (S y))) v1055
      have v1057 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v96 v97 fs v99 v1056 v910 v306
      have v1058 : ((atState f (R n)).comp T) (T (S y)) = 0 := Covers.forward v1057 ((atState f (R n)).comp T) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
      have v1059 : ((atState f (R n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState f (R n)).comp T) v694 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1058
      have v1060 : (T (H (S y))) ≠ 0 := vecNonzero (T (H (S y))) (atState f (R n)) v1059
      have v1061 : ((g (T (H (T y)))).comp Q) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (T y)))).comp Q) c0dv
      have v1062 : ((g (T (H (T y)))).comp Q) u = 0 := Edit.zeroOffset v60 ((g (T (H (T y)))).comp Q) (fun e => gN (rowA.mp e)) v1061 qma1
      have v1065 : RowIncl (g (T (H (T y)))) (k (H y)) := rowLine (R u) (Q u) (g (H (H (T y)))) (g (T (H (T y)))) (k (H y)) v237 v172 v419 v366 v1062 v1001 v1064 v727
      have v1066 : (g (T (H (T y)))) (Z u) ≠ 0 := RowIncl.back v1065 (Z u) uz
      have v1067 : (k (T (H (S y)))) (J (M (R x))) = 0 := (bil (T (H (S y))) (J (M (R x)))).mpr (Or.inl (shiftE (S y) zg))
      have v1068 : (k (T (H (T y)))) (J (M (R x))) = 0 := (bil (T (H (T y))) (J (M (R x)))).mpr (Or.inl (quietT (H (T y))))
      have v1069 : Covers (R n) (R (P (Q x))) := Covers.map v32 R
      have v1070 : ((atState g (R n)).comp T) (T (S y)) = 0 := Covers.forward v1057 ((atState g (R n)).comp T) (old ((g (T (T (T y)))).comp R) rpa1 rpb1)
      have v1071 : ((atState g (R n)).comp T) (H (S y)) = 0 := Edit.right0 v486 ((atState g (R n)).comp T) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1070
      have v1072 : (g (T (H (S y)))) (R (P (Q x))) = 0 := Covers.forward v1069 (g (T (H (S y)))) v1071
      have v1073 : RowIncl (atState k (J (M (R x)))) (atState g (R (P (Q x)))) := rowLine (T (H (S y))) (T (H (T y))) (atState g (Z u)) (atState k (J (M (R x)))) (atState g (R (P (Q x)))) v1060 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1066 v1067 v1068 v1072 v201 v1028
      have v1074 : (g (T (H (H y)))) (R (P (Q x))) = 0 := RowIncl.forward v1073 (T (H (H y))) jma2
      have v1075 : (g (T (H (H y)))) u ≠ 0 := Edit.offset0 v34 (g (T (H (H y)))) v1074 v978
      exact (v1075 v1032)
    have v691 : Edit (T (T (S y))) (T (H (S y))) (T d) (r (S y)) := Edit.map v486 T
    have v1084 : ((g (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((g (H (S y))).comp Z) cdv
    have v1085 : ((g (H (S y))).comp Z) u = 0 := Edit.zeroOffset v164 ((g (H (S y))).comp Z) qshift v1084 obsu21
    have v1086 : (g (T (S y))) (Z u) = 0 := Edit.left0 v486 (atState g (Z u)) v986 v1085
    have v1087 : (g (T (S y))) (Z (J x)) = 0 := Edit.right0 v485 (g (T (S y))) v1086 obs021
    have v1088 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v480 (g (T (S y))) v483 v484 v1087
    have v1092 : (g d) a₂ = 0 := Edit.zeroOffset v486 (atState g a₂) v694 v1088 v1091
    have v1093 : (g (H (S y))) (Z (R x)) = 0 := Edit.left0 v485 (g (H (S y))) v1085 obsj21
    have v1094 : (g d) (Z (R x)) = 0 := Edit.zeroOffset v486 (atState g (Z (R x))) v694 obs021 v1093
    have v1095 : (g d) (P (R x)) = 0 := Edit.left0 v788 (g d) v1092 v1094
    have v1096 : (g (H (T y))) (P (R x)) = 0 := Edit.right0 v35 (atState g (P (R x))) v1095 pa1
    have v1097 : RowIncl (g (H (T y))) (g (T (T y))) := rowLine (P (R x)) (R (R x)) (f (T (T y))) (g (H (T y))) (g (T (T y))) c0dv pa0 aa0 v1096 v1006 pa1 aa1 v1082
    have v1098 : (g (H (T y))) (Q (Q x)) ≠ 0 := RowIncl.back v1097 (Q (Q x)) bb1
    have v1099 : RowIncl (g (T (T y))) (g (H (T y))) := rowLine (P (R x)) (R (R x)) (f (T (T y))) (g (T (T y))) (g (H (T y))) c0dv pa0 aa0 pa1 aa1 v1096 v1006 v26
    have v1100 : (g (H (T y))) n = 0 := RowIncl.forward v1099 n gs
    have v1101 : Covers (P (R x)) n := vecLine (Q (Q x)) (g (H (T y))) (f (T (T y))) (P (R x)) n v1098 bb0 v347 v1096 pa0 v1100 fs c0dv
    have v1105 : (f d) a₂ = 0 := Edit.zeroOffset v486 (atState f a₂) v694 v1053 v1104
    have v1106 : (f (H (S y))) (Z (R x)) = 0 := Edit.left0 v485 (f (H (S y))) v1050 obsj20
    have v1107 : (f d) (Z (R x)) = 0 := Edit.zeroOffset v486 (atState f (Z (R x))) v694 zd0 v1106
    have v1108 : (f d) (P (R x)) = 0 := Edit.left0 v788 (f d) v1105 v1107
    have v1109 : (f (H (T y))) (P (R x)) = 0 := Edit.right0 v35 (atState f (P (R x))) v1108 pa0
    have v1110 : (f (H (T y))) n = 0 := Covers.forward v1101 (f (H (T y))) v1109
    have v1112 : (f (T (S y))) (P (R x)) = 0 := Edit.left0 v788 (f (T (S y))) v1053 zd0
    have v1117 : (f (T d)) (P (R x)) ≠ 0 := Covers.back v1101 (f (T d)) v711
    have v1118 : (atState f (P (R x))) ≠ 0 := rowNonzero (atState f (P (R x))) (T d) v1117
    have v1129 : (f (T (S y))) n = 0 := Covers.forward v1101 (f (T (S y))) v1112
    have v1130 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v96 v97 fs v99 v1129 v910 v306
    have v1131 : ((atState f (R n)).comp T) (T (S y)) = 0 := Covers.forward v1130 ((atState f (R n)).comp T) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
    have v1132 : ((atState f (R n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState f (R n)).comp T) v694 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1131
    have v1133 : ((atState g (R n)).comp T) (T (S y)) = 0 := Covers.forward v1130 ((atState g (R n)).comp T) (old ((g (T (T (T y)))).comp R) rpa1 rpb1)
    have v1134 : ((atState g (R n)).comp T) (H (S y)) = 0 := Edit.right0 v486 ((atState g (R n)).comp T) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1133
    have v1135 : ((atState g (Q n)).comp T) (T (S y)) = 0 := Covers.forward v1130 ((atState g (Q n)).comp T) (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)
    have v1136 : ((atState g (Q n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState g (Q n)).comp T) v694 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1135
    have v1137 : (g (T (H (S y)))) ≠ 0 := rowNonzero (g (T (H (S y)))) (Q n) v1136
    by_cases cgtv : (T (S y)) = 0
    · have v308 : Edit (R (P (R x))) (J (P (R x))) u (v₀ (P (R x))) := jstep (P (R x))
      have v413 : (k y) (Q (M x)) = 0 := (bil y (Q (M x))).mpr (Or.inr v412)
      have v416 : (Q (M x)) ≠ 0 := vecNonzero (Q (M x)) (g (H (T y))) zq1
      have v417 : Covers (Q (M x)) (Q (J x)) := vecLine (R (J x)) (f (H (T y))) (k y) (Q (M x)) (Q (J x)) rc0 v160 v77 obsu10 v413 qc0 v145 v416
      have v826 : Edit (M x) (W x) a₂ (v₂ x) := wbase x
      have v874 : ((atState f (R n)).comp T) ≠ 0 := rowNonzero ((atState f (R n)).comp T) d (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
      have v1158 : RowIncl (g (T (T y))) (g d) := rowLine (P (R x)) (R (R x)) (f (T (T y))) (g (T (T y))) (g d) c0dv pa0 aa0 pa1 aa1 v1095 v1007 v26
      have v1159 : (g d) n = 0 := RowIncl.forward v1158 n gs
      have v1160 : (g (H (H y))) n ≠ 0 := Edit.right1 v243 (atState g n) v1159 gN
      have v1161 : (g (H d)) n ≠ 0 := Edit.offset0 v1157 (atState g n) v1100 v1160
      have v1163 : (g (H (S y))) (P (R x)) = 0 := Edit.left0 v788 (g (H (S y))) v1091 v1093
      have v1164 : (g (H e₀)) (P (R x)) = 0 := Edit.zeroOffset v1162 (atState g (P (R x))) by' v1096 v1163
      have v1165 : (g (H e₀)) n = 0 := Covers.forward v1101 (g (H e₀)) v1164
      have v1167 : ((atState f n).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f n).comp T) cgtv
      have v1168 : ((atState f (R (R x))).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f (R (R x))).comp T) cgtv
      have v1169 : RowIncl (g (T (T y))) (f (T (T (S y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (f (T (T (S y)))) nn fs aa0 gs aa1 v1167 v1168 v26
      have v1170 : ((atState f (Q (Q x))).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f (Q (Q x))).comp T) cgtv
      have v1171 : (f (T (T (S y)))) = 0 := RowIncl.only v1169 (Q (Q x)) bb1 v1170
      have v1172 : (f (T (T (S y)))) (Z u) = 0 := zeroRow (f (T (T (S y)))) (Z u) v1171
      have v1173 : (f (T d)) (Z u) = 0 := Edit.zeroOffset v691 (atState f (Z u)) v694 v1172 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0)
      have v1174 : ((atState g n).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g n).comp T) cgtv
      have v1175 : ((atState g (R (R x))).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g (R (R x))).comp T) cgtv
      have v1176 : RowIncl (g (T (T y))) (g (T (T (S y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (T (T (S y)))) nn fs aa0 gs aa1 v1174 v1175 v26
      have v1177 : ((atState g (Q (Q x))).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g (Q (Q x))).comp T) cgtv
      have v1178 : (g (T (T (S y)))) = 0 := RowIncl.only v1176 (Q (Q x)) bb1 v1177
      have v1179 : (g (T (T (S y)))) (Z u) = 0 := zeroRow (g (T (T (S y)))) (Z u) v1178
      have v1180 : (g (T d)) (Z u) = 0 := Edit.zeroOffset v691 (atState g (Z u)) v694 v1179 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1)
      have v1181 : (g (T (S y))) (P (R x)) = 0 := Edit.left0 v788 (g (T (S y))) v1088 obs021
      have v1182 : (g (T e₀)) (P (R x)) = 0 := Edit.zeroOffset v477 (atState g (P (R x))) by' pa1 v1181
      have v1183 : (g (T e₀)) n = 0 := Covers.forward v1101 (g (T e₀)) v1182
      have v1184 : (f (T e₀)) (P (R x)) = 0 := Edit.zeroOffset v477 (atState f (P (R x))) by' pa0 v1112
      have v1185 : (f (T e₀)) n = 0 := Covers.forward v1101 (f (T e₀)) v1184
      have v1188 : Covers (T (T y)) (T e₀) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T e₀) fN v96 v97 fs v99 v1185 v1187 v306
      have v1189 : (g (T e₀)) (R (R x)) = 0 := Covers.forward v1188 (atState g (R (R x))) aa1
      have v1190 : (g (H (S y))) n = 0 := Covers.forward v1101 (g (H (S y))) v1163
      have v1191 : (g (T (S y))) (R (R x)) = 0 := Covers.forward v1130 (atState g (R (R x))) aa1
      have v1192 : (g (H (S y))) (R (R x)) = 0 := Edit.right0 v486 (atState g (R (R x))) v1007 v1191
      have v1193 : (g (T (S y))) (Q (Q x)) = 0 := zeroVec (T (S y)) (atState g (Q (Q x))) cgtv
      have v1194 : (g (T e₀)) (Q (Q x)) ≠ 0 := Edit.offset1 v477 (atState g (Q (Q x))) bb1 v1193
      have v1195 : (g (T e₀)) ≠ 0 := rowNonzero (g (T e₀)) (Q (Q x)) v1194
      have v1196 : RowIncl (g (T e₀)) (g (H (S y))) := rowLine n (R (R x)) (f (T (T y))) (g (T e₀)) (g (H (S y))) nn fs aa0 v1183 v1189 v1190 v1192 v1195
      have v1197 : (f (T (S y))) (R (R x)) = 0 := zeroVec (T (S y)) (atState f (R (R x))) cgtv
      have v1198 : (f (T e₀)) (R (R x)) ≠ 0 := Edit.offset1 v477 (atState f (R (R x))) aa0 v1197
      have v1199 : (T e₀) ≠ 0 := vecNonzero (T e₀) (atState f (R (R x))) v1198
      have v1200 : (k (T e₀)) (Z x) = 0 := (bil (T e₀) (Z x)).mpr (Or.inl (quietT e₀))
      have v1201 : ((atState f (R n)).comp T) (T e₀) = 0 := Covers.forward v1188 ((atState f (R n)).comp T) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
      have v1202 : (f (T (S y))) (R n) = 0 := zeroVec (T (S y)) (atState f (R n)) cgtv
      have v1203 : ((atState g (R n)).comp T) (T e₀) = 0 := Covers.forward v1188 ((atState g (R n)).comp T) (old ((g (T (T (T y)))).comp R) rpa1 rpb1)
      have v1204 : (g (T (S y))) (R n) = 0 := zeroVec (T (S y)) (atState g (R n)) cgtv
      have v1205 : RowIncl ((atState f (R n)).comp T) ((atState g (R n)).comp T) := rowLine (T e₀) (S y) (atState k (Z x)) ((atState f (R n)).comp T) ((atState g (R n)).comp T) v1199 v1200 gp2 v1201 v1202 v1203 v1204 v874
      have v1206 : ((atState g (R n)).comp T) = 0 := RowIncl.only v1205 d (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
      have v1207 : ((atState g (R n)).comp T) e₀ = 0 := zeroRow ((atState g (R n)).comp T) e₀ v1206
      have v1208 : (g (H (S y))) (R n) = 0 := RowIncl.forward v1196 (R n) v1207
      have v1209 : (g (T d)) ≠ 0 := rowNonzero (g (T d)) (Q n) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
      have v1210 : RowIncl (g (T d)) (g (H (S y))) := rowLine (Z u) (R n) (f (T d)) (g (T d)) (g (H (S y))) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1180 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1085 v1208 v1209
      have v1211 : (g (H (S y))) = 0 := RowIncl.only v1210 n v362 v1190
      have v1212 : (g (H (S y))) (Q (Q x)) = 0 := zeroRow (g (H (S y))) (Q (Q x)) v1211
      have v1213 : (g (H e₀)) (Q (Q x)) ≠ 0 := Edit.offset1 v1162 (atState g (Q (Q x))) v1098 v1212
      have v1214 : (g (H e₀)) ≠ 0 := rowNonzero (g (H e₀)) (Q (Q x)) v1213
      have v1215 : ((g (H (T y))).comp Q) (P x) = 0 := zeroVec (P x) ((g (H (T y))).comp Q) cdv
      have v1216 : ((g (H (T y))).comp Q) u ≠ 0 := Edit.offset0 v164 ((g (H (T y))).comp Q) v1215 zq1
      have v1217 : (g (H (S y))) (Q u) = 0 := zeroRow (g (H (S y))) (Q u) v1211
      have v1218 : (g (H e₀)) (Q u) ≠ 0 := Edit.offset1 v1162 (atState g (Q u)) v1216 v1217
      have v1219 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr v1064)
      have v1220 : RowIncl (atState f (P (R x))) (atState g (R (R x))) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R (R x))) v306 (dark q) act pa0 v1108 aa1 v1007 v1118
      have v1221 : (f (H (S y))) (P (R x)) = 0 := Edit.left0 v788 (f (H (S y))) v1104 v1106
      have v1222 : (f (H e₀)) (P (R x)) = 0 := Edit.zeroOffset v1162 (atState f (P (R x))) by' v1109 v1221
      have v1223 : (g (H e₀)) (R (R x)) = 0 := RowIncl.forward v1220 (H e₀) v1222
      have v1224 : RowIncl (g (T e₀)) (g (H e₀)) := rowLine n (R (R x)) (f (T (T y))) (g (T e₀)) (g (H e₀)) nn fs aa0 v1183 v1189 v1165 v1223 v1195
      have v1225 : (g (H e₀)) (R n) = 0 := RowIncl.forward v1224 (R n) v1207
      have v1237 : Edit (R (P x)) (R (Z x)) (R a₂) (b₂ x) := Edit.map v890 R
      have v1238 : (k (S y)) (P x) = 0 := zeroVec (P x) (k (S y)) cdv
      have v1239 : b₂ x ≠ 0 := Edit.scalar01 v890 (k (S y)) v1238 gp2
      have v1243 : Edit (T (T y)) (S (T y)) e₀ (β (T y)) := sstep (T y)
      have v1249 : ((f (T (H (S y)))).comp Z) (P x) = 0 := zeroVec (P x) ((f (T (H (S y)))).comp Z) cdv
      have v1250 : ((f (T (H (S y)))).comp Z) (M x) = 0 := Edit.right0 v164 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1249
      have v1251 : ((g (T (H (S y)))).comp Z) (P x) = 0 := zeroVec (P x) ((g (T (H (S y)))).comp Z) cdv
      have v1256 : Edit (Z (M x)) (Z (W x)) (Z a₂) (v₂ x) := Edit.map v826 Z
      have v1257 : Edit (Z (P x)) (Z (Z x)) (Z a₂) (b₂ x) := Edit.map v890 Z
      have v1258 : (Z (P x)) = 0 := zeroImage Z (P x) cdv
      have v1260 : Edit (P (Z x)) (Z (Z x)) a₂ (b₂ (Z x)) := zstep (Z x)
      have v1261 : Edit (S (T (T y))) (S (H (T y))) (S d) (r (T y)) := Edit.map v35 S
      have v1263 : Edit (P (Z x)) (M (Z x)) u (v (Z x)) := step (Z x)
      have v1264 : Edit (R (P (Z x))) (R (M (Z x))) (R u) (v (Z x)) := Edit.map v1263 R
      have v1265 : (k (S (H (T y)))) (R u) = 0 := (bil (S (H (T y))) (R u)).mpr (Or.inr v1001)
      have v1267 : (k (S (H (T y)))) (R (P (Z x))) = 0 := Edit.left0 v1264 (k (S (H (T y)))) v1265 obs2u02
      have v1268 : (k (S d)) (R (P (Z x))) = 0 := Edit.zeroOffset v1261 (atState k (R (P (Z x)))) rt obs2d02 v1267
      have v1269 : ((atState k (M x)).comp S) (T (S y)) = 0 := zeroVec (T (S y)) ((atState k (M x)).comp S) cgtv
      have v1271 : (k (S (H (S y)))) (M x) ≠ 0 := rankL1 (bil (S (H (S y))) (Z (M (Z x)))) obs2u22
      have v1272 : ((atState k (M x)).comp S) d ≠ 0 := Edit.offset0 v486 ((atState k (M x)).comp S) v1269 v1271
      have v1273 : (k (H y)) (R (P (Z x))) = 0 := rankR0 (bil (S d) (R (P (Z x)))) v1268 v1272
      have v1276 : Edit (P (W x)) (Z (W x)) a₂ (b₂ (W x)) := zstep (W x)
      have v1277 : Edit (W' (T (T y))) (W' (H (T y))) (W' d) (r (T y)) := Edit.map v35 W'
      have v1279 : Edit (P (W x)) (M (W x)) u (v (W x)) := step (W x)
      have v1285 : ((atState k (M x)).comp W') (T (S y)) = 0 := zeroVec (T (S y)) ((atState k (M x)).comp W') cgtv
      have v1287 : (k (W' (H (S y)))) (M x) ≠ 0 := rankL1 (bil (W' (H (S y))) (Z (M (W x)))) obswu22
      have v1288 : ((atState k (M x)).comp W') d ≠ 0 := Edit.offset0 v486 ((atState k (M x)).comp W') v1285 v1287
      have v1299 : Covers (R (R x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (R x)) (R (J x)) qc1 v145 v77 v1006 v1003 rc1 v160 v100
      have v1307 : RowIncl (g (T e₀)) (g d) := rowLine n (R (R x)) (f (T (T y))) (g (T e₀)) (g d) nn fs aa0 v1183 v1189 v1159 v1007 v1195
      have v1308 : (g d) (R n) = 0 := RowIncl.forward v1307 (R n) v1207
      have v1309 : RowIncl (g (T d)) (g d) := rowLine (Z u) (R n) (f (T d)) (g (T d)) (g d) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1180 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v986 v1308 v1209
      have v1310 : (g d) = 0 := RowIncl.only v1309 n v362 v1159
      have v1311 : (g d) (Q (Q x)) = 0 := zeroRow (g d) (Q (Q x)) v1310
      have v1312 : (f d) n = 0 := Covers.forward v1101 (f d) v1108
      have v1314 : RowIncl (atState f n) (atState g (R n)) := rowLine d (T e₀) (atState g (Q (Q x))) (atState f n) (atState g (R n)) v1306 v1311 v1194 v1312 v1185 v1308 v1207 v1313
      have v1315 : (atState g (R n)) = 0 := RowIncl.only v1314 (T d) v711 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
      have v1316 : (g (H d)) (R n) = 0 := zeroRow (atState g (R n)) (H d) v1315
      have v1320 : Edit (Q (P x)) (Q (Z x)) (Q a₂) (b₂ x) := Edit.map v890 Q
      have v1327 : Edit (Q (P (Z x))) (Q (M (Z x))) (Q u) (v (Z x)) := Edit.map v1263 Q
      have v1328 : (k (S (H (T y)))) (Q u) = 0 := (bil (S (H (T y))) (Q u)).mpr (Or.inr v1064)
      have v1330 : (k (S (H (T y)))) (Q (P (Z x))) = 0 := Edit.left0 v1327 (k (S (H (T y)))) v1328 obs2u12
      have v1331 : (k (S d)) (Q (P (Z x))) = 0 := Edit.zeroOffset v1261 (atState k (Q (P (Z x)))) rt obs2d12 v1330
      have v1332 : (k (H y)) (Q (P (Z x))) = 0 := rankR0 (bil (S d) (Q (P (Z x)))) v1331 v1272
      have v1336 : Edit (Q (P (W x))) (Q (M (W x))) (Q u) (v (W x)) := Edit.map v1279 Q
      have v1350 : ((atState f (Q n)).comp T) (T e₀) = 0 := Covers.forward v1188 ((atState f (Q n)).comp T) (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)
      have v1351 : (f (T (S y))) (Q n) = 0 := zeroVec (T (S y)) (atState f (Q n)) cgtv
      have v1352 : RowIncl ((atState f (R n)).comp T) ((atState f (Q n)).comp T) := rowLine (T e₀) (S y) (atState k (Z x)) ((atState f (R n)).comp T) ((atState f (Q n)).comp T) v1199 v1200 gp2 v1201 v1202 v1350 v1351 v874
      have v1353 : ((atState f (Q n)).comp T) = 0 := RowIncl.only v1352 d (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0))
      have v1354 : ((atState f (Q n)).comp T) (T y) = 0 := zeroRow ((atState f (Q n)).comp T) (T y) v1353
      have v1357 : ((f (T (H (T y)))).comp Q) (P x) = 0 := zeroVec (P x) ((f (T (H (T y)))).comp Q) cdv
      have v1358 : ((f (T (H (T y)))).comp Q) (M x) = 0 := Edit.right0 v164 ((f (T (H (T y)))).comp Q) v408 v1357
      have v1359 : (f (T (H (T y)))) (Q (J x)) = 0 := Covers.forward v417 (f (T (H (T y)))) v1358
      have v1366 : (f (T d)) ≠ 0 := rowNonzero (f (T d)) (R n) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
      have v1377 : ((atState g (R n)).comp T) (H (H y)) = 0 := zeroRow ((atState g (R n)).comp T) (H (H y)) v1206
      have v1380 : Covers (J (P (R x))) (J n) := Covers.map v1101 J
      have v1384 : Covers n (P (R x)) := vecLine (Q (Q x)) (g (H (T y))) (f (T (T y))) n (P (R x)) v1098 bb0 v347 v1100 fs v1096 pa0 nn
      have v1385 : Covers (R n) (R (P (R x))) := Covers.map v1384 R
      have v1400 : Edit (H (T (S y))) (H (H (S y))) (H d) (r (S y)) := Edit.map v486 H
      have v1401 : ((atState g n).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g n).comp H) cgtv
      have v1402 : ((atState g (R (R x))).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g (R (R x))).comp H) cgtv
      have v1403 : RowIncl (g (T (T y))) (g (H (T (S y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (H (T (S y)))) nn fs aa0 gs aa1 v1401 v1402 v26
      have v1404 : ((atState g (Q (Q x))).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g (Q (Q x))).comp H) cgtv
      have v1405 : (g (H (T (S y)))) = 0 := RowIncl.only v1403 (Q (Q x)) bb1 v1404
      have v1406 : (g (H (T (S y)))) (Z u) = 0 := zeroRow (g (H (T (S y)))) (Z u) v1405
      have v1407 : (g (H d)) (Z u) = 0 := Edit.zeroOffset v1400 (atState g (Z u)) v694 v1406 v508
      have v1411 : (f (T e₀)) (Q (Q x)) = 0 := Covers.forward v1188 (atState f (Q (Q x))) bb0
      have v1412 : (f (T e₀)) ≠ 0 := rowNonzero (f (T e₀)) (R (R x)) v1198
      have v1418 : RowIncl (g (T e₀)) (g (H (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T e₀)) (g (H (T y))) nn fs aa0 v1183 v1189 v1100 v1006 v1195
      have v1419 : (g (H (T y))) (R n) = 0 := RowIncl.forward v1418 (R n) v1207
      have v1457 : ((f (H (T y))).comp Q) (P x) = 0 := zeroVec (P x) ((f (H (T y))).comp Q) cdv
      have v1458 : ((f (H (T y))).comp Q) u = 0 := Edit.zeroOffset v164 ((f (H (T y))).comp Q) qshift v1457 obsu10
      have v1459 : (f (H (T y))) (Q (R x)) = 0 := Edit.left0 v402 (f (H (T y))) v1458 qc0
      have v1460 : (k y) (Q (R x)) = 0 := Edit.left0 v402 (k y) v1219 v145
      have v1462 : Covers (Q u) (Q (R x)) := vecLine (R (J x)) (f (H (T y))) (k y) (Q u) (Q (R x)) rc0 v160 v77 v1458 v1219 v1459 v1460 v1461
      have v1463 : (g (T (T y))) (Q u) ≠ 0 := RowIncl.back v1099 (Q u) v1216
      have v1464 : (Q (R x)) = 0 := Covers.only v1462 (g (T (T y))) v1463 qa1
      by_cases ctb : β (T y) = 0
      · have v1476 : (f (H (T y))) (R (R x)) ≠ 0 := Covers.back v1299 (f (H (T y))) rc0
        have v1477 : (f (H (S y))) n = 0 := Covers.forward v1101 (f (H (S y))) v1221
        have v1478 : Covers d (H (S y)) := vecLine (T (T y)) (atState g (Q (Q x))) (atState f n) d (H (S y)) bb1 fs v1313 v1311 v1312 v1212 v1477 v1306
        have v1479 : (Z x) ≠ 0 := vecNonzero (Z x) (k (S y)) gp2
        have v1481 : Covers (S (T y)) (T (T y)) := Edit.eqBack v1243 ctb
        have v1483 : (f (T (T y))) (R (Z x)) = 0 := Covers.forward v1481 (atState f (R (Z x))) obs200
        have v1484 : (g d) (Q (Z x)) = 0 := zeroRow (g d) (Q (Z x)) v1310
        have v1486 : (g (T (T y))) (Q (Z x)) = 0 := Covers.forward v1481 (atState g (Q (Z x))) obs211
        have v1487 : (g (H (T y))) (Q (Z x)) = 0 := Edit.right0 v35 (atState g (Q (Z x))) v1484 v1486
        have v1488 : (g (H (T y))) (Q (R x)) = 0 := RowIncl.forward v1099 (Q (R x)) qa1
        have v1489 : Covers (T (T y)) (S (T y)) := Edit.eqForward v1243 ctb
        have v1490 : (g (S (T y))) n = 0 := Covers.forward v1489 (atState g n) gs
        have v1491 : (g (S (T y))) (R (R x)) = 0 := Covers.forward v1489 (atState g (R (R x))) aa1
        have v1492 : (g (S (T y))) (Q (Q x)) ≠ 0 := Covers.back v1481 (atState g (Q (Q x))) bb1
        have v1493 : (g (S (T y))) ≠ 0 := rowNonzero (g (S (T y))) (Q (Q x)) v1492
        have v1494 : RowIncl (g (S (T y))) (g (H e₀)) := rowLine n (R (R x)) (f (T (T y))) (g (S (T y))) (g (H e₀)) nn fs aa0 v1490 v1491 v1165 v1223 v1493
        have v1495 : (g (H e₀)) (Q (Z x)) = 0 := RowIncl.forward v1494 (Q (Z x)) obs211
        have v1496 : (f (S (T y))) n = 0 := Covers.forward v1489 (atState f n) fs
        have v1497 : (f (S (T y))) (Q (Q x)) = 0 := Covers.forward v1489 (atState f (Q (Q x))) bb0
        have v1498 : (f (S (T y))) (R (R x)) ≠ 0 := Covers.back v1481 (atState f (R (R x))) aa0
        have v1499 : (f (S (T y))) ≠ 0 := rowNonzero (f (S (T y))) (R (R x)) v1498
        have v1500 : RowIncl (f (S (T y))) (f (T e₀)) := rowLine n (Q (Q x)) (g (T (T y))) (f (S (T y))) (f (T e₀)) nn gs bb1 v1496 v1497 v1185 v1411 v1499
        have v1502 : (f (T e₀)) (Q (Z x)) = 0 := RowIncl.forward v1500 (Q (Z x)) obs210
        have v1503 : Covers (P (R x)) (Q (Z x)) := vecLine (Q (Q x)) (g (H e₀)) (f (T e₀)) (P (R x)) (Q (Z x)) v1213 v1411 v1412 v1164 v1184 v1495 v1502 c0dv
        have v1504 : (f (H (T y))) (Q (Z x)) = 0 := Covers.forward v1503 (f (H (T y))) v1109
        have v1505 : ((f (H (T y))).comp Q) (R x) = 0 := Edit.left0 v101 ((f (H (T y))).comp Q) v1458 qc0
        have v1507 : RowIncl ((g (H (T y))).comp Q) ((f (H (T y))).comp Q) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (H (T y))).comp Q) ((f (H (T y))).comp Q) v1479 v1483 aa0 v1487 v1488 v1504 v1505 v1506
        have v1508 : ((f (H (T y))).comp Q) = 0 := RowIncl.only v1507 (J x) qc1 qc0
        have v1509 : ((f (H (T y))).comp Q) n = 0 := zeroRow ((f (H (T y))).comp Q) n v1508
        have v1510 : (f d) (Q n) = 0 := Edit.zeroOffset v35 (atState f (Q n)) rt v1354 v1509
        have v1511 : RowIncl (f (T d)) (f d) := rowLine (Z u) (Q n) (g (T d)) (f (T d)) (f d) v1140 v1180 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1173 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1047 v1510 v1366
        have v1512 : (f d) = 0 := RowIncl.only v1511 n v711 v1312
        have v1513 : (f d) (R (R x)) = 0 := zeroRow (f d) (R (R x)) v1512
        have v1514 : (f (H (S y))) (R (R x)) = 0 := Covers.forward v1478 (atState f (R (R x))) v1513
        have v1515 : (f (H e₀)) (R (R x)) ≠ 0 := Edit.offset1 v1162 (atState f (R (R x))) v1476 v1514
        have v1517 : (g (H e₀)) (P (Z x)) = 0 := RowIncl.forward v1494 (P (Z x)) obs2d1
        have v1519 : (f (T e₀)) (P (Z x)) = 0 := RowIncl.forward v1500 (P (Z x)) obs2d0
        have v1522 : (f (H e₀)) n = 0 := Covers.forward v1101 (f (H e₀)) v1222
        have v1527 : ((atState f (Q n)).comp T) e₀ = 0 := zeroRow ((atState f (Q n)).comp T) e₀ v1353
        have v1528 : RowIncl (atState f n) (atState f (Q n)) := rowLine d (T e₀) (atState f (R (R x))) (atState f n) (atState f (Q n)) v1306 v1513 v1198 v1312 v1185 v1510 v1527 v1313
        have v1529 : (atState f (Q n)) = 0 := RowIncl.only v1528 (T d) v711 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0))
        have v1530 : (f e₀) (Q n) = 0 := zeroRow (atState f (Q n)) e₀ v1529
        have v1531 : (g (H d)) ≠ 0 := rowNonzero (g (H d)) n v1161
        have v1532 : RowIncl (g (H d)) (g (T d)) := rowLine (Z u) (R n) (f (T d)) (g (H d)) (g (T d)) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1407 v1316 v1180 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1531
        have v1533 : (g (H d)) (Q n) ≠ 0 := RowIncl.back v1532 (Q n) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
        have v1534 : RowIncl (g (T (H (S y)))) (g (H d)) := rowLine (Z u) (R n) (f (T d)) (g (T (H (S y)))) (g (H d)) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1134 v1407 v1316 v1137
        have v1535 : Covers n (P (Z x)) := vecLine (Q (Q x)) (g (H e₀)) (f (T e₀)) n (P (Z x)) v1213 v1411 v1412 v1165 v1185 v1517 v1519 nn
        have v1536 : ((g (T (H (S y)))).comp Z) (P (Z x)) = 0 := Covers.forward v1535 ((g (T (H (S y)))).comp Z) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1)
        have v1537 : ((g (T (H (S y)))).comp Z) (M (Z x)) = 0 := Edit.right0 v1263 ((g (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1536
        have v1538 : (g (H d)) (Z (M (Z x))) = 0 := RowIncl.forward v1534 (Z (M (Z x))) v1537
        have v1539 : (f (T (T (S y)))) (Z (M (Z x))) = 0 := zeroRow (f (T (T (S y)))) (Z (M (Z x))) v1171
        have v1540 : ((f (T (H (S y)))).comp Z) (P (Z x)) = 0 := Covers.forward v1535 ((f (T (H (S y)))).comp Z) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0)
        have v1541 : ((f (T (H (S y)))).comp Z) (M (Z x)) = 0 := Edit.right0 v1263 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1540
        have v1542 : (f (T d)) (Z (M (Z x))) = 0 := Edit.zeroOffset v691 (atState f (Z (M (Z x)))) v694 v1539 v1541
        have v1543 : (Z (M (Z x))) ≠ 0 := vecNonzero (Z (M (Z x))) (k (S (H (S y)))) obs2u22
        have v1544 : Covers (Z (M (Z x))) (Z u) := vecLine (Q n) (g (H d)) (f (T d)) (Z (M (Z x))) (Z u) v1533 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1366 v1538 v1542 v1407 v1173 v1543
        have v1545 : Edit (T (H (S y))) (S (H (S y))) e₀ (β (H (S y))) := sstep (H (S y))
        have v1546 : (k (T (H (S y)))) (Z (M (Z x))) = 0 := (bil (T (H (S y))) (Z (M (Z x)))).mpr (Or.inl (shiftE (S y) zg))
        have v1547 : β (H (S y)) ≠ 0 := Edit.scalar01 v1545 (atState k (Z (M (Z x)))) v1546 obs2u22
        have v1549 : (f e₀) (Z (M (Z x))) = 0 := Edit.zeroOffset v1545 (atState f (Z (M (Z x)))) v1547 v1541 obs2u20
        have v1550 : (f e₀) (Z u) = 0 := Covers.forward v1544 (f e₀) v1549
        have v1552 : ((atState f n).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f n).comp H) cgtv
        have v1584 : (f (T (T y))) (Q (Z x)) = 0 := Covers.forward v1481 (atState f (Q (Z x))) obs210
        have v1585 : RowIncl ((g (T (T y))).comp Q) ((f (T (T y))).comp Q) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) ((f (T (T y))).comp Q) v1479 v1483 aa0 v1486 qa1 v1584 qa0 v685
        have v1586 : ((f (T (T y))).comp Q) = 0 := RowIncl.only v1585 (Q x) bb1 bb0
        have v1603 : (f (H (H y))) n ≠ 0 := Edit.right1 v243 (atState f n) v1312 fN
        have v1607 : Edit (T (S y)) (S (S y)) e₀ (β (S y)) := sstep (S y)
        have v1608 : (k (T (S y))) (Z (Z x)) = 0 := (bil (T (S y)) (Z (Z x))).mpr (Or.inl (quietT (S y)))
        have v1609 : β (S y) ≠ 0 := Edit.scalar01 v1607 (atState k (Z (Z x))) v1608 obs222
        have v1610 : (f (T (S y))) (Z (Z x)) = 0 := zeroVec (T (S y)) (atState f (Z (Z x))) cgtv
        have v1612 : (f e₀) (Z (Z x)) = 0 := Edit.zeroOffset v1607 (atState f (Z (Z x))) v1609 v1610 obs220
        have v1616 : (f (H e₀)) ≠ 0 := rowNonzero (f (H e₀)) (R (R x)) v1515
        have v1617 : ((f (T (T y))).comp Q) (J x) = 0 := zeroRow ((f (T (T y))).comp Q) (J x) v1586
        have v1618 : (f d) (Q (J x)) = 0 := Edit.zeroOffset v35 (atState f (Q (J x))) rt v1617 qc0
        have v1619 : (f (T (S y))) (Q (J x)) = 0 := zeroVec (T (S y)) (atState f (Q (J x))) cgtv
        have v1620 : (f (T e₀)) (Q (J x)) = 0 := Edit.zeroOffset v477 (atState f (Q (J x))) by' v1617 v1619
        have v1621 : RowIncl (atState f (P (R x))) (atState f (Q (J x))) := rowLine d (T e₀) (atState f (R (R x))) (atState f (P (R x))) (atState f (Q (J x))) v1306 v1513 v1198 v1108 v1184 v1618 v1620 v1118
        have v1622 : (f (H e₀)) (Q (J x)) = 0 := RowIncl.forward v1621 (H e₀) v1222
        have v1633 : (g e₀) (R n) = 0 := zeroRow (atState g (R n)) e₀ v1315
        have v1635 : (g d) (Z (M (Z x))) = 0 := zeroRow (g d) (Z (M (Z x))) v1310
        have v1636 : (g (H (H (S y)))) (Z (M (Z x))) = 0 := Edit.right0 v487 (atState g (Z (M (Z x)))) v1635 v1537
        have v1637 : (g (H (H (S y)))) (R n) = 0 := zeroRow (atState g (R n)) (H (H (S y))) v1315
        have v1639 : (g e₀) (Z (M (Z x))) = 0 := Edit.zeroOffset v1545 (atState g (Z (M (Z x)))) v1547 v1537 obs2u21
        have v1641 : ((atState g n).comp H) ≠ 0 := rowNonzero ((atState g n).comp H) (H y) v1160
        have v1642 : RowIncl ((atState g n).comp H) ((atState f n).comp T) := rowLine (T y) e₀ (atState k x) ((atState g n).comp H) ((atState f n).comp T) v1640 v471 v465 v1100 v1165 fs v1185 v1641
        have v1643 : ((atState g n).comp H) d ≠ 0 := RowIncl.back v1642 d v711
        have v1644 : ((atState g n).comp H) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState g n).comp H) v694 v1643 v1401
        have v1645 : (g (H (H (S y)))) ≠ 0 := rowNonzero (g (H (H (S y)))) n v1644
        have v1646 : RowIncl (g (H (H (S y)))) (g e₀) := rowLine (Z (M (Z x))) (R n) (f (T d)) (g (H (H (S y)))) (g e₀) v1543 v1542 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1636 v1637 v1639 v1633 v1645
        have v1647 : (g e₀) (Z u) = 0 := RowIncl.forward v1646 (Z u) v508
        have v1719 : (R (P x)) = 0 := zeroImage R (P x) cdv
        have v1720 : (f (S (T y))) (R (P x)) = 0 := zeroVec (R (P x)) (f (S (T y))) v1719
        have v1721 : (f (S (T y))) (R a₂) = 0 := Edit.zeroOffset v1237 (f (S (T y))) v1239 v1720 obs200
        have v1722 : (f (T (T y))) (R a₂) = 0 := Covers.forward v1481 (atState f (R a₂)) v1721
        have v1723 : (Q (P x)) = 0 := zeroImage Q (P x) cdv
        have v1724 : (g (S (T y))) (Q (P x)) = 0 := zeroVec (Q (P x)) (g (S (T y))) v1723
        have v1725 : (g (S (T y))) (Q a₂) = 0 := Edit.zeroOffset v1320 (g (S (T y))) v1239 v1724 obs211
        have v1726 : (g (T (T y))) (Q a₂) = 0 := Covers.forward v1481 (atState g (Q a₂)) v1725
        have v1727 : Covers (Z x) a₂ := vecLine (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) (Z x) a₂ aa0 qa1 v685 v1483 v1486 v1722 v1726 v1479
        have v1728 : Covers (Z (Z x)) (Z a₂) := Covers.map v1727 Z
        have v1738 : (f (T (S y))) (Z a₂) = 0 := zeroVec (T (S y)) (atState f (Z a₂)) cgtv
        have v1739 : (f (S (S y))) (Z (P x)) = 0 := zeroVec (Z (P x)) (f (S (S y))) v1258
        have v1740 : (f (S (S y))) (Z a₂) = 0 := Edit.zeroOffset v1257 (f (S (S y))) v1239 v1739 obs220
        have v1741 : (f e₀) (Z a₂) = 0 := Edit.zeroOffset v1607 (atState f (Z a₂)) v1609 v1738 v1740
        by_cases c2dv : (P (Z x)) = 0
        · have v1761 : Edit (T (H (W' y))) (S (H (W' y))) e₀ (β (H (W' y))) := sstep (H (W' y))
          have v1763 : (k (S (H y))) (P (Z x)) = 0 := zeroVec (P (Z x)) (k (S (H y))) c2dv
          have v1765 : v (Z x) ≠ 0 := Edit.scalar01 v1263 (k (S (H y))) v1763 obs2u2
          have v1766 : (f d) (W u) = 0 := zeroRow (f d) (W u) v1512
          have v1767 : ((f (T (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (W' y))).comp W) noJ
          have v1768 : ((f (H (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (W' y))).comp W) noJ
          have v1769 : (f d) (W (P (J x))) = 0 := Edit.zeroOffset v46 (atState f (W (P (J x)))) re v1767 v1768
          have v1770 : ((f (T (H (W' y)))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (H (W' y)))).comp W) noJ
          have v1771 : (f (H (H (W' y)))) (W (P (J x))) = 0 := Edit.right0 v987 (atState f (W (P (J x)))) v1769 v1770
          have v1773 : (f (H (H (W' y)))) (W u) ≠ 0 := Edit.offset0 v990 (f (H (H (W' y)))) v1771 obsjuw0
          have v1774 : (f (T (H (W' y)))) (W u) ≠ 0 := Edit.left1 v987 (atState f (W u)) v1766 v1773
          have v1775 : ((f (T (H (W' y)))).comp W) (P (Z x)) = 0 := zeroVec (P (Z x)) ((f (T (H (W' y)))).comp W) c2dv
          have v1776 : ((f (T (H (W' y)))).comp W) (M (Z x)) ≠ 0 := Edit.rightHit v1263 ((f (T (H (W' y)))).comp W) v1765 v1774 v1775
          have v1778 : (f e₀) (W (M (Z x))) ≠ 0 := Edit.offset1 v1761 (atState f (W (M (Z x)))) v1776 obs2uw0
          have v1779 : (f e₀) ≠ 0 := rowNonzero (f e₀) (W (M (Z x))) v1778
          have v1780 : RowIncl (f e₀) (f (T d)) := rowLine (Z u) (Q n) (g (T d)) (f e₀) (f (T d)) v1140 v1180 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1550 v1530 v1173 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1779
          have v1781 : (f e₀) n ≠ 0 := RowIncl.back v1780 n v711
          have v1782 : ((k (H y)).comp Z) (P x) = 0 := zeroVec (P x) ((k (H y)).comp Z) cdv
          have v1783 : (k (H y)) (Z (Z x)) ≠ 0 := rankR1 (bil (S (S y)) (Z (Z x))) obs222
          have v1784 : ((k (H y)).comp Z) a₂ ≠ 0 := Edit.offset0 v890 ((k (H y)).comp Z) v1782 v1783
          have v1785 : (Z a₂) ≠ 0 := vecNonzero (Z a₂) (k (H y)) v1784
          have v1786 : (g (S (S y))) (Z u) = 0 := Edit.right0 v1607 (atState g (Z u)) v1647 v1086
          have v1787 : (g (S (S y))) (R n) = 0 := zeroRow (atState g (R n)) (S (S y)) v1315
          have v1789 : ((g (T (H (W' y)))).comp W) (P (R x)) ≠ 0 := Covers.back v1101 ((g (T (H (W' y)))).comp W) (fun e => gN ((axisB ((g (T (H (W' y)))).comp W) wma1 wmb1).mp e))
          have v1790 : ((g (T (H (W' y)))).comp W) u ≠ 0 := Edit.offset1 v60 ((g (T (H (W' y)))).comp W) v1789 wma1
          have v1791 : ((g (T (H (W' y)))).comp W) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (T (H (W' y)))).comp W) c2dv
          have v1792 : ((g (T (H (W' y)))).comp W) (M (Z x)) ≠ 0 := Edit.rightHit v1263 ((g (T (H (W' y)))).comp W) v1765 v1790 v1791
          have v1794 : (g e₀) (W (M (Z x))) ≠ 0 := Edit.offset1 v1761 (atState g (W (M (Z x)))) v1792 obs2uw1
          have v1795 : (g (T (S y))) (W (M (Z x))) = 0 := zeroVec (T (S y)) (atState g (W (M (Z x)))) cgtv
          have v1796 : (g (S (S y))) (W (M (Z x))) ≠ 0 := Edit.rightHit v1607 (atState g (W (M (Z x)))) v1609 v1794 v1795
          have v1797 : (g (S (S y))) ≠ 0 := rowNonzero (g (S (S y))) (W (M (Z x))) v1796
          have v1798 : RowIncl (g (S (S y))) (g (T d)) := rowLine (Z u) (R n) (f (T d)) (g (S (S y))) (g (T d)) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1786 v1787 v1180 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1797
          have v1799 : (g (S (S y))) (Z (P x)) = 0 := zeroVec (Z (P x)) (g (S (S y))) v1258
          have v1800 : (g (S (S y))) (Z a₂) = 0 := Edit.zeroOffset v1257 (g (S (S y))) v1239 v1799 obs221
          have v1801 : (g (T d)) (Z a₂) = 0 := RowIncl.forward v1798 (Z a₂) v1800
          have v1802 : (f (S y)) (P x) = 0 := zeroVec (P x) (f (S y)) cdv
          have v1804 : (f (S y)) a₂ = 0 := Edit.zeroOffset v890 (f (S y)) v1239 v1802 obs20
          have v1805 : (f (S y)) (P (Z x)) = 0 := zeroVec (P (Z x)) (f (S y)) c2dv
          have v1806 : (f (S y)) (Z (Z x)) = 0 := Edit.right0 v1260 (f (S y)) v1804 v1805
          have v1807 : (f (T y)) (Z (Z x)) = 0 := Edit.left0 v476 (atState f (Z (Z x))) v1612 v1806
          have v1808 : (f (T y)) (Z a₂) = 0 := Covers.forward v1728 (f (T y)) v1807
          have v1809 : ((atState f (Q n)).comp T) y = 0 := zeroRow ((atState f (Q n)).comp T) y v1353
          have v1810 : RowIncl (f (T y)) (f e₀) := rowLine (Z a₂) (Q n) (g (T d)) (f (T y)) (f e₀) v1785 v1801 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1808 v1809 v1741 v1530 v518
          have v1811 : (f e₀) (Q x) = 0 := RowIncl.forward v1810 (Q x) b0
          have v1812 : ((f (T (T y))).comp Q) x = 0 := zeroRow ((f (T (T y))).comp Q) x v1586
          have v1813 : ((f (H (T y))).comp Q) x = 0 := zeroRow ((f (H (T y))).comp Q) x v1508
          have v1814 : (f d) (Q x) = 0 := Edit.zeroOffset v35 (atState f (Q x)) rt v1812 v1813
          have v1815 : (f (T (S y))) (Q x) = 0 := zeroVec (T (S y)) (atState f (Q x)) cgtv
          have v1816 : (f (T e₀)) (Q x) = 0 := Edit.zeroOffset v477 (atState f (Q x)) by' v1812 v1815
          have v1817 : RowIncl (atState f (P (R x))) (atState f (Q x)) := rowLine d (T e₀) (atState f (R (R x))) (atState f (P (R x))) (atState f (Q x)) v1306 v1513 v1198 v1108 v1184 v1814 v1816 v1118
          have v1818 : (f (H e₀)) (Q x) = 0 := RowIncl.forward v1817 (H e₀) v1222
          have v1819 : (S y) ≠ 0 := vecNonzero (S y) (atState k (Z x)) gp2
          have v1820 : (f (T (S y))) (R u) = 0 := zeroVec (T (S y)) (atState f (R u)) cgtv
          have v1821 : Covers (R u) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R u) (R (R x)) qc1 v145 v77 v1005 v1002 v1006 v1003 v237
          have v1822 : (f (T (T y))) (R u) ≠ 0 := Covers.back v1821 (f (T (T y))) aa0
          have v1823 : (f (T e₀)) (R u) ≠ 0 := Edit.offset1 v477 (atState f (R u)) v1822 v1820
          have v1824 : (f (S (S y))) (Z u) = 0 := Edit.right0 v1607 (atState f (Z u)) v1550 v1051
          have v1825 : (f (S (S y))) (Q n) = 0 := zeroRow (atState f (Q n)) (S (S y)) v1529
          have v1826 : (f (H (H (S y)))) (Q n) = 0 := zeroRow (atState f (Q n)) (H (H (S y))) v1529
          have v1827 : (f (T (S y))) (W (M (Z x))) = 0 := zeroVec (T (S y)) (atState f (W (M (Z x)))) cgtv
          have v1828 : (f (S (S y))) (W (M (Z x))) ≠ 0 := Edit.rightHit v1607 (atState f (W (M (Z x)))) v1609 v1778 v1827
          have v1829 : (f (S (S y))) ≠ 0 := rowNonzero (f (S (S y))) (W (M (Z x))) v1828
          have v1830 : RowIncl (f (S (S y))) (f (H (H (S y)))) := rowLine (Z u) (Q n) (g (T d)) (f (S (S y))) (f (H (H (S y)))) v1140 v1180 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1824 v1825 v1046 v1826 v1829
          have v1831 : (f (H (H (S y)))) (Z a₂) = 0 := RowIncl.forward v1830 (Z a₂) v1740
          have v1832 : (f (S y)) (Z a₂) = 0 := Covers.forward v1728 (f (S y)) v1806
          have v1833 : (f (S y)) (Q n) = 0 := zeroRow (atState f (Q n)) (S y) v1529
          have v1834 : ((atState f n).comp H) ≠ 0 := rowNonzero ((atState f n).comp H) (H y) v1603
          have v1835 : RowIncl ((atState f n).comp H) ((atState f n).comp T) := rowLine (T y) e₀ (atState k x) ((atState f n).comp H) ((atState f n).comp T) v1640 v471 v465 v1110 v1522 fs v1185 v1834
          have v1836 : ((atState f n).comp H) d ≠ 0 := RowIncl.back v1835 d v711
          have v1837 : ((atState f n).comp H) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState f n).comp H) v694 v1836 v1552
          have v1838 : (f (H (H (S y)))) ≠ 0 := rowNonzero (f (H (H (S y)))) n v1837
          have v1839 : RowIncl (f (H (H (S y)))) (f (S y)) := rowLine (Z a₂) (Q n) (g (T d)) (f (H (H (S y)))) (f (S y)) v1785 v1801 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1831 v1826 v1832 v1833 v1838
          have v1840 : (f (S y)) (Z u) = 0 := RowIncl.forward v1839 (Z u) v1046
          have v1841 : RowIncl ((atState f n).comp T) (atState f (Z u)) := rowLine (S y) e₀ ((atState f (R u)).comp T) ((atState f n).comp T) (atState f (Z u)) v1819 v1820 v1823 v1129 v1185 v1840 v1550 v795
          have v1842 : (atState f (Z u)) = 0 := RowIncl.only v1841 d v711 v1047
          have v1843 : (f (H e₀)) (Z u) = 0 := zeroRow (atState f (Z u)) (H e₀) v1842
          have v1844 : Covers (Q x) (Z u) := vecLine n (f e₀) (f (H e₀)) (Q x) (Z u) v1781 v1522 v1616 v1811 v1818 v1550 v1843 v369
          have v1845 : (k y) (Q x) ≠ 0 := Covers.back v1844 (k y) v984
          have v1847 : (f d) (R u) = 0 := zeroRow (f d) (R u) v1512
          have v1848 : (f (T (H (T y)))) (R u) ≠ 0 := Edit.left1 v1439 (atState f (R u)) v1847 v236
          have v1849 : ((f (T (H (T y)))).comp R) (P (Z x)) = 0 := zeroVec (P (Z x)) ((f (T (H (T y)))).comp R) c2dv
          have v1850 : ((f (T (H (T y)))).comp R) (M (Z x)) ≠ 0 := Edit.rightHit v1263 ((f (T (H (T y)))).comp R) v1765 v1848 v1849
          have v1852 : β (H (T y)) ≠ 0 := Edit.scalar10 v1846 (atState f (R (M (Z x)))) v1850 obs2u00
          have v1853 : ((f (T (T y))).comp Q) (P (Z x)) = 0 := Covers.forward v1535 ((f (T (T y))).comp Q) v1354
          have v1854 : ((f (H (T y))).comp Q) (P (Z x)) = 0 := zeroRow ((f (H (T y))).comp Q) (P (Z x)) v1508
          have v1855 : (f d) (Q (P (Z x))) = 0 := Edit.zeroOffset v35 (atState f (Q (P (Z x)))) rt v1853 v1854
          have v1856 : (f (T (S y))) (Q (P (Z x))) = 0 := zeroVec (T (S y)) (atState f (Q (P (Z x)))) cgtv
          have v1857 : (f (T e₀)) (Q (P (Z x))) = 0 := Edit.zeroOffset v477 (atState f (Q (P (Z x)))) by' v1853 v1856
          have v1858 : RowIncl (atState f n) (atState f (Q (P (Z x)))) := rowLine d (T e₀) (atState f (R (R x))) (atState f n) (atState f (Q (P (Z x)))) v1306 v1513 v1198 v1312 v1185 v1855 v1857 v1313
          have v1859 : ((atState f (Q n)).comp T) (H y) = 0 := zeroRow ((atState f (Q n)).comp T) (H y) v1353
          have v1860 : ((f (T (H y))).comp Q) (P (Z x)) = 0 := Covers.forward v1535 ((f (T (H y))).comp Q) v1859
          have v1861 : (atState f (Q (P (Z x)))) = 0 := RowIncl.only v1858 (T (H y)) fN v1860
          have v1862 : (f (S (H (T y)))) (Q (P (Z x))) = 0 := zeroRow (atState f (Q (P (Z x)))) (S (H (T y))) v1861
          have v1864 : (f (S (H (T y)))) (Q u) = 0 := Edit.zeroOffset v1327 (f (S (H (T y)))) v1765 v1862 obs2u10
          have v1865 : (f (S (H (T y)))) (Q (R x)) = 0 := zeroVec (Q (R x)) (f (S (H (T y)))) v1464
          have v1866 : (f (S (H (T y)))) (Q (J x)) = 0 := Edit.right0 v402 (f (S (H (T y)))) v1864 v1865
          have v1867 : (f e₀) (Q (J x)) = 0 := Edit.zeroOffset v1846 (atState f (Q (J x))) v1852 v1359 v1866
          have v1868 : Covers (Q (J x)) (Q x) := vecLine n (f e₀) (f (H e₀)) (Q (J x)) (Q x) v1781 v1522 v1616 v1867 v1622 v1811 v1818 v1362
          have v1869 : (k y) (Q x) = 0 := Covers.forward v1868 (k y) v145
          exact (v1845 v1869)
        have v109 : Edit (Q (P (R x))) (L' (P (R x))) u₁ (v₁ (P (R x))) := lstep (P (R x))
        have v1520 : Covers (P (R x)) (P (Z x)) := vecLine (Q (Q x)) (g (H e₀)) (f (T e₀)) (P (R x)) (P (Z x)) v1213 v1411 v1412 v1164 v1184 v1517 v1519 c0dv
        have v1521 : (f (H e₀)) (P (Z x)) = 0 := Covers.forward v1520 (f (H e₀)) v1222
        have v1524 : Covers (P (Z x)) n := vecLine (R (R x)) (f (H e₀)) (g (H e₀)) (P (Z x)) n v1515 v1223 v1214 v1521 v1517 v1522 v1165 c2dv
        have v1525 : Covers (Q (P (Z x))) (Q n) := Covers.map v1524 Q
        have v1526 : (k (H y)) (Q n) = 0 := Covers.forward v1525 (k (H y)) v1332
        have v1551 : (f (H d)) (Q n) = 0 := zeroRow (atState f (Q n)) (H d) v1529
        have v1553 : ((atState f (R (R x))).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f (R (R x))).comp H) cgtv
        have v1554 : RowIncl (g (T (T y))) (f (H (T (S y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (f (H (T (S y)))) nn fs aa0 gs aa1 v1552 v1553 v26
        have v1555 : ((atState f (Q (Q x))).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f (Q (Q x))).comp H) cgtv
        have v1556 : (f (H (T (S y)))) = 0 := RowIncl.only v1554 (Q (Q x)) bb1 v1555
        have v1557 : (f (H (T (S y)))) (Z u) = 0 := zeroRow (f (H (T (S y)))) (Z u) v1556
        have v1558 : (f (H d)) (Z u) = 0 := Edit.zeroOffset v1400 (atState f (Z u)) v694 v1557 v1046
        have v1559 : Edit (T (H (H y))) (S (H (H y))) e₀ (β (H (H y))) := sstep (H (H y))
        have v1560 : Covers (Q n) (Q (P (R x))) := Covers.map v1384 Q
        have v1561 : ((atState f (Q n)).comp T) (H (H y)) = 0 := zeroRow ((atState f (Q n)).comp T) (H (H y)) v1353
        have v1562 : (f (T (H (H y)))) (Q (P (R x))) = 0 := Covers.forward v1560 (f (T (H (H y)))) v1561
        have v1563 : Covers (L' (P (R x))) (L' n) := Covers.map v1101 L'
        have v1565 : (f (T (H (H y)))) (L' (P (R x))) ≠ 0 := Covers.back v1563 (f (T (H (H y)))) (fun e => fN ((axisR ((f (T (H (H y)))).comp L') lma0 lmb0).mp e))
        have v1566 : (f (T (H (H y)))) u₁ ≠ 0 := Edit.offset0 v109 (f (T (H (H y)))) v1562 v1565
        have v1567 : Edit (Q (M (Z x))) (L' (M (Z x))) u₁ (v₁ (M (Z x))) := lstep (M (Z x))
        have v1568 : (k (S (T (T y)))) (Q u) = 0 := (bil (S (T (T y))) (Q u)).mpr (Or.inr v1064)
        have v1569 : (k (S (T (T y)))) (Q (M (Z x))) = 0 := Edit.right0 v1327 (k (S (T (T y)))) v1568 obs2d12
        have v1570 : (k (S d)) (Q (M (Z x))) = 0 := Edit.zeroOffset v1261 (atState k (Q (M (Z x)))) rt v1569 obs2u12
        have v1571 : (k (H y)) (Q (M (Z x))) = 0 := rankR0 (bil (S d) (Q (M (Z x)))) v1570 v1272
        have v1572 : (k (S (H (H y)))) (Q (M (Z x))) = 0 := (bil (S (H (H y))) (Q (M (Z x)))).mpr (Or.inr v1571)
        have v1574 : v₁ (M (Z x)) ≠ 0 := Edit.scalar01 v1567 (k (S (H (H y)))) v1572 obs2ul2
        have v1575 : (k (W' (W' y))) (R u) = 0 := (bil (W' (W' y)) (R u)).mpr (Or.inr v1001)
        have v1576 : (k (W' (W' y))) (R (J x)) = 0 := (bil (W' (W' y)) (R (J x))).mpr (Or.inr v106)
        have v1577 : (k (W' (W' y))) (R (R x)) = 0 := Edit.left0 v102 (k (W' (W' y))) v1575 v1576
        have v1580 : RowIncl (atState f (P (R x))) (atState f (Q n)) := rowLine d (T e₀) (atState f (R (R x))) (atState f (P (R x))) (atState f (Q n)) v1306 v1513 v1198 v1108 v1184 v1510 v1527 v1118
        have v1581 : (f (H e₀)) (Q n) = 0 := RowIncl.forward v1580 (H e₀) v1222
        have v1582 : (k (W' (W' y))) (Q (P (Z x))) = 0 := (bil (W' (W' y)) (Q (P (Z x)))).mpr (Or.inr v1332)
        have v1583 : (k (W' (W' y))) (Q n) = 0 := Covers.forward v1525 (k (W' (W' y))) v1582
        have v1587 : ((f (T (T y))).comp Q) (M (Z x)) = 0 := zeroRow ((f (T (T y))).comp Q) (M (Z x)) v1586
        have v1588 : ((f (H (T y))).comp Q) (M (Z x)) = 0 := zeroRow ((f (H (T y))).comp Q) (M (Z x)) v1508
        have v1589 : (f d) (Q (M (Z x))) = 0 := Edit.zeroOffset v35 (atState f (Q (M (Z x)))) rt v1587 v1588
        have v1590 : (f (T (S y))) (Q (M (Z x))) = 0 := zeroVec (T (S y)) (atState f (Q (M (Z x)))) cgtv
        have v1591 : (f (T e₀)) (Q (M (Z x))) = 0 := Edit.zeroOffset v477 (atState f (Q (M (Z x)))) by' v1587 v1590
        have v1592 : RowIncl (atState f (P (R x))) (atState f (Q (M (Z x)))) := rowLine d (T e₀) (atState f (R (R x))) (atState f (P (R x))) (atState f (Q (M (Z x)))) v1306 v1513 v1198 v1108 v1184 v1589 v1591 v1118
        have v1593 : (f (H e₀)) (Q (M (Z x))) = 0 := RowIncl.forward v1592 (H e₀) v1222
        have v1594 : (k (W' (W' y))) (Q (M (Z x))) = 0 := (bil (W' (W' y)) (Q (M (Z x)))).mpr (Or.inr v1571)
        have v1595 : Covers (Q n) (Q (M (Z x))) := vecLine (R (R x)) (f (H e₀)) (k (W' (W' y))) (Q n) (Q (M (Z x))) v1515 v1577 v1579 v1581 v1583 v1593 v1594 v1318
        have v1596 : (f (S (H (H y)))) (Q n) = 0 := zeroRow (atState f (Q n)) (S (H (H y))) v1529
        have v1597 : (f (S (H (H y)))) (Q (M (Z x))) = 0 := Covers.forward v1595 (f (S (H (H y)))) v1596
        have v1599 : (f (S (H (H y)))) u₁ = 0 := Edit.zeroOffset v1567 (f (S (H (H y)))) v1574 v1597 obs2ul0
        have v1600 : (f e₀) u₁ ≠ 0 := Edit.offset1 v1559 (atState f u₁) v1566 v1599
        have v1601 : (f e₀) ≠ 0 := rowNonzero (f e₀) u₁ v1600
        have v1602 : RowIncl (f e₀) (f (H d)) := rowLine (Q n) (Z u) (k (H y)) (f e₀) (f (H d)) v1318 v1526 uz v1530 v1550 v1551 v1558 v1601
        have v1604 : (f (H d)) n ≠ 0 := Edit.offset0 v1157 (atState f n) v1110 v1603
        have v1605 : (f (H d)) (P (Z x)) ≠ 0 := Covers.back v1524 (f (H d)) v1604
        have v1606 : (f e₀) (P (Z x)) ≠ 0 := RowIncl.back v1602 (P (Z x)) v1605
        have v1613 : (f e₀) a₂ ≠ 0 := Edit.offset1 v1260 (f e₀) v1606 v1612
        have v1614 : RowIncl (f e₀) (f (T d)) := rowLine (Q n) (Z u) (k (H y)) (f e₀) (f (T d)) v1318 v1526 uz v1530 v1550 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1173 v1601
        have v1615 : (f e₀) n ≠ 0 := RowIncl.back v1614 n v711
        have v1624 : Covers (Q n) (Q (J x)) := vecLine (R (R x)) (f (H e₀)) (k (W' (W' y))) (Q n) (Q (J x)) v1515 v1577 v1579 v1581 v1583 v1622 v1623 v1318
        have v1625 : (f e₀) (Q (J x)) = 0 := Covers.forward v1624 (f e₀) v1530
        have v1626 : (Z (Z x)) ≠ 0 := vecNonzero (Z (Z x)) (k (S (S y))) obs222
        have v1627 : (k (H y)) (R (R x)) = 0 := Edit.left0 v102 (k (H y)) v1001 v106
        have v1628 : (k (W' (W' y))) (Q u) = 0 := (bil (W' (W' y)) (Q u)).mpr (Or.inr v1064)
        have v1629 : Covers (R (P (Z x))) (R n) := Covers.map v1524 R
        have v1630 : (k (W' (W' y))) (R (P (Z x))) = 0 := (bil (W' (W' y)) (R (P (Z x)))).mpr (Or.inr v1273)
        have v1631 : (k (W' (W' y))) (R n) = 0 := Covers.forward v1629 (k (W' (W' y))) v1630
        have v1632 : Covers (R n) (R (R x)) := vecLine (Q u) (g (H e₀)) (k (W' (W' y))) (R n) (R (R x)) v1218 v1628 v1579 v1225 v1631 v1223 v1577 v1304
        have v1634 : (g e₀) (R (R x)) = 0 := Covers.forward v1632 (g e₀) v1633
        have v1648 : (g (T d)) (R (R x)) = 0 := Covers.forward v1632 (g (T d)) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
        have v1649 : (g (T (H (H y)))) (R (P (R x))) = 0 := Covers.forward v1385 (g (T (H (H y)))) v1377
        have v1651 : (g (T (H (H y)))) (J (P (R x))) ≠ 0 := Covers.back v1380 (g (T (H (H y)))) (fun e => gN ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mp e))
        have v1652 : (g (T (H (H y)))) u ≠ 0 := Edit.offset0 v308 (g (T (H (H y)))) v1649 v1651
        have v1654 : (k (S (T (T y)))) (R u) = 0 := (bil (S (T (T y))) (R u)).mpr (Or.inr v1001)
        have v1655 : (k (S (T (T y)))) (R (M (Z x))) = 0 := Edit.right0 v1264 (k (S (T (T y)))) v1654 obs2d02
        have v1656 : (k (S d)) (R (M (Z x))) = 0 := Edit.zeroOffset v1261 (atState k (R (M (Z x)))) rt v1655 obs2u02
        have v1657 : (k (H y)) (R (M (Z x))) = 0 := rankR0 (bil (S d) (R (M (Z x)))) v1656 v1272
        have v1658 : (k (S (H (H y)))) (R (M (Z x))) = 0 := (bil (S (H (H y))) (R (M (Z x)))).mpr (Or.inr v1657)
        have v1660 : v₀ (M (Z x)) ≠ 0 := Edit.scalar01 v1653 (k (S (H (H y)))) v1658 obs2uj2
        have v1661 : ((g (H (T y))).comp R) (P (Z x)) = 0 := Covers.forward v1535 ((g (H (T y))).comp R) v1419
        have v1662 : ((g (H (T y))).comp R) (M (Z x)) = 0 := Edit.right0 v1263 ((g (H (T y))).comp R) v1005 v1661
        have v1663 : (g (H (S y))) (R (M (Z x))) = 0 := zeroRow (g (H (S y))) (R (M (Z x))) v1211
        have v1664 : (g (H e₀)) (R (M (Z x))) = 0 := Edit.zeroOffset v1162 (atState g (R (M (Z x)))) by' v1662 v1663
        have v1665 : (k (W' (W' y))) (R (M (Z x))) = 0 := (bil (W' (W' y)) (R (M (Z x)))).mpr (Or.inr v1657)
        have v1666 : Covers (R n) (R (M (Z x))) := vecLine (Q u) (g (H e₀)) (k (W' (W' y))) (R n) (R (M (Z x))) v1218 v1628 v1579 v1225 v1631 v1664 v1665 v1304
        have v1667 : (g (S (H (H y)))) (R n) = 0 := zeroRow (atState g (R n)) (S (H (H y))) v1315
        have v1668 : (g (S (H (H y)))) (R (M (Z x))) = 0 := Covers.forward v1666 (g (S (H (H y)))) v1667
        have v1670 : (g (S (H (H y)))) u = 0 := Edit.zeroOffset v1653 (g (S (H (H y)))) v1660 v1668 obs2uj1
        have v1671 : (g e₀) u ≠ 0 := Edit.offset1 v1559 (atState g u) v1652 v1670
        have v1672 : (g e₀) ≠ 0 := rowNonzero (g e₀) u v1671
        have v1673 : RowIncl (g e₀) (g (T d)) := rowLine (R (R x)) (Z u) (k (H y)) (g e₀) (g (T d)) v100 v1627 uz v1634 v1647 v1648 v1180 v1672
        have v1674 : (g (T (S y))) (Z (Z x)) = 0 := zeroVec (T (S y)) (atState g (Z (Z x))) cgtv
        have v1676 : (g e₀) (Z (Z x)) = 0 := Edit.zeroOffset v1607 (atState g (Z (Z x))) v1609 v1674 obs221
        have v1677 : (g (T d)) (Z (Z x)) = 0 := RowIncl.forward v1673 (Z (Z x)) v1676
        have v1678 : Edit (S (S y)) (W' (S y)) e₁ (r (S y)) := wstep (S y)
        have v1679 : Edit (H (S y)) (W' (S y)) e₀ (r₂ (S y)) := wbaseR (S y)
        have v1680 : (f (H (S y))) (P (Z x)) = 0 := Covers.forward v1520 (f (H (S y))) v1221
        have v1681 : (f (H (S y))) (Z (Z x)) = 0 := Edit.right0 v1260 (f (H (S y))) v1104 v1680
        have v1682 : (f (W' (S y))) (Z (Z x)) = 0 := Edit.right0 v1679 (atState f (Z (Z x))) v1612 v1681
        have v1683 : (f e₁) (Z (Z x)) = 0 := Edit.zeroOffset v1678 (atState f (Z (Z x))) v694 obs220 v1682
        have v1684 : (f e₁) (Q n) = 0 := zeroRow (atState f (Q n)) e₁ v1529
        have v1685 : Edit (S (H (H y))) (W' (H (H y))) e₁ (r (H (H y))) := wstep (H (H y))
        have v1686 : Edit (Q (M (W x))) (L' (M (W x))) u₁ (v₁ (M (W x))) := lstep (M (W x))
        have v1687 : ((f (T (T y))).comp Q) (M (W x)) = 0 := zeroRow ((f (T (T y))).comp Q) (M (W x)) v1586
        have v1688 : ((f (H (T y))).comp Q) (M (W x)) = 0 := zeroRow ((f (H (T y))).comp Q) (M (W x)) v1508
        have v1689 : (f d) (Q (M (W x))) = 0 := Edit.zeroOffset v35 (atState f (Q (M (W x)))) rt v1687 v1688
        have v1690 : (f (T (S y))) (Q (M (W x))) = 0 := zeroVec (T (S y)) (atState f (Q (M (W x)))) cgtv
        have v1691 : (f (T e₀)) (Q (M (W x))) = 0 := Edit.zeroOffset v477 (atState f (Q (M (W x)))) by' v1687 v1690
        have v1692 : RowIncl (atState f (P (R x))) (atState f (Q (M (W x)))) := rowLine d (T e₀) (atState f (R (R x))) (atState f (P (R x))) (atState f (Q (M (W x)))) v1306 v1513 v1198 v1108 v1184 v1689 v1691 v1118
        have v1693 : (f (H e₀)) (Q (M (W x))) = 0 := RowIncl.forward v1692 (H e₀) v1222
        have v1694 : (k (W' (T (T y)))) (Q u) = 0 := (bil (W' (T (T y))) (Q u)).mpr (Or.inr v1064)
        have v1695 : (k (W' (T (T y)))) (Q (M (W x))) = 0 := Edit.right0 v1336 (k (W' (T (T y)))) v1694 obswd12
        have v1696 : (k (W' d)) (Q (M (W x))) = 0 := Edit.zeroOffset v1277 (atState k (Q (M (W x)))) rt v1695 obswu12
        have v1697 : (k (H y)) (Q (M (W x))) = 0 := rankR0 (bil (W' d) (Q (M (W x)))) v1696 v1288
        have v1698 : (k (W' (W' y))) (Q (M (W x))) = 0 := (bil (W' (W' y)) (Q (M (W x)))).mpr (Or.inr v1697)
        have v1699 : Covers (Q n) (Q (M (W x))) := vecLine (R (R x)) (f (H e₀)) (k (W' (W' y))) (Q n) (Q (M (W x))) v1515 v1577 v1579 v1581 v1583 v1693 v1698 v1318
        have v1700 : (f (W' (H (H y)))) (Q n) = 0 := zeroRow (atState f (Q n)) (W' (H (H y))) v1529
        have v1701 : (f (W' (H (H y)))) (Q (M (W x))) = 0 := Covers.forward v1699 (f (W' (H (H y)))) v1700
        have v1703 : (f (W' (H (H y)))) u₁ ≠ 0 := Edit.offset0 v1686 (f (W' (H (H y)))) v1701 obswul0
        have v1704 : (f e₁) u₁ ≠ 0 := Edit.offset0 v1685 (atState f u₁) v1599 v1703
        have v1705 : (f e₁) ≠ 0 := rowNonzero (f e₁) u₁ v1704
        have v1706 : RowIncl (f e₁) (f e₀) := rowLine (Z (Z x)) (Q n) (g (T d)) (f e₁) (f e₀) v1626 v1677 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1683 v1684 v1612 v1530 v1705
        have v1707 : Edit (S (T y)) (W' (T y)) e₁ (r (T y)) := wstep (T y)
        have v1708 : ((f (H (T y))).comp Q) (Q x) = 0 := zeroRow ((f (H (T y))).comp Q) (Q x) v1508
        have v1710 : RowIncl (f (H (T y))) (f (S (T y))) := rowLine n (Q (Q x)) (g (T (T y))) (f (H (T y))) (f (S (T y))) nn gs bb1 v1110 v1708 v1496 v1497 v1709
        have v1711 : (f (H (T y))) (P (Z x)) = 0 := Covers.forward v1520 (f (H (T y))) v1109
        have v1712 : RowIncl ((g (H (T y))).comp Q) ((f (H (T y))).comp P) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (H (T y))).comp Q) ((f (H (T y))).comp P) v1479 v1483 aa0 v1487 v1488 v1711 v1109 v1506
        have v1713 : ((f (H (T y))).comp P) = 0 := RowIncl.only v1712 (J x) qc1 pc0
        have v1714 : ((f (H (T y))).comp P) (W x) = 0 := zeroRow ((f (H (T y))).comp P) (W x) v1713
        have v1715 : (f (S (T y))) (P (W x)) = 0 := RowIncl.forward v1710 (P (W x)) v1714
        have v1717 : (f e₁) (P (W x)) = 0 := Edit.zeroOffset v1707 (atState f (P (W x))) rt v1715 obswd0
        have v1718 : (f e₀) (P (W x)) = 0 := RowIncl.forward v1706 (P (W x)) v1717
        have v1729 : (f (H (S y))) (Z a₂) = 0 := Covers.forward v1728 (f (H (S y))) v1681
        have v1730 : (f (H (S y))) (Z (W x)) = 0 := Edit.right0 v1256 (f (H (S y))) v1729 obsu20
        have v1731 : (f (H (S y))) (P (W x)) = 0 := Edit.left0 v1276 (f (H (S y))) v1104 v1730
        have v1732 : (f (H e₀)) (P (W x)) = 0 := Edit.zeroOffset v1162 (atState f (P (W x))) by' v1714 v1731
        have v1733 : Covers (Q (J x)) (P (W x)) := vecLine n (f e₀) (f (H e₀)) (Q (J x)) (P (W x)) v1615 v1522 v1616 v1625 v1622 v1718 v1732 v1362
        have v1734 : (k (W' (S y))) (Q (J x)) = 0 := (bil (W' (S y)) (Q (J x))).mpr (Or.inr v144)
        have v1735 : (k (W' (S y))) (P (W x)) = 0 := Covers.forward v1733 (k (W' (S y))) v1734
        have v1737 : b₂ (W x) ≠ 0 := Edit.scalar01 v1276 (k (W' (S y))) v1735 obsw22
        have v1742 : (g (H (T (S y)))) (Z (M x)) = 0 := zeroRow (g (H (T (S y)))) (Z (M x)) v1405
        have v1744 : v (P x) = 0 := zeroVec (P x) v cdv
        have v1745 : Edit (Z (P x)) (W (P x)) u₂ (v (P x)) := wmark (P x)
        have v1746 : Covers (W (P x)) (Z (P x)) := Edit.eqBack v1745 v1744
        have v1748 : (g (T (W' y))) (Z (P x)) = 0 := Covers.forward v1746 (g (T (W' y))) obsdw1
        have v1749 : ((g (H (W' y))).comp Z) (P x) = 0 := zeroVec (P x) ((g (H (W' y))).comp Z) cdv
        have v1750 : (g d) (Z (P x)) = 0 := Edit.zeroOffset v46 (atState g (Z (P x))) re v1748 v1749
        have v1751 : (g (H (H (S y)))) (Z (P x)) = 0 := Edit.right0 v487 (atState g (Z (P x))) v1750 v1251
        have v1752 : (g (H (H (S y)))) (Z (M x)) = 0 := Edit.right0 v1743 (g (H (H (S y)))) v508 v1751
        have v1753 : (g (H d)) (Z (M x)) = 0 := Edit.zeroOffset v1400 (atState g (Z (M x))) v694 v1742 v1752
        have v1754 : (f (T (T (S y)))) (Z (M x)) = 0 := zeroRow (f (T (T (S y)))) (Z (M x)) v1171
        have v1755 : (f (T d)) (Z (M x)) = 0 := Edit.zeroOffset v691 (atState f (Z (M x))) v694 v1754 v1250
        have v1756 : Covers (Z (M (Z x))) (Z (M x)) := vecLine (Q n) (g (H d)) (f (T d)) (Z (M (Z x))) (Z (M x)) v1533 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1366 v1538 v1542 v1753 v1755 v1543
        have v1757 : (f e₀) (Z (M x)) = 0 := Covers.forward v1756 (f e₀) v1549
        have v1758 : (f e₀) (Z (W x)) = 0 := Edit.right0 v1256 (f e₀) v1741 v1757
        have v1759 : (f e₀) a₂ = 0 := Edit.zeroOffset v1276 (f e₀) v1737 v1718 v1758
        exact (v1613 v1759)
      have v153 : (k y) (Q (P (J x))) = 0 := (bil y (Q (P (J x)))).mpr (Or.inr v152)
      have v174 : (k y) u₁ ≠ 0 := rankNE (bil y u₁) v173 ku₁
      have v389 : Edit (Q (M (R x))) (L' (M (R x))) u₁ (v₁ (M (R x))) := lstep (M (R x))
      have v401 : Edit (Q (R x)) (L' (R x)) u₁ (v₁ (R x)) := lstep (R x)
      have v834 : Edit (P (R x)) (P (J x)) (P u) (v₀ x) := Edit.map v101 P
      have v1226 : (g (T (T y))) (Q (J x)) ≠ 0 := RowIncl.back v1099 (Q (J x)) qc1
      have v1227 : v₀ x ≠ 0 := Edit.scalar01 v402 (g (T (T y))) qa1 v1226
      have v1229 : (f (H (T y))) (P u) = 0 := Edit.zeroOffset v834 (f (H (T y))) v1227 v1109 pc0
      have v1231 : (g (H (T y))) (P u) = 0 := Edit.zeroOffset v834 (g (H (T y))) v1227 v1096 pc1
      have v1232 : (f (T d)) (P (J x)) = 0 := zeroVec (P (J x)) (f (T d)) noJ
      have v1233 : (f (T d)) (P u) ≠ 0 := Edit.offset1 v834 (f (T d)) v1117 v1232
      have v1234 : (P u) ≠ 0 := vecNonzero (P u) (f (T d)) v1233
      have v1235 : Covers (P u) n := vecLine (R (J x)) (f (H (T y))) (g (H (T y))) (P u) n rc0 rc1 v1082 v1229 v1231 v1110 v1100 v1234
      have v1236 : Covers (R (P u)) (R n) := Covers.map v1235 R
      have v1240 : (k (S (T y))) (R (P x)) = 0 := (bil (S (T y)) (R (P x))).mpr (Or.inr v1000)
      have v1242 : (k (S (T y))) (R a₂) = 0 := Edit.zeroOffset v1237 (k (S (T y))) v1239 v1240 obs202
      have v1247 : (k (S (T y))) (M x) ≠ 0 := Edit.rightHit v1243 (atState k (M x)) ctb v1246 (dark q)
      have v1248 : (k (H y)) (R a₂) = 0 := rankR0 (bil (S (T y)) (R a₂)) v1242 v1247
      have v1252 : ((g (T (H (S y)))).comp Z) (M x) = 0 := Edit.right0 v164 ((g (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1251
      have v1254 : (Z (M x)) ≠ 0 := vecNonzero (Z (M x)) (k (H (S y))) obsu22
      have v1255 : Covers (Z (M x)) (Z u) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z (M x)) (Z u) v1132 v1134 v1137 v1250 v1252 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1254
      have v1259 : ((k (H y)).comp R) (Z (P x)) = 0 := zeroVec (Z (P x)) ((k (H y)).comp R) v1258
      have v1274 : ((k (H y)).comp R) (Z (Z x)) = 0 := Edit.right0 v1260 ((k (H y)).comp R) v1248 v1273
      have v1275 : ((k (H y)).comp R) (Z a₂) = 0 := Edit.zeroOffset v1257 ((k (H y)).comp R) v1239 v1259 v1274
      have v1280 : Edit (R (P (W x))) (R (M (W x))) (R u) (v (W x)) := Edit.map v1279 R
      have v1281 : (k (W' (H (T y)))) (R u) = 0 := (bil (W' (H (T y))) (R u)).mpr (Or.inr v1001)
      have v1283 : (k (W' (H (T y)))) (R (P (W x))) = 0 := Edit.left0 v1280 (k (W' (H (T y)))) v1281 obswu02
      have v1284 : (k (W' d)) (R (P (W x))) = 0 := Edit.zeroOffset v1277 (atState k (R (P (W x)))) rt obswd02 v1283
      have v1289 : (k (H y)) (R (P (W x))) = 0 := rankR0 (bil (W' d) (R (P (W x)))) v1284 v1288
      have v1290 : ((k (H y)).comp R) (Z (W x)) = 0 := Edit.right0 v1276 ((k (H y)).comp R) v1248 v1289
      have v1291 : ((k (H y)).comp R) (Z (M x)) = 0 := Edit.left0 v1256 ((k (H y)).comp R) v1275 v1290
      have v1292 : ((k (H y)).comp R) (Z u) = 0 := Covers.forward v1255 ((k (H y)).comp R) v1291
      have v1293 : ((k (H y)).comp R) (Z (J x)) = 0 := Edit.right0 v480 ((k (H y)).comp R) v1248 v205
      have v1294 : ((k (H y)).comp R) (Z (R x)) = 0 := Edit.left0 v485 ((k (H y)).comp R) v1292 v1293
      have v1295 : ((k (H y)).comp R) (P (R x)) = 0 := Edit.left0 v788 ((k (H y)).comp R) v1248 v1294
      have v1296 : ((k (H y)).comp R) (P u) = 0 := Edit.zeroOffset v834 ((k (H y)).comp R) v1227 v1295 v205
      have v1297 : (k y) (R (P u)) = 0 := (bil y (R (P u))).mpr (Or.inr v1296)
      have v1298 : (k y) (R n) = 0 := Covers.forward v1236 (k y) v1297
      have v1300 : (g (T (T y))) (R (J x)) = 0 := Covers.forward v1299 (g (T (T y))) aa1
      have v1301 : (g d) (R (J x)) = 0 := Covers.forward v1299 (g d) v1007
      have v1302 : RowIncl (atState f (P (R x))) (atState g (R (J x))) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R (J x))) v306 (dark q) act pa0 v1108 v1300 v1301 v1118
      have v1303 : (g (H e₀)) (R (J x)) = 0 := RowIncl.forward v1302 (H e₀) v1222
      have v1305 : Covers (R n) (R (J x)) := vecLine (Q u) (g (H e₀)) (k y) (R n) (R (J x)) v1218 v1219 v77 v1225 v1298 v1303 v160 v1304
      have v1317 : (g (H d)) (R (J x)) = 0 := Covers.forward v1305 (g (H d)) v1316
      have v1319 : Covers (Q (P u)) (Q n) := Covers.map v1235 Q
      have v1321 : (k (S (T y))) (Q (P x)) = 0 := (bil (S (T y)) (Q (P x))).mpr (Or.inr v1063)
      have v1323 : (k (S (T y))) (Q a₂) = 0 := Edit.zeroOffset v1320 (k (S (T y))) v1239 v1321 obs212
      have v1324 : (k (H y)) (Q a₂) = 0 := rankR0 (bil (S (T y)) (Q a₂)) v1323 v1247
      have v1325 : ((k (H y)).comp Q) (Z (P x)) = 0 := zeroVec (Z (P x)) ((k (H y)).comp Q) v1258
      have v1333 : ((k (H y)).comp Q) (Z (Z x)) = 0 := Edit.right0 v1260 ((k (H y)).comp Q) v1324 v1332
      have v1334 : ((k (H y)).comp Q) (Z a₂) = 0 := Edit.zeroOffset v1257 ((k (H y)).comp Q) v1239 v1325 v1333
      have v1337 : (k (W' (H (T y)))) (Q u) = 0 := (bil (W' (H (T y))) (Q u)).mpr (Or.inr v1064)
      have v1339 : (k (W' (H (T y)))) (Q (P (W x))) = 0 := Edit.left0 v1336 (k (W' (H (T y)))) v1337 obswu12
      have v1340 : (k (W' d)) (Q (P (W x))) = 0 := Edit.zeroOffset v1277 (atState k (Q (P (W x)))) rt obswd12 v1339
      have v1341 : (k (H y)) (Q (P (W x))) = 0 := rankR0 (bil (W' d) (Q (P (W x)))) v1340 v1288
      have v1342 : ((k (H y)).comp Q) (Z (W x)) = 0 := Edit.right0 v1276 ((k (H y)).comp Q) v1324 v1341
      have v1343 : ((k (H y)).comp Q) (Z (M x)) = 0 := Edit.left0 v1256 ((k (H y)).comp Q) v1334 v1342
      have v1344 : ((k (H y)).comp Q) (Z u) = 0 := Covers.forward v1255 ((k (H y)).comp Q) v1343
      have v1345 : ((k (H y)).comp Q) (Z (J x)) = 0 := Edit.right0 v480 ((k (H y)).comp Q) v1324 v152
      have v1346 : ((k (H y)).comp Q) (Z (R x)) = 0 := Edit.left0 v485 ((k (H y)).comp Q) v1344 v1345
      have v1347 : ((k (H y)).comp Q) (P (R x)) = 0 := Edit.left0 v788 ((k (H y)).comp Q) v1324 v1346
      have v1348 : ((k (H y)).comp Q) (P u) = 0 := Edit.zeroOffset v834 ((k (H y)).comp Q) v1227 v1347 v152
      have v1349 : (k (H y)) (Q n) = 0 := Covers.forward v1319 (k (H y)) v1348
      have v1355 : ((k (H y)).comp R) (M (R x)) = 0 := Edit.right0 v60 ((k (H y)).comp R) v1001 v1295
      have v1356 : (k y) (R (M (R x))) = 0 := (bil y (R (M (R x)))).mpr (Or.inr v1355)
      have v1360 : (k y) (Q (P u)) = 0 := (bil y (Q (P u))).mpr (Or.inr v1348)
      have v1361 : (k y) (Q n) = 0 := Covers.forward v1319 (k y) v1360
      have v1363 : Covers (Q (J x)) (Q n) := vecLine (R (M (R x))) (f (T (H (T y)))) (k y) (Q (J x)) (Q n) rma0 v1356 v77 v1359 v145 (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0) v1361 v1362
      have v1364 : (f (H (T y))) (Q n) = 0 := Covers.forward v1363 (f (H (T y))) qc0
      have v1365 : (f d) (Q n) = 0 := Edit.zeroOffset v35 (atState f (Q n)) rt v1354 v1364
      have v1367 : RowIncl (f (T d)) (f d) := rowLine (Q n) (Z u) (k (H y)) (f (T d)) (f d) v1318 v1349 uz ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1173 v1365 v1047 v1366
      have v1368 : (f d) = 0 := RowIncl.only v1367 n v711 v1312
      have v1369 : (f d) (J (M (J x))) = 0 := zeroRow (f d) (J (M (J x))) v1368
      have v1371 : (f d) (M (J x)) = 0 := zeroRow (f d) (M (J x)) v1368
      have v1372 : Edit (T (H (H y))) (H (H (H y))) d (r (H (H y))) := toggle (H (H y))
      have v1373 : (g d) (R u) = 0 := Covers.forward v1011 (g d) v1007
      have v1374 : RowIncl (atState f (P (R x))) (atState g (R u)) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R u)) v306 (dark q) act pa0 v1108 v1012 v1373 v1118
      have v1375 : (g (H e₀)) (R u) = 0 := RowIncl.forward v1374 (H e₀) v1222
      have v1376 : Covers (R n) (R u) := vecLine (Q u) (g (H e₀)) (k y) (R n) (R u) v1218 v1219 v77 v1225 v1298 v1375 v1002 v1304
      have v1378 : (g (T (H (H y)))) (R u) = 0 := Covers.forward v1376 (g (T (H (H y)))) v1377
      have v1382 : (g (T d)) (J (P (R x))) ≠ 0 := Covers.back v1380 (g (T d)) (fun e => gN (((moveRight w (atState g (J n)) rw' (old ((g (T (T (H y)))).comp J) jpa1 jpb1)).trans (axisB ((g (T (H (H y)))).comp J) jma1 jmb1)).mp e))
      have v1383 : v₀ (P (R x)) ≠ 0 := Edit.scalar01 v308 (g (T d)) v1379 v1382
      have v1386 : ((atState g (R n)).comp T) (T (H y)) = 0 := zeroRow ((atState g (R n)).comp T) (T (H y)) v1206
      have v1387 : (g (T (T (H y)))) (R (P (R x))) = 0 := Covers.forward v1385 (g (T (T (H y)))) v1386
      have v1388 : (g (T (T (H y)))) u = 0 := Edit.zeroOffset v308 (g (T (T (H y)))) v1383 v1387 jpa1
      have v1389 : (g (T (T (H y)))) (R (P (Q x))) = 0 := Edit.left0 v34 (g (T (T (H y)))) v1388 jpb1
      have v1390 : (g (T (H (H y)))) (R (P (Q x))) = 0 := Edit.right0 v244 (atState g (R (P (Q x)))) v975 v1389
      have v1391 : (g (T (H (H y)))) (R (M (Q x))) = 0 := Edit.right0 v226 (g (T (H (H y)))) v1378 v1390
      have v1392 : v₀ (M (Q x)) ≠ 0 := Edit.scalar01 v278 (g (T (H (H y)))) v1391 jmb1
      have v1393 : Edit (R (P (R x))) (R (M (R x))) (R u) (v (R x)) := Edit.map v60 R
      have v1394 : (g (T e₀)) (R (P (R x))) = 0 := Covers.forward v1385 (g (T e₀)) v1207
      have v1395 : (g (H e₀)) (R (P (R x))) = 0 := RowIncl.forward v1224 (R (P (R x))) v1394
      have v1396 : (g (H e₀)) (R (M (R x))) = 0 := Edit.right0 v1393 (g (H e₀)) v1375 v1395
      have v1397 : Covers (R n) (R (M (R x))) := vecLine (Q u) (g (H e₀)) (k y) (R n) (R (M (R x))) v1218 v1219 v77 v1225 v1298 v1396 v1356 v1304
      have v1398 : (g (H d)) (R (M (R x))) = 0 := Covers.forward v1397 (g (H d)) v1316
      have v1399 : (g (H d)) (R u) = 0 := Covers.forward v1376 (g (H d)) v1316
      have v1408 : RowIncl (g (T d)) (g (H d)) := rowLine (Z u) (R n) (f (T d)) (g (T d)) (g (H d)) v1140 v1173 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1180 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1407 v1316 v1209
      have v1409 : (g (H d)) (R (P (Q x))) = 0 := RowIncl.forward v1408 (R (P (Q x))) v975
      have v1410 : (g (H d)) (R (M (Q x))) = 0 := Edit.right0 v226 (g (H d)) v1399 v1409
      have v1413 : (g (H (T y))) (P (Q x)) = 0 := RowIncl.forward v1099 (P (Q x)) pb1
      have v1414 : Covers (P (R x)) (P (Q x)) := vecLine (Q (Q x)) (g (H (T y))) (f (T (T y))) (P (R x)) (P (Q x)) v1098 bb0 v347 v1096 pa0 v1413 pb0 c0dv
      have v1415 : (g (H e₀)) (P (Q x)) = 0 := Covers.forward v1414 (g (H e₀)) v1164
      have v1416 : (f (T e₀)) (P (Q x)) = 0 := Edit.zeroOffset v477 (atState f (P (Q x))) by' pb0 v1055
      have v1417 : Covers n (P (Q x)) := vecLine (Q (Q x)) (g (H e₀)) (f (T e₀)) n (P (Q x)) v1213 v1411 v1412 v1165 v1185 v1415 v1416 nn
      have v1420 : ((g (H (T y))).comp R) (P (Q x)) = 0 := Covers.forward v1417 ((g (H (T y))).comp R) v1419
      have v1421 : ((g (H (T y))).comp R) (M (Q x)) = 0 := Edit.right0 v40 ((g (H (T y))).comp R) v1005 v1420
      have v1422 : (g (H (S y))) (R (M (Q x))) = 0 := zeroRow (g (H (S y))) (R (M (Q x))) v1211
      have v1423 : (g (H e₀)) (R (M (Q x))) = 0 := Edit.zeroOffset v1162 (atState g (R (M (Q x)))) by' v1421 v1422
      have v1424 : (R (M (R x))) ≠ 0 := vecNonzero (R (M (R x))) (f (T (H (T y)))) rma0
      have v1425 : Covers (R (M (R x))) (R (M (Q x))) := vecLine n (g (H d)) (g (H e₀)) (R (M (R x))) (R (M (Q x))) v1161 v1165 v1214 v1398 v1396 v1410 v1423 v1424
      have v1426 : (R (M (Q x))) = 0 := Covers.only v1425 (f (T (H (T y)))) rma0 rmb0
      have v1427 : (f (T (H (H y)))) (R (M (Q x))) = 0 := zeroVec (R (M (Q x))) (f (T (H (H y)))) v1426
      have v1428 : (f (T (H (H y)))) u = 0 := Edit.zeroOffset v278 (f (T (H (H y)))) v1392 v1427 jmb0
      have v1429 : (f (T (H (H y)))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (H (H y)))) noJ
      have v1430 : (f (T (H (H y)))) (M (J x)) = 0 := Edit.right0 v147 (f (T (H (H y)))) v1428 v1429
      have v1431 : (f (H (H (H y)))) (M (J x)) = 0 := Edit.right0 v1372 (atState f (M (J x))) v1371 v1430
      have v1432 : (g d) u₁ = 0 := zeroRow (g d) u₁ v1310
      have v1433 : (k y) (Q (M (J x))) = 0 := Edit.right0 v148 (k y) v1219 v153
      have v1434 : (g d) (R (P (R x))) = 0 := RowIncl.forward v1307 (R (P (R x))) v1394
      have v1435 : RowIncl (atState f n) (atState g (R (P (R x)))) := rowLine d (T e₀) (atState g (Q (Q x))) (atState f n) (atState g (R (P (R x)))) v1306 v1311 v1194 v1312 v1185 v1434 v1394 v1313
      have v1436 : (atState g (R (P (R x)))) = 0 := RowIncl.only v1435 (T d) v711 v1379
      have v1437 : (g (H (H (T y)))) (R (P (R x))) = 0 := zeroRow (atState g (R (P (R x)))) (H (H (T y))) v1436
      have v1438 : (g (H (H (T y)))) (R (M (R x))) = 0 := Edit.right0 v1393 (g (H (H (T y)))) v172 v1437
      have v1440 : (g d) (Q (M (R x))) = 0 := zeroRow (g d) (Q (M (R x))) v1310
      have v1441 : (g (H (H (T y)))) (Q (M (R x))) = 0 := Edit.right0 v1439 (atState g (Q (M (R x)))) v1440 qma1
      have v1442 : ((k (H y)).comp Q) (M (R x)) = 0 := Edit.right0 v60 ((k (H y)).comp Q) v1064 v1347
      have v1443 : (k y) (Q (M (R x))) = 0 := (bil y (Q (M (R x)))).mpr (Or.inr v1442)
      have v1444 : Covers (R (M (R x))) (Q (M (R x))) := vecLine (Q (M (J x))) (g (H (H (T y)))) (k y) (R (M (R x))) (Q (M (R x))) obsju11 v1433 v77 v1438 v1356 v1441 v1443 v1424
      have v1445 : (Q (M (R x))) = 0 := Covers.only v1444 (f (T (H (T y)))) rma0 qma0
      have v1446 : (f (T (H (H y)))) (Q (M (R x))) = 0 := zeroVec (Q (M (R x))) (f (T (H (H y)))) v1445
      have v1447 : v₁ (M (R x)) ≠ 0 := Edit.scalar01 v389 (f (T (H (H y)))) v1446 lma0
      have v1448 : (g (H (H (T y)))) (R n) = 0 := zeroRow (atState g (R n)) (H (H (T y))) v1315
      have v1449 : Covers (R n) (Q (M (R x))) := vecLine (Q (M (J x))) (g (H (H (T y)))) (k y) (R n) (Q (M (R x))) obsju11 v1433 v77 v1448 v1298 v1441 v1443 v1304
      have v1450 : (g (H (H (H y)))) (R n) = 0 := zeroRow (atState g (R n)) (H (H (H y))) v1315
      have v1451 : (g (H (H (H y)))) (Q (M (R x))) = 0 := Covers.forward v1449 (g (H (H (H y)))) v1450
      have v1452 : (g d) (L' (M (R x))) = 0 := zeroRow (g d) (L' (M (R x))) v1310
      have v1453 : (g (H (H (H y)))) (L' (M (R x))) = 0 := Edit.right0 v1372 (atState g (L' (M (R x)))) v1452 lma1
      have v1454 : (g (H (H (H y)))) u₁ = 0 := Edit.zeroOffset v389 (g (H (H (H y)))) v1447 v1451 v1453
      have v1455 : (atState f (M (J x))) ≠ 0 := rowNonzero (atState f (M (J x))) (H (H y)) obsju0
      have v1456 : RowIncl (atState f (M (J x))) (atState g u₁) := rowLine d (H (H (H y))) (atState f (J (M (J x)))) (atState f (M (J x))) (atState g u₁) v1306 v1369 obsjuj0 v1371 v1431 v1432 v1454 v1455
      have v1465 : (f (T (H y))) (Q (R x)) = 0 := zeroVec (Q (R x)) (f (T (H y))) v1464
      have v1466 : v₁ (R x) ≠ 0 := Edit.scalar01 v401 (f (T (H y))) v1465 la0
      have v1467 : (g (T (H y))) (Q (R x)) = 0 := zeroVec (Q (R x)) (g (T (H y))) v1464
      have v1468 : (g (T (H y))) u₁ = 0 := Edit.zeroOffset v401 (g (T (H y))) v1466 v1467 obs0l1
      have v1469 : (g (H (H y))) u₁ = 0 := Edit.right0 v243 (atState g u₁) v1432 v1468
      have v1470 : (atState g u₁) = 0 := RowIncl.only v1456 (H (H y)) obsju0 v1469
      have v1471 : (g (H d)) u₁ = 0 := zeroRow (atState g u₁) (H d) v1470
      have v1472 : (g (H e₀)) u₁ = 0 := zeroRow (atState g u₁) (H e₀) v1470
      have v1473 : Covers (R (J x)) u₁ := vecLine n (g (H d)) (g (H e₀)) (R (J x)) u₁ v1161 v1165 v1214 v1317 v1303 v1471 v1472 v219
      have v1474 : (k y) u₁ = 0 := Covers.forward v1473 (k y) v160
      exact (v174 v1474)
    have v1077 : (k (S (S y))) (R (J x)) = 0 := (bil (S (S y)) (R (J x))).mpr (Or.inr v106)
    have v1078 : (k (S (S y))) (Q (J x)) = 0 := (bil (S (S y)) (Q (J x))).mpr (Or.inr v144)
    have v1079 : RowIncl (k y) (k (S (S y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k y) (k (S (S y))) v219 rc1 qc1 v160 v145 v1077 v1078 v77
    have v1081 : (k y) (Z (Z x)) ≠ 0 := RowIncl.back v1079 (Z (Z x)) obs222
    have v1113 : (f (T (S y))) (P x) = 0 := zeroVec (P x) (f (T (S y))) cdv
    have v1114 : (f (T (S y))) (Z x) = 0 := Edit.right0 v890 (f (T (S y))) v1053 v1113
    have v1115 : (f d) (P x) = 0 := zeroVec (P x) (f d) cdv
    have v1116 : (f d) (Z x) = 0 := Edit.right0 v890 (f d) v1105 v1115
    have v1119 : RowIncl (atState f (P (R x))) (atState f (Z x)) := rowLine (T (S y)) d (atState k (M x)) (atState f (P (R x))) (atState f (Z x)) cgtv (quietT (S y)) act v1112 v1108 v1114 v1116 v1118
    have v1120 : (f (H (T y))) (Z x) = 0 := RowIncl.forward v1119 (H (T y)) v1109
    have v1121 : (g (T (S y))) (P x) = 0 := zeroVec (P x) (g (T (S y))) cdv
    have v1122 : (g (T (S y))) (Z x) = 0 := Edit.right0 v890 (g (T (S y))) v1088 v1121
    have v1123 : (g d) (P x) = 0 := zeroVec (P x) (g d) cdv
    have v1124 : (g d) (Z x) = 0 := Edit.right0 v890 (g d) v1092 v1123
    have v1125 : RowIncl (atState f (P (R x))) (atState g (Z x)) := rowLine (T (S y)) d (atState k (M x)) (atState f (P (R x))) (atState g (Z x)) cgtv (quietT (S y)) act v1112 v1108 v1122 v1124 v1118
    have v1126 : (g (H (T y))) (Z x) = 0 := RowIncl.forward v1125 (H (T y)) v1109
    have v1127 : Covers n (Z x) := vecLine (R (J x)) (f (H (T y))) (g (H (T y))) n (Z x) rc0 rc1 v1082 v1110 v1100 v1120 v1126 nn
    have v1128 : Covers (Z n) (Z (Z x)) := Covers.map v1127 Z
    have v1141 : Covers (Z u) (Z n) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z u) (Z n) v1132 v1134 v1137 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1) v1140
    have v1142 : (f (T (S y))) (Z n) = 0 := Covers.forward v1141 (f (T (S y))) v1051
    have v1143 : (f d) (Z n) = 0 := Covers.forward v1141 (f d) v1047
    have v1144 : RowIncl (atState f (P (R x))) (atState f (Z n)) := rowLine (T (S y)) d (atState k (M x)) (atState f (P (R x))) (atState f (Z n)) cgtv (quietT (S y)) act v1112 v1108 v1142 v1143 v1118
    have v1145 : (f (H (T y))) (Z n) = 0 := RowIncl.forward v1144 (H (T y)) v1109
    have v1146 : (g (T (S y))) (Z n) = 0 := Covers.forward v1141 (g (T (S y))) v1086
    have v1147 : (g d) (Z n) = 0 := Covers.forward v1141 (g d) v986
    have v1148 : RowIncl (atState f (P (R x))) (atState g (Z n)) := rowLine (T (S y)) d (atState k (M x)) (atState f (P (R x))) (atState g (Z n)) cgtv (quietT (S y)) act v1112 v1108 v1146 v1147 v1118
    have v1149 : (g (H (T y))) (Z n) = 0 := RowIncl.forward v1148 (H (T y)) v1109
    have v1150 : Covers n (Z n) := vecLine (R (J x)) (f (H (T y))) (g (H (T y))) n (Z n) rc0 rc1 v1082 v1110 v1100 v1145 v1149 nn
    have v1152 : (f (T d)) (Z n) = 0 := Edit.zeroOffset v691 (atState f (Z n)) v694 (old ((f (T (T (S y)))).comp Z) zpa0 zpb0) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0)
    have v1153 : (Z n) = 0 := Covers.only v1150 (f (T d)) v711 v1152
    have v1154 : (k y) (Z n) = 0 := zeroVec (Z n) (k y) v1153
    have v1155 : (k y) (Z (Z x)) = 0 := Covers.forward v1128 (k y) v1154
    exact (v1081 v1155)
  have v449 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
  have v519 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
  have v529 : Edit (R (P x)) (J (P x)) u (v₀ (P x)) := jstep (P x)
  have v730 : (g (T y)) ≠ 0 := rowNonzero (g (T y)) (Q x) b1
  have v1891 : RowIncl (g (T y)) ((f (T (T y))).comp Q) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((f (T (T y))).comp Q) cdv p0 a0 p1 a1 qp0 qa0 v730
  have v1892 : ((f (T (T y))).comp Q) = 0 := RowIncl.only v1891 (Q x) b1 bb0
  have v1893 : ((f (T (T y))).comp Q) x = 0 := zeroRow ((f (T (T y))).comp Q) x v1892
  by_cases c10v : (R (Q x)) = 0
  · have v835 : (f (T (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (H y))) noJ
    have v837 : (f (T (T y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (T y))) noJ
    have v1873 : (g (T (H y))) (R (Q x)) = 0 := zeroVec (R (Q x)) (g (T (H y))) c10v
    have v1874 : v₀ (Q x) ≠ 0 := Edit.scalar01 v519 (g (T (H y))) v1873 jb1
    have v1875 : (f (T (H y))) (R (Q x)) = 0 := zeroVec (R (Q x)) (f (T (H y))) c10v
    have v1876 : (f (T (H y))) u = 0 := Edit.zeroOffset v519 (f (T (H y))) v1874 v1875 obs1j0
    have v1877 : (f (T (H y))) (R (P x)) = 0 := Edit.left0 v529 (f (T (H y))) v1876 obsdj0
    have v1878 : (f (T d)) (R (P x)) = 0 := Edit.zeroOffset v16 (atState f (R (P x))) ry rp0 v1877
    have v1879 : RowIncl (atState k (M x)) (atState f (R (P x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState f (R (P x))) v306 fs v711 (dark q) (ktw q) rp0 v1878 v449
    have v1880 : (f (T (H (T y)))) (R (P x)) = 0 := RowIncl.forward v1879 (T (H (T y))) (quietT (H (T y)))
    have v1881 : (f (T (H (T y)))) (R (Q x)) = 0 := zeroVec (R (Q x)) (f (T (H (T y)))) c10v
    have v1882 : RowIncl (f (T y)) ((f (T (H (T y)))).comp R) := rowLine (P x) (Q x) (g (T y)) (f (T y)) ((f (T (H (T y)))).comp R) cdv p1 b1 p0 b0 v1880 v1881 v518
    have v1884 : (f (T y)) n ≠ 0 := RowIncl.back v1882 n (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e))
    have v1885 : (f (H (T y))) (R (Q x)) = 0 := zeroVec (R (Q x)) (f (H (T y))) c10v
    have v1886 : (f (T (H y))) (M (J x)) = 0 := Edit.right0 v147 (f (T (H y))) v1876 v835
    have v1887 : ((f (T (H y))).comp M) ≠ 0 := rowNonzero ((f (T (H y))).comp M) (R x) ma0
    have v1888 : RowIncl ((f (T (H y))).comp M) ((f (T (T y))).comp P) := rowLine (Q x) (J x) ((f (H (T y))).comp R) ((f (T (H y))).comp M) ((f (T (T y))).comp P) v369 v1885 rc0 mb0 v1886 pb0 v837 v1887
    have v1889 : ((f (T (T y))).comp P) = 0 := RowIncl.only v1888 (R x) ma0 pa0
    have v1890 : ((f (T (T y))).comp P) x = 0 := zeroRow ((f (T (T y))).comp P) x v1889
    have v1894 : RowIncl (f (T (T y))) (f (T y)) := rowLine (P x) (Q x) (g (T y)) (f (T (T y))) (f (T y)) cdv p1 b1 v1890 v1893 p0 b0 v347
    have v1895 : (f (T y)) n = 0 := RowIncl.forward v1894 n fs
    exact (v1884 v1895)
  have v186 : Edit (Q x) (L' x) u₁ (v₁ x) := lstep x
  have v187 : Edit (P (Q x)) (P (L' x)) (P u₁) (v₁ x) := Edit.map v186 P
  have v403 : Edit (Q (P (R x))) (Q (M (R x))) (Q u) (v (R x)) := Edit.map v60 Q
  have v621 : (f (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (T y))) noL
  have v623 : (g (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T (T y))) noL
  have v689 : (R x) ≠ 0 := vecNonzero (R x) (f (T y)) a0
  have v1898 : Covers (R (Q x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (R (Q x)) n aa0 aa1 v26 rb0 rb1 fs gs c10v
  have v1899 : (f (T (H y))) (R (Q x)) ≠ 0 := Covers.back v1898 (f (T (H y))) fN
  have v1900 : (f (T (H y))) u ≠ 0 := Edit.offset1 v519 (f (T (H y))) v1899 obs1j0
  have v1901 : (f (T (H y))) (P (Q x)) ≠ 0 := Edit.leftHit v40 (f (T (H y))) (fun e => fN (rowB.mp e)) v1900 mb0
  have v1902 : (f (T (H y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (H y))) noL
  have v1903 : v₁ x ≠ 0 := Edit.scalar10 v187 (f (T (H y))) v1901 v1902
  have v1904 : (f (T (T y))) (P u₁) = 0 := Edit.zeroOffset v187 (f (T (T y))) v1903 pb0 v621
  have v1905 : (g (T (T y))) (P u₁) = 0 := Edit.zeroOffset v187 (g (T (T y))) v1903 pb1 v623
  have v1909 : (g d) (P (J x)) = 0 := zeroVec (P (J x)) (g d) noJ
  have v1911 : RowIncl (g (T y)) ((g (T (S y))).comp Z) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (S y))).comp Z) cdv p0 a0 p1 a1 obsd21 obs021 v730
  have v1912 : ((g (T (S y))).comp Z) = 0 := RowIncl.only v1911 (Q x) b1 ze1
  have v1913 : ((g (T (S y))).comp Z) (J x) = 0 := zeroRow ((g (T (S y))).comp Z) (J x) v1912
  have v1914 : (g d) (Z (J x)) = 0 := Edit.zeroOffset v486 (atState g (Z (J x))) v694 v1913 obsj21
  have v1915 : (g d) a₂ = 0 := Edit.zeroOffset v480 (g d) v483 v1909 v1914
  have v1937 : ((f (T (T y))).comp Q) (J x) = 0 := zeroRow ((f (T (T y))).comp Q) (J x) v1892
  have v1942 : RowIncl (g (T y)) ((g (T (T y))).comp R) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (T y))).comp R) cdv p0 a0 p1 a1 rp1 aa1 v730
  have v1943 : ((g (T (T y))).comp R) = 0 := RowIncl.only v1942 (Q x) b1 rb1
  have v1954 : ((g (T (S y))).comp Z) u = 0 := zeroRow ((g (T (S y))).comp Z) u v1912
  have v1955 : (g (H (S y))) (Z u) = 0 := Edit.right0 v486 (atState g (Z u)) v986 v1954
  have v1957 : ((f (T (T y))).comp Q) n = 0 := zeroRow ((f (T (T y))).comp Q) n v1892
  have v1958 : (f (T (H y))) (Q n) = 0 := Edit.right0 v16 (atState f (Q n)) ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1957
  have v1959 : RowIncl (atState k (M x)) (atState f (Q n)) := rowLine (T (T y)) (T (H y)) (atState f n) (atState k (M x)) (atState f (Q n)) v306 fs fN (dark q) (kh q) v1957 v1958 v449
  have v1960 : (f (T (S y))) (Q n) = 0 := RowIncl.forward v1959 (T (S y)) (quietT (S y))
  have v1962 : RowIncl (g (T y)) ((f (T (S y))).comp Z) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((f (T (S y))).comp Z) cdv p0 a0 p1 a1 obsd20 zd0 v730
  have v1963 : ((f (T (S y))).comp Z) = 0 := RowIncl.only v1962 (Q x) b1 ze0
  have v1964 : ((f (T (S y))).comp Z) (J x) = 0 := zeroRow ((f (T (S y))).comp Z) (J x) v1963
  have v1965 : (f (T (S y))) a₂ = 0 := Edit.zeroOffset v480 (f (T (S y))) v483 v1038 v1964
  have v1966 : (f (T (S y))) (P (Q x)) = 0 := Edit.left0 v787 (f (T (S y))) v1965 ze0
  have v1967 : RowIncl (f (T (T y))) (f (T (S y))) := rowLine (Q n) (P (Q x)) (f (T (H y))) (f (T (T y))) (f (T (S y))) v1318 v1958 v1901 v1957 pb0 v1960 v1966 v347
  have v1968 : (f (T (S y))) n = 0 := RowIncl.forward v1967 n fs
  have v1969 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v96 v97 fs v99 v1968 v910 v306
  have v1970 : ((atState f (R n)).comp T) (T (S y)) = 0 := Covers.forward v1969 ((atState f (R n)).comp T) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
  have v1971 : ((atState f (R n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState f (R n)).comp T) v694 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v1970
  have v1972 : ((g (T (T y))).comp R) n = 0 := zeroRow ((g (T (T y))).comp R) n v1943
  have v1973 : (g (T (H y))) (R n) = 0 := Edit.right0 v16 (atState g (R n)) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v1972
  have v1974 : RowIncl (atState k (M x)) (atState g (R n)) := rowLine (T (T y)) (T (H y)) (atState f n) (atState k (M x)) (atState g (R n)) v306 fs fN (dark q) (kh q) v1972 v1973 v449
  have v1976 : ((atState g (Q n)).comp T) (T (S y)) = 0 := Covers.forward v1969 ((atState g (Q n)).comp T) (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)
  have v1977 : ((atState g (Q n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState g (Q n)).comp T) v694 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v1976
  have v2000 : ((g (T (T y))).comp R) (J x) = 0 := zeroRow ((g (T (T y))).comp R) (J x) v1943
  have v2001 : (g d) (R (J x)) = 0 := Edit.zeroOffset v35 (atState g (R (J x))) rt v2000 rc1
  have v2010 : (k (T (H (T y)))) x = 0 := (bil (T (H (T y))) x).mpr (Or.inl (quietT (H (T y))))
  have v2013 : (f d) (P (J x)) = 0 := zeroVec (P (J x)) (f d) noJ
  have v2014 : (f d) (Z (J x)) = 0 := Edit.zeroOffset v486 (atState f (Z (J x))) v694 v1964 obsj20
  have v2015 : (f d) a₂ = 0 := Edit.zeroOffset v480 (f d) v483 v2013 v2014
  have v2016 : ((f (T (S y))).comp Z) u = 0 := zeroRow ((f (T (S y))).comp Z) u v1963
  have v2017 : (f (H (S y))) (Z u) = 0 := Edit.right0 v486 (atState f (Z u)) v1047 v2016
  have v2038 : (f (T e₀)) (Q n) = 0 := RowIncl.forward v1959 (T e₀) (quietT e₀)
  have v2039 : (f (T e₀)) (P (Q x)) = 0 := Edit.zeroOffset v477 (atState f (P (Q x))) by' pb0 v1966
  have v2040 : RowIncl (f (T (T y))) (f (T e₀)) := rowLine (Q n) (P (Q x)) (f (T (H y))) (f (T (T y))) (f (T e₀)) v1318 v1958 v1901 v1957 pb0 v2038 v2039 v347
  have v2041 : (f (T e₀)) n = 0 := RowIncl.forward v2040 n fs
  have v2054 : (f (T y)) (Q n) = 0 := RowIncl.forward v1959 (T y) (quietT y)
  have v2071 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) (f (T (H y))) v1901
  have v2072 : Covers (P (Q x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (Q x)) n aa0 aa1 v26 pb0 pb1 fs gs v2071
  have v2073 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v480 (g (T (S y))) v483 v484 v1913
  have v2074 : (g (T (S y))) (P (Q x)) = 0 := Edit.left0 v787 (g (T (S y))) v2073 ze1
  have v2095 : (g (T e₀)) (P (Q x)) = 0 := Edit.zeroOffset v477 (atState g (P (Q x))) by' pb1 v2074
  have v2096 : (g (T e₀)) n = 0 := Covers.forward v2072 (g (T e₀)) v2095
  have v2102 : ((g (T (T y))).comp R) x = 0 := zeroRow ((g (T (T y))).comp R) x v1943
  have v2104 : (g (T y)) (R n) = 0 := RowIncl.forward v1974 (T y) (quietT y)
  have v2119 : (f d) (Q (J x)) = 0 := Edit.zeroOffset v35 (atState f (Q (J x))) rt v1937 qc0
  have v2120 : (f (T (S y))) (Q (J x)) = 0 := RowIncl.forward v1967 (Q (J x)) v1937
  have v2121 : (f (H (S y))) (Q (J x)) = 0 := Edit.right0 v486 (atState f (Q (J x))) v2119 v2120
  have v2161 : ((g (T (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (T (H (T y)))).comp Q) n (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e))
  have v2166 : (f (H e₀)) (Q (J x)) = 0 := Edit.zeroOffset v1162 (atState f (Q (J x))) by' qc0 v2121
  have v2186 : (atState g n) ≠ 0 := rowNonzero (atState g n) (T (H y)) gN
  have v2204 : (f d) (Z (R x)) = 0 := Edit.left0 v485 (f d) v1047 v2014
  have v2205 : (f d) (P (R x)) = 0 := Edit.left0 v788 (f d) v2015 v2204
  have v2206 : (f (H (T y))) (P (R x)) = 0 := Edit.right0 v35 (atState f (P (R x))) v2205 pa0
  have v2207 : (f (H (S y))) (Z (R x)) = 0 := Edit.left0 v485 (f (H (S y))) v2017 obsj20
  have v2208 : (f (H (S y))) (P (R x)) = 0 := Edit.left0 v788 (f (H (S y))) v1104 v2207
  have v2209 : (f (H e₀)) (P (R x)) = 0 := Edit.zeroOffset v1162 (atState f (P (R x))) by' v2206 v2208
  have v2210 : (g d) (Z (R x)) = 0 := Edit.left0 v485 (g d) v986 v1914
  have v2211 : (g d) (P (R x)) = 0 := Edit.left0 v788 (g d) v1915 v2210
  have v2212 : (g (H (T y))) (P (R x)) = 0 := Edit.right0 v35 (atState g (P (R x))) v2211 pa1
  have v2213 : (g (H (S y))) (Z (R x)) = 0 := Edit.left0 v485 (g (H (S y))) v1955 obsj21
  have v2214 : (g (H (S y))) (P (R x)) = 0 := Edit.left0 v788 (g (H (S y))) v1091 v2213
  have v2215 : (g (H e₀)) (P (R x)) = 0 := Edit.zeroOffset v1162 (atState g (P (R x))) by' v2212 v2214
  have v2231 : (g (T (S y))) (R (J x)) = 0 := Covers.forward v1969 (atState g (R (J x))) v2000
  have v2232 : (g (H (S y))) (R (J x)) = 0 := Edit.right0 v486 (atState g (R (J x))) v2001 v2231
  have v2233 : (g (H e₀)) (R (J x)) = 0 := Edit.zeroOffset v1162 (atState g (R (J x))) by' rc1 v2232
  have v2239 : ((g (T (T y))).comp R) (P (Q x)) = 0 := zeroRow ((g (T (T y))).comp R) (P (Q x)) v1943
  have v2240 : (g (T (H y))) (R (P (Q x))) = 0 := Edit.right0 v16 (atState g (R (P (Q x)))) v975 v2239
  have v2247 : ((f (T (H (T y)))).comp R) ≠ 0 := rowNonzero ((f (T (H (T y)))).comp R) n (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e))
  have v2255 : Covers n (P u₁) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P u₁) aa0 aa1 v26 fs gs v1904 v1905 nn
  have v2256 : Edit (H y) (W' y) e₀ (r₂ y) := wbaseR y
  have v2257 : Edit (T (H y)) (T (W' y)) (T e₀) (r₂ y) := Edit.map v2256 T
  by_cases cthr : r (H (T y)) = 0
  · have v2318 : RowIncl (g (T y)) ((g (T (H y))).comp J) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (H y))).comp J) cdv p0 a0 p1 a1 obsdj1 obs0j1 v730
    have v2319 : Edit (J (P (Q x))) (J (P (L' x))) (J (P u₁)) (v₁ x) := Edit.map v187 J
    have v2320 : Covers (J (P (Q x))) (J n) := Covers.map v2072 J
    have v2321 : (g (T d)) (J (P (Q x))) ≠ 0 := Covers.back v2320 (g (T d)) (fun e => gN (((moveRight w (atState g (J n)) rw' (old ((g (T (T (H y)))).comp J) jpa1 jpb1)).trans (axisB ((g (T (H (H y)))).comp J) jma1 jmb1)).mp e))
    have v2322 : v₀ (P (Q x)) ≠ 0 := Edit.scalar01 v34 (g (T d)) v975 v2321
    have v2324 : Covers (T (H (T y))) (H (H (T y))) := Edit.eqForward v1439 cthr
    have v2325 : (g (T (H (T y)))) (Q u) ≠ 0 := Covers.back v2324 (atState g (Q u)) v419
    have v2326 : (g (T (H (T y)))) (Q (P (R x))) ≠ 0 := Edit.leftHit v403 (g (T (H (T y)))) (fun e => gN (rowA.mp e)) v2325 qma1
    have v2327 : (P (R x)) ≠ 0 := vecNonzero (P (R x)) ((g (T (H (T y)))).comp Q) v2326
    have v2328 : RowIncl (f (T (T y))) (f (H (T y))) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f (H (T y))) v2327 v2212 qc1 pa0 v1937 v2206 qc0 v347
    have v2329 : (f (H (T y))) n = 0 := RowIncl.forward v2328 n fs
    have v2330 : RowIncl (g (T (T y))) (g (H (T y))) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g (H (T y))) v2327 v2206 rc0 pa1 v2000 v2212 rc1 v26
    have v2331 : (g (H (T y))) n = 0 := RowIncl.forward v2330 n gs
    have v2332 : Covers (P (R x)) n := vecLine (R (J x)) (f (H (T y))) (g (H (T y))) (P (R x)) n rc0 rc1 v1082 v2206 v2212 v2329 v2331 v2327
    have v2333 : (g (T (H y))) (P (R x)) ≠ 0 := Covers.back v2332 (g (T (H y))) gN
    have v2334 : (g (T (H y))) u ≠ 0 := Edit.offset1 v60 (g (T (H y))) v2333 ma1
    have v2335 : (g (T (H y))) (J (P (Q x))) ≠ 0 := Edit.rightHit v34 (g (T (H y))) v2322 v2334 v2240
    have v2336 : ((g (T (H y))).comp J) (P (L' x)) = 0 := zeroVec (P (L' x)) ((g (T (H y))).comp J) noL
    have v2337 : (g (T (H y))) (J (P u₁)) ≠ 0 := Edit.offset1 v2319 (g (T (H y))) v2335 v2336
    have v2338 : ((g (T (H y))).comp J) n ≠ 0 := Covers.back v2255 ((g (T (H y))).comp J) v2337
    have v2339 : (g (T y)) n ≠ 0 := RowIncl.back v2318 n v2338
    have v2340 : (g (H (T y))) (R x) = 0 := RowIncl.forward v2330 (R x) v2102
    have v2341 : (g (H (T y))) (R n) = 0 := RowIncl.forward v2330 (R n) v1972
    have v2342 : Covers (R x) (R n) := vecLine n (g (T y)) (g (H (T y))) (R x) (R n) v2339 v2331 v1082 a1 v2340 v2104 v2341 v689
    have v2343 : (f (T (H (S y)))) (R x) ≠ 0 := Covers.back v2342 (f (T (H (S y)))) v1971
    have v2344 : RowIncl (g (T (T y))) (g d) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g d) v2327 v2206 rc0 pa1 v2000 v2211 v2001 v26
    have v2345 : (g d) n = 0 := RowIncl.forward v2344 n gs
    have v2346 : (g d) (R x) = 0 := RowIncl.forward v2344 (R x) v2102
    have v2347 : RowIncl (atState g n) (atState g (R x)) := rowLine (T (T y)) d (atState k (M x)) (atState g n) (atState g (R x)) v306 (dark q) act gs v2345 v2102 v2346 v2186
    have v2348 : (atState g (R x)) = 0 := RowIncl.only v2347 (T y) v2339 a1
    have v2349 : (g (H (H (S y)))) (R x) = 0 := zeroRow (atState g (R x)) (H (H (S y))) v2348
    have v2350 : RowIncl (g (T (T y))) (g (H (S y))) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g (H (S y))) v2327 v2206 rc0 pa1 v2000 v2214 v2232 v26
    have v2351 : (g (H (S y))) (R x) = 0 := RowIncl.forward v2350 (R x) v2102
    have v2352 : RowIncl (g (T (T y))) (g (H e₀)) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g (H e₀)) v2327 v2206 rc0 pa1 v2000 v2215 v2233 v26
    have v2353 : (g (H e₀)) n = 0 := RowIncl.forward v2352 n gs
    have v2354 : (g (T (W' y))) n ≠ 0 := Edit.right1 v2257 (atState g n) v2096 gN
    have v2355 : (g (H (W' y))) n ≠ 0 := Edit.right1 v46 (atState g n) v2345 v2354
    have v2356 : ((atState g n).comp H) ≠ 0 := rowNonzero ((atState g n).comp H) (W' y) v2355
    have v2357 : RowIncl ((atState g n).comp H) ((atState f n).comp T) := rowLine (T y) e₀ (atState k x) ((atState g n).comp H) ((atState f n).comp T) v1640 v471 v465 v2331 v2353 fs v2041 v2356
    have v2358 : ((atState g n).comp H) d ≠ 0 := RowIncl.back v2357 d v711
    have v2359 : ((g (T (S y))).comp Z) x = 0 := zeroRow ((g (T (S y))).comp Z) x v1912
    have v2360 : (g (T (S y))) (P x) = 0 := Edit.left0 v890 (g (T (S y))) v2073 v2359
    have v2361 : (g (T (S y))) (R x) = 0 := Covers.forward v1969 (atState g (R x)) v2102
    have v2362 : RowIncl (g (T y)) (g (T (S y))) := rowLine (P x) (R x) (f (T y)) (g (T y)) (g (T (S y))) cdv p0 a0 p1 a1 v2360 v2361 v730
    have v2363 : ((g (T (H y))).comp J) ≠ 0 := rowNonzero ((g (T (H y))).comp J) (Q x) jb1
    have v2364 : RowIncl ((g (T (H y))).comp J) (g (T (S y))) := rowLine (P x) (R x) (f (T y)) ((g (T (H y))).comp J) (g (T (S y))) cdv p0 a0 obsdj1 obs0j1 v2360 v2361 v2363
    have v2365 : (g (T (S y))) = 0 := RowIncl.only v2364 (P (Q x)) v2335 v2074
    have v2366 : (g (T (S y))) (Q x) = 0 := zeroRow (g (T (S y))) (Q x) v2365
    have v2367 : (g (T (S y))) = 0 := RowIncl.only v2362 (Q x) b1 v2366
    have v2368 : (g (T (S y))) (Q (Q x)) = 0 := zeroRow (g (T (S y))) (Q (Q x)) v2367
    have v2369 : (T (S y)) = 0 := Covers.only v1969 (atState g (Q (Q x))) bb1 v2368
    have v2370 : ((atState g n).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g n).comp H) v2369
    have v2371 : ((atState g n).comp H) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState g n).comp H) v694 v2358 v2370
    have v2372 : (g (H (H (S y)))) ≠ 0 := rowNonzero (g (H (H (S y)))) n v2371
    have v2373 : RowIncl (g (H (H (S y)))) (g (H (S y))) := rowLine (Z u) (R x) (f (T (H (S y)))) (g (H (H (S y)))) (g (H (S y))) v1140 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v2343 v508 v2349 v1955 v2351 v2372
    have v2374 : (g (H (H (S y)))) (P (R x)) ≠ 0 := Covers.back v2332 (g (H (H (S y)))) v2371
    have v2375 : (g (H (S y))) = 0 := RowIncl.only v2373 (P (R x)) v2374 v2214
    have v2380 : Edit (S (H (T y))) (W' (H (T y))) e₁ (r (H (T y))) := wstep (H (T y))
    have v2393 : Covers (S (H (T y))) (W' (H (T y))) := Edit.eqForward v2380 cthr
    have v2398 : RowIncl (f (T (T y))) (f d) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f d) v2327 v2212 qc1 pa0 v1937 v2205 v2119 v347
    have v2399 : (f d) n = 0 := RowIncl.forward v2398 n fs
    have v2400 : RowIncl (atState f n) (atState g n) := rowLine (T (T y)) d (atState k (M x)) (atState f n) (atState g n) v306 (dark q) act fs v2399 gs v2345 v1313
    have v2401 : (f (T y)) n ≠ 0 := RowIncl.back v2400 (T y) v2339
    have v2402 : (f (H (T y))) (Q x) = 0 := RowIncl.forward v2328 (Q x) v1893
    have v2403 : (f (H (T y))) (Q n) = 0 := RowIncl.forward v2328 (Q n) v1957
    have v2404 : Covers (Q x) (Q n) := vecLine n (f (T y)) (f (H (T y))) (Q x) (Q n) v2401 v2329 v1709 b0 v2402 v2054 v2403 v369
    have v2405 : (g (T (H (S y)))) (Q x) ≠ 0 := Covers.back v2404 (g (T (H (S y)))) v1977
    have v2406 : (f d) (Q x) = 0 := RowIncl.forward v2398 (Q x) v1893
    have v2407 : RowIncl (atState g n) (atState f (Q x)) := rowLine (T (T y)) d (atState k (M x)) (atState g n) (atState f (Q x)) v306 (dark q) act gs v2345 v1893 v2406 v2186
    have v2408 : (atState f (Q x)) = 0 := RowIncl.only v2407 (T y) v2339 b0
    have v2409 : (f (H (H (S y)))) (Q x) = 0 := zeroRow (atState f (Q x)) (H (H (S y))) v2408
    have v2410 : RowIncl (f (T (T y))) (f (H (S y))) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f (H (S y))) v2327 v2212 qc1 pa0 v1937 v2208 v2121 v347
    have v2411 : (f (H (S y))) (Q x) = 0 := RowIncl.forward v2410 (Q x) v1893
    have v2412 : RowIncl (f (T (T y))) (f (H e₀)) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f (H e₀)) v2327 v2212 qc1 pa0 v1937 v2209 v2166 v347
    have v2413 : (f (H e₀)) n = 0 := RowIncl.forward v2412 n fs
    have v2414 : (f (T (W' y))) (P (Q x)) ≠ 0 := Edit.right1 v2257 (atState f (P (Q x))) v2039 v1901
    have v2415 : (f (T (W' y))) n ≠ 0 := Covers.back v32 (f (T (W' y))) v2414
    have v2416 : (f (H (W' y))) n ≠ 0 := Edit.right1 v46 (atState f n) v2399 v2415
    have v2417 : ((atState f n).comp H) ≠ 0 := rowNonzero ((atState f n).comp H) (W' y) v2416
    have v2418 : RowIncl ((atState f n).comp H) ((atState f n).comp T) := rowLine (T y) e₀ (atState k x) ((atState f n).comp H) ((atState f n).comp T) v1640 v471 v465 v2329 v2413 fs v2041 v2417
    have v2419 : ((atState f n).comp H) d ≠ 0 := RowIncl.back v2418 d v711
    have v2420 : ((atState f n).comp H) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f n).comp H) v2369
    have v2421 : ((atState f n).comp H) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState f n).comp H) v694 v2419 v2420
    have v2422 : (f (H (H (S y)))) ≠ 0 := rowNonzero (f (H (H (S y)))) n v2421
    have v2423 : RowIncl (f (H (H (S y)))) (f (H (S y))) := rowLine (Z u) (Q x) (g (T (H (S y)))) (f (H (H (S y)))) (f (H (S y))) v1140 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v2405 v1046 v2409 v2017 v2411 v2422
    have v2424 : (f (H (H (S y)))) (P (R x)) ≠ 0 := Covers.back v2332 (f (H (H (S y)))) v2421
    have v2425 : (f (H (S y))) = 0 := RowIncl.only v2423 (P (R x)) v2424 v2208
    by_cases cthb : β (H (T y)) = 0
    · have v918 : (M (R x)) ≠ 0 := vecNonzero (M (R x)) (f (T (H y))) ma0
      have v2448 : (g (H (H y))) n ≠ 0 := Edit.right1 v243 (atState g n) v2345 gN
      have v2449 : (g (H d)) n ≠ 0 := Edit.offset0 v1157 (atState g n) v2331 v2448
      have v2450 : (g (H (T y))) (Q (P x)) = 0 := RowIncl.forward v2330 (Q (P x)) qp1
      have v2451 : (g (H (T y))) (Q (R x)) = 0 := RowIncl.forward v2330 (Q (R x)) qa1
      have v2452 : RowIncl ((g (H (T y))).comp Q) ((g (T (H y))).comp J) := rowLine (P x) (R x) (f (T y)) ((g (H (T y))).comp Q) ((g (T (H y))).comp J) cdv p0 a0 v2450 v2451 obsdj1 obs0j1 v1506
      have v2453 : ((g (H (T y))).comp Q) n ≠ 0 := RowIncl.back v2452 n v2338
      have v2454 : (g (H (T y))) (Q x) ≠ 0 := Covers.back v2404 (g (H (T y))) v2453
      have v2455 : (g (H (S y))) (Q x) = 0 := zeroRow (g (H (S y))) (Q x) v2375
      have v2456 : (g (H e₀)) (Q x) ≠ 0 := Edit.offset1 v1162 (atState g (Q x)) v2454 v2455
      have v2457 : (g (H e₀)) ≠ 0 := rowNonzero (g (H e₀)) (Q x) v2456
      have v2458 : (g (T (H y))) (R x) = 0 := zeroRow (atState g (R x)) (T (H y)) v2348
      have v2459 : (g (T (H (T y)))) (R x) = 0 := zeroRow (atState g (R x)) (T (H (T y))) v2348
      have v2460 : (M (Z x)) ≠ 0 := vecNonzero (M (Z x)) (k (S (H y))) obs2u2
      have v2462 : Covers (S (H (T y))) (T (H (T y))) := Edit.eqBack v1846 cthb
      have v2463 : (f (T (H (T y)))) (R (M (Z x))) = 0 := Covers.forward v2462 (atState f (R (M (Z x)))) obs2u00
      have v2464 : (g (T (H (T y)))) (Q (M (Z x))) = 0 := Covers.forward v2462 (atState g (Q (M (Z x)))) obs2u11
      have v2466 : (g (T (H (T y)))) (R (M (Z x))) = 0 := Covers.forward v2462 (atState g (R (M (Z x)))) obs2u01
      have v2467 : RowIncl ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) := rowLine (M (Z x)) (M (R x)) ((f (T (H (T y)))).comp R) ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) v2460 v2463 rma0 v2464 qma1 v2466 rma1 v2161
      have v2468 : ((g (T (H (T y)))).comp R) = 0 := RowIncl.only v2467 n (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
      have v2469 : ((g (T (H (T y)))).comp R) (Q x) = 0 := zeroRow ((g (T (H (T y)))).comp R) (Q x) v2468
      have v2470 : (g (T (H (T y)))) n = 0 := Covers.forward v1898 (g (T (H (T y)))) v2469
      have v2471 : RowIncl (g (T (T y))) (g (T (H (T y)))) := rowLine (R x) n (g (T (H y))) (g (T (T y))) (g (T (H (T y)))) v689 v2458 gN v2102 gs v2459 v2470 v26
      have v2472 : (g (T (H (T y)))) (Q (P x)) = 0 := RowIncl.forward v2471 (Q (P x)) qp1
      have v2473 : (g (T (H (T y)))) (Q (R x)) = 0 := RowIncl.forward v2471 (Q (R x)) qa1
      have v2474 : RowIncl ((g (T (H (T y)))).comp Q) (g (T y)) := rowLine (P x) (R x) (f (T y)) ((g (T (H (T y)))).comp Q) (g (T y)) cdv p0 a0 v2472 v2473 p1 a1 v2161
      have v2475 : (g (T y)) (M (R x)) = 0 := RowIncl.forward v2474 (M (R x)) qma1
      have v2476 : Edit (T (H y)) (S (H y)) e₀ (β (H y)) := sstep (H y)
      have v2477 : (k (T (H y))) (J (Z x)) = 0 := (bil (T (H y)) (J (Z x))).mpr (Or.inl (kh q))
      have v2479 : β (H y) ≠ 0 := Edit.scalar01 v2476 (atState k (J (Z x))) v2477 obs2j2
      have v2480 : (W' (H (T y))) ≠ 0 := vecNonzero (W' (H (T y))) (atState f (R (M (W x)))) obswu00
      have v2481 : Covers (T (H (T y))) (S (H (T y))) := Edit.eqForward v1846 cthb
      have v2482 : (k (S (H (T y)))) (M x) = 0 := Covers.forward v2481 (atState k (M x)) (quietT (H (T y)))
      have v2483 : (k (W' (H (T y)))) (M x) = 0 := Covers.forward v2393 (atState k (M x)) v2482
      have v2484 : RowIncl (g (H (H (S y)))) (g d) := rowLine (Z u) (R x) (f (T (H (S y)))) (g (H (H (S y)))) (g d) v1140 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v2343 v508 v2349 v986 v2346 v2372
      have v2485 : (g d) = 0 := RowIncl.only v2484 (P (R x)) v2374 v2211
      have v2486 : (g d) (Q x) = 0 := zeroRow (g d) (Q x) v2485
      have v2487 : RowIncl (atState g n) (atState f (P (R x))) := rowLine d (H e₀) (atState g (Q x)) (atState g n) (atState f (P (R x))) v1306 v2486 v2456 v2345 v2353 v2205 v2209 v2186
      have v2488 : Edit (H (H (T y))) (W' (H (T y))) e₀ (r₂ (H (T y))) := wbaseR (H (T y))
      have v2489 : (k (H (H (T y)))) x = 0 := Covers.forward v2324 (atState k x) v2010
      have v2490 : (k (S (H (T y)))) x = 0 := Covers.forward v2481 (atState k x) v2010
      have v2491 : (k (W' (H (T y)))) x = 0 := Covers.forward v2393 (atState k x) v2490
      have v2492 : r₂ (H (T y)) = 0 := Edit.scalar00 v2488 (atState k x) v2489 v2491 v465
      have v2493 : Covers (H (H (T y))) (W' (H (T y))) := Edit.eqForward v2488 v2492
      have v2494 : (g (H (H (T y)))) (Q (M (Z x))) = 0 := Covers.forward v2324 (atState g (Q (M (Z x)))) v2464
      have v2495 : (g (H (H (T y)))) (Q (M (R x))) = 0 := Covers.forward v2324 (atState g (Q (M (R x)))) qma1
      have v2496 : (g (H (H (T y)))) (R (M (Z x))) = 0 := Covers.forward v2324 (atState g (R (M (Z x)))) v2466
      have v2497 : (g (H (H (T y)))) (R (M (R x))) = 0 := Covers.forward v2324 (atState g (R (M (R x)))) rma1
      have v2498 : ((g (H (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (H (H (T y)))).comp Q) (M (J x)) obsju11
      have v2499 : RowIncl ((g (H (H (T y)))).comp Q) ((g (H (H (T y)))).comp R) := rowLine (M (Z x)) (M (R x)) ((f (T (H (T y)))).comp R) ((g (H (H (T y)))).comp Q) ((g (H (H (T y)))).comp R) v2460 v2463 rma0 v2494 v2495 v2496 v2497 v2498
      have v2500 : ((g (H (H (T y)))).comp R) = 0 := RowIncl.only v2499 (M (J x)) obsju11 obsju01
      have v2501 : ((g (H (H (T y)))).comp R) (Q x) = 0 := zeroRow ((g (H (H (T y)))).comp R) (Q x) v2500
      have v2502 : (g (H (H (T y)))) n = 0 := Covers.forward v1898 (g (H (H (T y)))) v2501
      have v2503 : (g (W' (H (T y)))) n = 0 := Covers.forward v2493 (atState g n) v2502
      have v2504 : (f (W' (H (T y)))) (P (R x)) = 0 := RowIncl.forward v2487 (W' (H (T y))) v2503
      have v2505 : (f (W' (H (T y)))) (R (M (Z x))) = 0 := Covers.forward v2393 (atState f (R (M (Z x)))) obs2u00
      have v2506 : RowIncl (f (H (H (S y)))) (f d) := rowLine (Z u) (Q x) (g (T (H (S y)))) (f (H (H (S y)))) (f d) v1140 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v2405 v1046 v2409 v1047 v2406 v2422
      have v2507 : (f d) = 0 := RowIncl.only v2506 (P (R x)) v2424 v2205
      have v2508 : (f d) (R (M (Z x))) = 0 := zeroRow (f d) (R (M (Z x))) v2507
      have v2509 : (f (T d)) (P (R x)) ≠ 0 := Covers.back v2332 (f (T d)) v711
      have v2510 : (atState f (P (R x))) ≠ 0 := rowNonzero (atState f (P (R x))) (T d) v2509
      have v2511 : RowIncl (atState f (P (R x))) (atState f (R (M (Z x)))) := rowLine (W' (H (T y))) d (atState k (M x)) (atState f (P (R x))) (atState f (R (M (Z x)))) v2480 v2483 act v2504 v2205 v2505 v2508 v2510
      have v2512 : (f (T (T y))) (R (M (Z x))) = 0 := RowIncl.forward v2511 (T (T y)) pa0
      have v2514 : (g (S (H y))) (R x) = 0 := zeroRow (atState g (R x)) (S (H y)) v2348
      have v2515 : RowIncl ((g (T (H (T y)))).comp Q) (g (S (H y))) := rowLine (M (Z x)) (R x) ((f (T (T y))).comp R) ((g (T (H (T y)))).comp Q) (g (S (H y))) v2460 v2512 aa0 v2464 v2473 obs2u1 v2514 v2161
      have v2516 : (g (S (H y))) (M (R x)) = 0 := RowIncl.forward v2515 (M (R x)) qma1
      have v2517 : (g e₀) (M (R x)) = 0 := Edit.zeroOffset v2476 (atState g (M (R x))) v2479 ma1 v2516
      have v2518 : RowIncl ((atState f n).comp T) (atState g (M (R x))) := rowLine (T y) e₀ (atState k x) ((atState f n).comp T) (atState g (M (R x))) v1640 v471 v465 fs v2041 v2475 v2517 v795
      have v2519 : (g d) (M (R x)) = 0 := zeroRow (g d) (M (R x)) v2485
      have v2520 : (atState g (M (R x))) = 0 := RowIncl.only v2518 d v711 v2519
      have v2521 : (g (H d)) (M (R x)) = 0 := zeroRow (atState g (M (R x))) (H d) v2520
      have v2522 : (g (H e₀)) (M (R x)) = 0 := zeroRow (atState g (M (R x))) (H e₀) v2520
      have v2523 : (g d) (R n) = 0 := RowIncl.forward v2344 (R n) v1972
      have v2524 : RowIncl (atState f n) (atState g (R n)) := rowLine (T (T y)) d (atState k (M x)) (atState f n) (atState g (R n)) v306 (dark q) act fs v2399 v1972 v2523 v1313
      have v2525 : (atState g (R n)) = 0 := RowIncl.only v2524 (T d) v711 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
      have v2526 : (g (H d)) (R n) = 0 := zeroRow (atState g (R n)) (H d) v2525
      have v2527 : (g (H e₀)) (R n) = 0 := RowIncl.forward v2352 (R n) v1972
      have v2528 : Covers (M (R x)) (R n) := vecLine n (g (H d)) (g (H e₀)) (M (R x)) (R n) v2449 v2353 v2457 v2521 v2522 v2526 v2527 v918
      have v2529 : (f (H (T y))) (R (P x)) = 0 := RowIncl.forward v2328 (R (P x)) rp0
      have v2530 : (f (H (T y))) (R (Q x)) = 0 := RowIncl.forward v2328 (R (Q x)) rb0
      have v2531 : ((f (H (T y))).comp R) ≠ 0 := rowNonzero ((f (H (T y))).comp R) (J x) rc0
      have v2532 : RowIncl ((f (H (T y))).comp R) (f (T y)) := rowLine (P x) (Q x) (g (T y)) ((f (H (T y))).comp R) (f (T y)) cdv p1 b1 v2529 v2530 p0 b0 v2531
      have v2533 : ((f (H (T y))).comp R) n ≠ 0 := RowIncl.back v2532 n v2401
      have v2534 : (f (H (S y))) (R n) = 0 := zeroRow (f (H (S y))) (R n) v2425
      have v2535 : (f (H e₀)) (R n) ≠ 0 := Edit.offset1 v1162 (atState f (R n)) v2533 v2534
      have v2536 : (f (H e₀)) (M (R x)) ≠ 0 := Covers.back v2528 (f (H e₀)) v2535
      have v2537 : (f (H e₀)) u ≠ 0 := Edit.offset0 v60 (f (H e₀)) v2209 v2536
      have v2538 : (f (H e₀)) (P (Q x)) = 0 := RowIncl.forward v2412 (P (Q x)) pb0
      have v2539 : (g d) (R (Q x)) = 0 := RowIncl.forward v2344 (R (Q x)) rb1
      have v2540 : (g (H e₀)) (R (Q x)) = 0 := RowIncl.forward v2352 (R (Q x)) rb1
      have v2541 : (f d) (R (P x)) = 0 := RowIncl.forward v2398 (R (P x)) rp0
      have v2542 : (f (H e₀)) (R (P x)) = 0 := RowIncl.forward v2412 (R (P x)) rp0
      have v2543 : (g (T d)) (R (Q x)) ≠ 0 := Covers.back v1898 (g (T d)) v362
      have v2544 : (atState g (R (Q x))) ≠ 0 := rowNonzero (atState g (R (Q x))) (T d) v2543
      have v2545 : RowIncl (atState g (R (Q x))) (atState f (R (P x))) := rowLine d (H e₀) (atState g (Q x)) (atState g (R (Q x))) (atState f (R (P x))) v1306 v2486 v2456 v2539 v2540 v2541 v2542 v2544
      have v2546 : (f (T (H (T y)))) (R (P x)) = 0 := RowIncl.forward v2545 (T (H (T y))) v2469
      have v2547 : (f d) (R (Q x)) = 0 := RowIncl.forward v2398 (R (Q x)) rb0
      have v2548 : (f (H e₀)) (R (Q x)) = 0 := RowIncl.forward v2412 (R (Q x)) rb0
      have v2549 : RowIncl (atState g (R (Q x))) (atState f (R (Q x))) := rowLine d (H e₀) (atState g (Q x)) (atState g (R (Q x))) (atState f (R (Q x))) v1306 v2486 v2456 v2539 v2540 v2547 v2548 v2544
      have v2550 : (f (T (H (T y)))) (R (Q x)) = 0 := RowIncl.forward v2549 (T (H (T y))) v2469
      have v2551 : RowIncl ((f (T (H (T y)))).comp R) (f (T y)) := rowLine (P x) (Q x) (g (T y)) ((f (T (H (T y)))).comp R) (f (T y)) cdv p1 b1 v2546 v2550 p0 b0 v2247
      have v2552 : (f (T y)) (M (Q x)) = 0 := RowIncl.forward v2551 (M (Q x)) rmb0
      have v2553 : (g (T y)) (M (Z x)) = 0 := RowIncl.forward v2474 (M (Z x)) v2464
      have v2555 : (f (S (H y))) (Q x) = 0 := zeroRow (atState f (Q x)) (S (H y)) v2408
      have v2556 : RowIncl ((f (T (H (T y)))).comp R) (f (S (H y))) := rowLine (M (Z x)) (Q x) (g (T y)) ((f (T (H (T y)))).comp R) (f (S (H y))) v2460 v2553 b1 v2463 v2550 obs2u0 v2555 v2247
      have v2557 : (f (S (H y))) (M (Q x)) = 0 := RowIncl.forward v2556 (M (Q x)) rmb0
      have v2558 : (f e₀) (M (Q x)) = 0 := Edit.zeroOffset v2476 (atState f (M (Q x))) v2479 mb0 v2557
      have v2559 : RowIncl ((atState f n).comp T) (atState f (M (Q x))) := rowLine (T y) e₀ (atState k x) ((atState f n).comp T) (atState f (M (Q x))) v1640 v471 v465 fs v2041 v2552 v2558 v795
      have v2560 : (f d) (M (Q x)) = 0 := zeroRow (f d) (M (Q x)) v2507
      have v2561 : (atState f (M (Q x))) = 0 := RowIncl.only v2559 d v711 v2560
      have v2562 : (f (H e₀)) (M (Q x)) = 0 := zeroRow (atState f (M (Q x))) (H e₀) v2561
      have v2563 : (f (H e₀)) u = 0 := Edit.zeroOffset v40 (f (H e₀)) (fun e => fN (rowB.mp e)) v2538 v2562
      exact (v2537 v2563)
    have v2309 : (k (T (W' y))) (J (M (Z x))) = 0 := (bil (T (W' y)) (J (M (Z x)))).mpr (Or.inl (quietT (W' y)))
    have v2310 : (k (S (H (H y)))) (R (J x)) = 0 := (bil (S (H (H y))) (R (J x))).mpr (Or.inr v106)
    have v2311 : (k (S (H (H y)))) (Q (J x)) = 0 := (bil (S (H (H y))) (Q (J x))).mpr (Or.inr v144)
    have v2312 : RowIncl (k (S (W' y))) (k (S (H (H y)))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k (S (H (H y)))) v219 rc1 qc1 v459 v460 v2310 v2311 v462
    have v2313 : (k (S (W' y))) (J (M (Z x))) ≠ 0 := RowIncl.back v2312 (J (M (Z x))) obs2uj2
    have v2314 : (k e₀) (J (M (Z x))) ≠ 0 := Edit.offset0 v456 (atState k (J (M (Z x)))) v2309 v2313
    have v2315 : (k (T (H (T y)))) (J (M (Z x))) = 0 := (bil (T (H (T y))) (J (M (Z x)))).mpr (Or.inl (quietT (H (T y))))
    have v2316 : (k (S (H (T y)))) (J (M (Z x))) ≠ 0 := Edit.rightHit v1846 (atState k (J (M (Z x)))) cthb v2314 v2315
    have v2317 : v₀ (M (Z x)) ≠ 0 := Edit.scalar01 v1653 (k (S (H (T y)))) obs2u02 v2316
    have v2376 : (g (H (S y))) (Q (J x)) = 0 := zeroRow (g (H (S y))) (Q (J x)) v2375
    have v2377 : (g (H e₀)) (Q (J x)) ≠ 0 := Edit.offset1 v1162 (atState g (Q (J x))) qc1 v2376
    have v2378 : ((g (T (T y))).comp R) (M (W x)) = 0 := zeroRow ((g (T (T y))).comp R) (M (W x)) v1943
    have v2379 : (g (H e₀)) (R (M (W x))) = 0 := RowIncl.forward v2352 (R (M (W x))) v2378
    have v2381 : Covers (W' (H (T y))) (S (H (T y))) := Edit.eqBack v2380 cthr
    have v2382 : (k (S (H (T y)))) (R (M (W x))) = 0 := Covers.forward v2381 (atState k (R (M (W x)))) obswu02
    have v2383 : (k (S (H (T y)))) (M x) ≠ 0 := Edit.rightHit v1846 (atState k (M x)) cthb v1246 (quietT (H (T y)))
    have v2384 : (k (H y)) (R (M (W x))) = 0 := rankR0 (bil (S (H (T y))) (R (M (W x)))) v2382 v2383
    have v2385 : (k y) (R (M (W x))) = 0 := (bil y (R (M (W x)))).mpr (Or.inr v2384)
    have v2386 : ((g (T (T y))).comp R) (M (Z x)) = 0 := zeroRow ((g (T (T y))).comp R) (M (Z x)) v1943
    have v2387 : (g (H e₀)) (R (M (Z x))) = 0 := RowIncl.forward v2352 (R (M (Z x))) v2386
    have v2388 : (k (H y)) (R (M (Z x))) = 0 := rankR0 (bil (S (H (T y))) (R (M (Z x)))) obs2u02 v2383
    have v2389 : (k y) (R (M (Z x))) = 0 := (bil y (R (M (Z x)))).mpr (Or.inr v2388)
    have v2391 : (R (M (W x))) ≠ 0 := vecNonzero (R (M (W x))) (f (W' (H (T y)))) obswu00
    have v2392 : Covers (R (M (W x))) (R (M (Z x))) := vecLine (Q (J x)) (g (H e₀)) (k y) (R (M (W x))) (R (M (Z x))) v2377 v145 v77 v2379 v2385 v2387 v2389 v2391
    have v2394 : (f (S (H (T y)))) (R (M (W x))) ≠ 0 := Covers.back v2393 (atState f (R (M (W x)))) obswu00
    have v2395 : (R (M (Z x))) = 0 := Covers.only v2392 (f (S (H (T y)))) v2394 obs2u00
    have v2396 : (f (T (H y))) (R (M (Z x))) = 0 := zeroVec (R (M (Z x))) (f (T (H y))) v2395
    have v2397 : (f (T (H y))) (J (M (Z x))) ≠ 0 := Edit.rightHit v1653 (f (T (H y))) v2317 v1900 v2396
    have v2426 : (f (H (S y))) (R (J x)) = 0 := zeroRow (f (H (S y))) (R (J x)) v2425
    have v2427 : (f (H e₀)) (R (J x)) ≠ 0 := Edit.offset1 v1162 (atState f (R (J x))) rc0 v2426
    have v2428 : ((f (T (T y))).comp Q) (M (W x)) = 0 := zeroRow ((f (T (T y))).comp Q) (M (W x)) v1892
    have v2429 : (f (H e₀)) (Q (M (W x))) = 0 := RowIncl.forward v2412 (Q (M (W x))) v2428
    have v2430 : (k (S (H (T y)))) (Q (M (W x))) = 0 := Covers.forward v2381 (atState k (Q (M (W x)))) obswu12
    have v2431 : (k (H y)) (Q (M (W x))) = 0 := rankR0 (bil (S (H (T y))) (Q (M (W x)))) v2430 v2383
    have v2432 : (k y) (Q (M (W x))) = 0 := (bil y (Q (M (W x)))).mpr (Or.inr v2431)
    have v2433 : ((f (T (T y))).comp Q) (M (Z x)) = 0 := zeroRow ((f (T (T y))).comp Q) (M (Z x)) v1892
    have v2434 : (f (H e₀)) (Q (M (Z x))) = 0 := RowIncl.forward v2412 (Q (M (Z x))) v2433
    have v2435 : (k (H y)) (Q (M (Z x))) = 0 := rankR0 (bil (S (H (T y))) (Q (M (Z x)))) obs2u12 v2383
    have v2436 : (k y) (Q (M (Z x))) = 0 := (bil y (Q (M (Z x)))).mpr (Or.inr v2435)
    have v2438 : (Q (M (W x))) ≠ 0 := vecNonzero (Q (M (W x))) (g (W' (H (T y)))) obswu11
    have v2439 : Covers (Q (M (W x))) (Q (M (Z x))) := vecLine (R (J x)) (f (H e₀)) (k y) (Q (M (W x))) (Q (M (Z x))) v2427 v160 v77 v2429 v2432 v2434 v2436 v2438
    have v2440 : (g (S (H (T y)))) (Q (M (W x))) ≠ 0 := Covers.back v2393 (atState g (Q (M (W x)))) obswu11
    have v2442 : (Q (M (Z x))) = 0 := Covers.only v2439 (g (S (H (T y)))) v2440 obs2u11
    have v2443 : (g (T (T y))) (Q (M (Z x))) = 0 := zeroVec (Q (M (Z x))) (g (T (T y))) v2442
    have v2444 : (f (T (T y))) (R (M (Z x))) = 0 := zeroVec (R (M (Z x))) (f (T (T y))) v2395
    have v2445 : RowIncl ((g (T (T y))).comp Q) ((f (T (T y))).comp R) := rowLine (P x) (M (Z x)) ((f (T (H y))).comp J) ((g (T (T y))).comp Q) ((f (T (T y))).comp R) cdv obsdj0 v2397 qp1 v2443 rp0 v2444 v685
    have v2446 : ((f (T (T y))).comp R) (R x) = 0 := RowIncl.forward v2445 (R x) qa1
    exact (aa0 v2446)
  have v165 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v164 R
  have v203 : ((g (T (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (T y)))).comp R) noJ
  have v209 : (R (M (J x))) ≠ 0 := vecNonzero (R (M (J x))) (f (H (H (T y)))) obsju00
  have v578 : Edit (Q (P x)) (Q (M x)) (Q u) (v x) := Edit.map v164 Q
  have v610 : Covers n (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (Q x)) aa0 aa1 v26 fs gs rb0 rb1 nn
  have v880 : Edit (S y) (W' y) e₁ (r y) := wstep y
  have v1906 : (f (T (H y))) (P u₁) ≠ 0 := Edit.offset1 v187 (f (T (H y))) v1901 v1902
  have v1907 : (P u₁) ≠ 0 := vecNonzero (P u₁) (f (T (H y))) v1906
  have v1908 : Covers (P u₁) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P u₁) n aa0 aa1 v26 v1904 v1905 fs gs v1907
  have v1916 : (k (H (H (T y)))) (R (P (J x))) = 0 := (bil (H (H (T y))) (R (P (J x)))).mpr (Or.inr v205)
  have v1918 : (k (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v166 (k (H (H (T y)))) v169 v1916 obsju02
  have v1919 : (k (H (H (T y)))) (R (J x)) = 0 := (bil (H (H (T y))) (R (J x))).mpr (Or.inr v106)
  have v1920 : (k (H (H (T y)))) (R (R x)) = 0 := Edit.left0 v102 (k (H (H (T y)))) v1918 v1919
  have v1922 : (k (H (H (T y)))) (M x) ≠ 0 := Edit.rightHit v1439 (atState k (M x)) cthr act (quietT (H (T y)))
  have v1923 : (k (H y)) (R (R x)) = 0 := rankR0 (bil (H (H (T y))) (R (R x))) v1920 v1922
  have v1924 : (k y) (R (R x)) = 0 := (bil y (R (R x))).mpr (Or.inr v1923)
  have v1925 : ((f (T (T y))).comp Q) u = 0 := zeroRow ((f (T (T y))).comp Q) u v1892
  have v1926 : (k (H (H (T y)))) (Q (P (J x))) = 0 := (bil (H (H (T y))) (Q (P (J x)))).mpr (Or.inr v152)
  have v1928 : (k (H (H (T y)))) (Q u) = 0 := Edit.zeroOffset v148 (k (H (H (T y)))) v169 v1926 obsju12
  have v1929 : (k (H y)) (Q u) = 0 := rankR0 (bil (H (H (T y))) (Q u)) v1928 v1922
  have v1930 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr v1929)
  have v1931 : (k (H (H (T y)))) (R (M x)) = 0 := (bil (H (H (T y))) (R (M x))).mpr (Or.inr v157)
  have v1932 : (k (H (H (T y)))) (R (P x)) = 0 := Edit.left0 v165 (k (H (H (T y)))) v1918 v1931
  have v1933 : (k (H y)) (R (P x)) = 0 := rankR0 (bil (H (H (T y))) (R (P x))) v1932 v1922
  have v1934 : (k y) (R (P x)) = 0 := (bil y (R (P x))).mpr (Or.inr v1933)
  have v1935 : Covers (Q u) (R (P x)) := vecLine (R (R x)) (f (T (T y))) (k y) (Q u) (R (P x)) aa0 v1924 v77 v1925 v1930 rp0 v1934 v1461
  have v1936 : (f (T (H (T y)))) (R (P x)) = 0 := Covers.forward v1935 (f (T (H (T y)))) v408
  have v1938 : Covers (Q (J x)) (R (P x)) := vecLine (R (R x)) (f (T (T y))) (k y) (Q (J x)) (R (P x)) aa0 v1924 v77 v1937 v145 rp0 v1934 v1362
  have v1939 : (f (H (T y))) (R (P x)) = 0 := Covers.forward v1938 (f (H (T y))) qc0
  have v1940 : Covers (Q (J x)) (R (P x)) := vecLine (R (J x)) (f (H (T y))) (k y) (Q (J x)) (R (P x)) rc0 v160 v77 qc0 v145 v1939 v1934 v1362
  have v1941 : (g d) (R u) = 0 := Edit.zeroOffset v1439 (atState g (R u)) cthr v366 v172
  have v1944 : ((g (T (T y))).comp R) (M x) = 0 := zeroRow ((g (T (T y))).comp R) (M x) v1943
  have v1945 : (g d) (R (M x)) = 0 := Edit.zeroOffset v35 (atState g (R (M x))) rt v1944 rq1
  have v1946 : (g d) (R (P x)) = 0 := Edit.left0 v165 (g d) v1941 v1945
  have v1947 : (g (H (T y))) (R (P x)) = 0 := Edit.right0 v35 (atState g (R (P x))) v1946 rp1
  have v1948 : (R (P x)) = 0 := Covers.only v1940 (g (H (T y))) qc1 v1947
  have v1949 : (f (T (H y))) (R (P x)) = 0 := zeroVec (R (P x)) (f (T (H y))) v1948
  have v1950 : v₀ (P x) = 0 := Edit.scalar00 v529 (f (T (H y))) v1949 obsdj0 v1900
  have v1951 : Covers (R (P x)) (J (P x)) := Edit.eqForward v529 v1950
  have v1952 : (g (T (H (H y)))) (R (P x)) = 0 := zeroVec (R (P x)) (g (T (H (H y)))) v1948
  have v1953 : (g (T (H (H y)))) (J (P x)) = 0 := Covers.forward v1951 (g (T (H (H y)))) v1952
  have v1956 : (g (H (S y))) (Z (P x)) = 0 := Edit.left0 v1743 (g (H (S y))) v1955 obsu21
  have v1975 : (g (T (H (S y)))) (R n) = 0 := RowIncl.forward v1974 (T (H (S y))) (shiftE (S y) zg)
  have v1978 : (g (T (H (S y)))) ≠ 0 := rowNonzero (g (T (H (S y)))) (Q n) v1977
  have v1979 : Covers (Z u) (Z (M (R x))) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z u) (Z (M (R x))) v1971 v1975 v1978 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) zma0 zma1 v1140
  have v1980 : (g (H (S y))) (Z (M (R x))) = 0 := Covers.forward v1979 (g (H (S y))) v1955
  have v1981 : ((g (T (H (H y)))).comp J) ≠ 0 := rowNonzero ((g (T (H (H y)))).comp J) n (fun e => gN ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mp e))
  have v1982 : RowIncl ((g (T (H (H y)))).comp J) ((g (H (S y))).comp Z) := rowLine (P x) (M (R x)) ((f (T (H (T y)))).comp R) ((g (T (H (H y)))).comp J) ((g (H (S y))).comp Z) cdv v1936 rma0 v1953 jma1 v1956 v1980 v1981
  have v1983 : Covers (Z u) (Z n) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z u) (Z n) v1971 v1975 v1978 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1) v1140
  have v1984 : (g (H (S y))) (Z n) = 0 := Covers.forward v1983 (g (H (S y))) v1955
  have v1985 : ((g (H (S y))).comp Z) = 0 := RowIncl.only v1982 n (fun e => gN ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mp e)) v1984
  have v1986 : ((g (H (S y))).comp Z) (Q x) = 0 := zeroRow ((g (H (S y))).comp Z) (Q x) v1985
  have v1987 : (g d) (Z (Q x)) = 0 := Edit.zeroOffset v486 (atState g (Z (Q x))) v694 ze1 v1986
  have v1988 : (g d) (P (Q x)) = 0 := Edit.left0 v787 (g d) v1915 v1987
  have v1989 : (g d) (P (L' x)) = 0 := zeroVec (P (L' x)) (g d) noL
  have v1990 : (g d) (P u₁) = 0 := Edit.zeroOffset v187 (g d) v1903 v1988 v1989
  have v1991 : (g (T (H (T y)))) (R (P x)) = 0 := zeroVec (R (P x)) (g (T (H (T y)))) v1948
  have v1992 : RowIncl ((g (T (H (H y)))).comp J) ((g (T (H (T y)))).comp R) := rowLine (P x) (M (R x)) ((f (T (H (T y)))).comp R) ((g (T (H (H y)))).comp J) ((g (T (H (T y)))).comp R) cdv v1936 rma0 v1953 jma1 v1991 rma1 v1981
  have v1993 : ((g (T (H (T y)))).comp R) = 0 := RowIncl.only v1992 n (fun e => gN ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mp e)) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v1994 : ((g (T (H (T y)))).comp R) (Q x) = 0 := zeroRow ((g (T (H (T y)))).comp R) (Q x) v1993
  have v1995 : (g (T (H (T y)))) n = 0 := Covers.forward v1898 (g (T (H (T y)))) v1994
  have v1996 : ((g (T (T y))).comp R) u = 0 := zeroRow ((g (T (T y))).comp R) u v1943
  have v1997 : (g (H (T y))) (R u) = 0 := Edit.right0 v35 (atState g (R u)) v1941 v1996
  have v1998 : (k (H y)) (R u) = 0 := rankR0 (bil (H (H (T y))) (R u)) v1918 v1922
  have v1999 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr v1998)
  have v2002 : (g d) (R (R x)) = 0 := Edit.left0 v102 (g d) v1941 v2001
  have v2003 : (g (H (T y))) (R (R x)) = 0 := Edit.right0 v35 (atState g (R (R x))) v2002 aa1
  have v2004 : Covers (R u) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R u) (R (R x)) qc1 v145 v77 v1997 v1999 v2003 v1924 v237
  have v2005 : (g (T (H (T y)))) (R (R x)) = 0 := Covers.forward v2004 (g (T (H (T y)))) v366
  have v2006 : RowIncl (g (T (T y))) (g (T (H (T y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (T (H (T y)))) nn fs aa0 gs aa1 v1995 v2005 v26
  have v2007 : (g (T (H (T y)))) (P u₁) = 0 := RowIncl.forward v2006 (P u₁) v1905
  have v2008 : (g (H (H (T y)))) (P u₁) = 0 := Edit.right0 v1439 (atState g (P u₁)) v1990 v2007
  have v2009 : (g (H (H (T y)))) n = 0 := Covers.forward v1908 (g (H (H (T y)))) v2008
  have v2011 : Covers (T (T y)) (T (H (T y))) := vecLine (T (H y)) (atState g n) (atState k x) (T (T y)) (T (H (T y))) gN v96 v97 gs v99 v1995 v2010 v306
  have v2012 : (f (T (H (T y)))) n = 0 := Covers.forward v2011 (atState f n) fs
  have v2018 : (f (H (S y))) (Z (P x)) = 0 := Edit.left0 v1743 (f (H (S y))) v2017 obsu20
  have v2019 : (f (H (S y))) (Z (M (R x))) = 0 := Covers.forward v1979 (f (H (S y))) v2017
  have v2020 : RowIncl ((g (T (H (H y)))).comp J) ((f (H (S y))).comp Z) := rowLine (P x) (M (R x)) ((f (T (H (T y)))).comp R) ((g (T (H (H y)))).comp J) ((f (H (S y))).comp Z) cdv v1936 rma0 v1953 jma1 v2018 v2019 v1981
  have v2021 : (f (H (S y))) (Z n) = 0 := Covers.forward v1983 (f (H (S y))) v2017
  have v2022 : ((f (H (S y))).comp Z) = 0 := RowIncl.only v2020 n (fun e => gN ((axisB ((g (T (H (H y)))).comp J) jma1 jmb1).mp e)) v2021
  have v2023 : ((f (H (S y))).comp Z) (Q x) = 0 := zeroRow ((f (H (S y))).comp Z) (Q x) v2022
  have v2024 : (f d) (Z (Q x)) = 0 := Edit.zeroOffset v486 (atState f (Z (Q x))) v694 ze0 v2023
  have v2025 : (f d) (P (Q x)) = 0 := Edit.left0 v787 (f d) v2015 v2024
  have v2026 : (f d) (P (L' x)) = 0 := zeroVec (P (L' x)) (f d) noL
  have v2027 : (f d) (P u₁) = 0 := Edit.zeroOffset v187 (f d) v1903 v2025 v2026
  have v2028 : (f (H (T y))) (P u₁) = 0 := Edit.right0 v35 (atState f (P u₁)) v2027 v1904
  have v2029 : (f (H (T y))) n = 0 := Covers.forward v1908 (f (H (T y))) v2028
  have v2030 : Covers (Q (J x)) (Q u) := vecLine (R (R x)) (f (T (T y))) (k y) (Q (J x)) (Q u) aa0 v1924 v77 v1937 v145 v1925 v1930 v1362
  have v2031 : (f (H (T y))) (Q u) = 0 := Covers.forward v2030 (f (H (T y))) qc0
  have v2032 : (f (T (H (T y)))) ≠ 0 := rowNonzero (f (T (H (T y)))) (R (M (R x))) rma0
  have v2033 : RowIncl (f (T (H (T y)))) (f (H (T y))) := rowLine n (Q u) (g (H (H (T y)))) (f (T (H (T y)))) (f (H (T y))) nn v2009 v419 v2012 v408 v2029 v2031 v2032
  have v2034 : (f (H (T y))) (R (M (Q x))) = 0 := RowIncl.forward v2033 (R (M (Q x))) rmb0
  have v2035 : (f (T (H (T y)))) (R (Q x)) = 0 := Covers.forward v2011 (atState f (R (Q x))) rb0
  have v2036 : RowIncl (f (T y)) ((f (T (H (T y)))).comp R) := rowLine (P x) (Q x) (g (T y)) (f (T y)) ((f (T (H (T y)))).comp R) cdv p1 b1 p0 b0 v1936 v2035 v518
  have v2037 : (f (T y)) n ≠ 0 := RowIncl.back v2036 n (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e))
  have v2042 : (g (T (H y))) (R (P x)) = 0 := zeroVec (R (P x)) (g (T (H y))) v1948
  have v2043 : ((f (T (S y))).comp Z) x = 0 := zeroRow ((f (T (S y))).comp Z) x v1963
  have v2044 : (f (T (S y))) (P x) = 0 := Edit.left0 v890 (f (T (S y))) v1965 v2043
  have v2045 : (g (T (H y))) (R (Q x)) ≠ 0 := Covers.back v1898 (g (T (H y))) gN
  have v2046 : ((g (T (H y))).comp R) ≠ 0 := rowNonzero ((g (T (H y))).comp R) (Q x) v2045
  have v2047 : RowIncl ((g (T (H y))).comp R) (f (T (S y))) := rowLine (P x) n ((f (T (H (T y)))).comp R) ((g (T (H y))).comp R) (f (T (S y))) cdv v1936 (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e)) v2042 v1973 v2044 v1968 v2046
  have v2048 : (f (T (S y))) (Q x) = 0 := RowIncl.forward v1967 (Q x) v1893
  have v2049 : (f (T (S y))) = 0 := RowIncl.only v2047 (Q x) v2045 v2048
  have v2050 : (f (T (S y))) (R (R x)) = 0 := zeroRow (f (T (S y))) (R (R x)) v2049
  have v2051 : (f (T e₀)) (R (R x)) ≠ 0 := Edit.offset1 v477 (atState f (R (R x))) aa0 v2050
  have v2052 : (f (T e₀)) ≠ 0 := rowNonzero (f (T e₀)) (R (R x)) v2051
  have v2053 : (f (T e₀)) (Q x) = 0 := RowIncl.forward v2040 (Q x) v1893
  have v2055 : Covers (Q x) (Q n) := vecLine n (f (T y)) (f (T e₀)) (Q x) (Q n) v2037 v2041 v2052 b0 v2053 v2054 v2038 v369
  have v2056 : (g (H (T y))) (P u₁) = 0 := Edit.right0 v35 (atState g (P u₁)) v1990 v1905
  have v2057 : (g (H (T y))) n = 0 := Covers.forward v1908 (g (H (T y))) v2056
  have v2058 : RowIncl (g (H (T y))) (g (T (H (T y)))) := rowLine n (R (R x)) (f (T (T y))) (g (H (T y))) (g (T (H (T y)))) nn fs aa0 v2057 v2003 v1995 v2005 v1082
  have v2060 : (g (H (T y))) (Q n) ≠ 0 := RowIncl.back v2058 (Q n) (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e))
  have v2061 : (g (H (T y))) (Q x) ≠ 0 := Covers.back v2055 (g (H (T y))) v2060
  have v2062 : (g (H (S y))) (P (Q x)) = 0 := Edit.left0 v787 (g (H (S y))) v1091 v1986
  have v2063 : (g (H (S y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (H (S y))) noL
  have v2064 : (g (H (S y))) (P u₁) = 0 := Edit.zeroOffset v187 (g (H (S y))) v1903 v2062 v2063
  have v2065 : (g (H (S y))) n = 0 := Covers.forward v1908 (g (H (S y))) v2064
  have v2066 : (g (T (S y))) (R (R x)) = 0 := Covers.forward v1969 (atState g (R (R x))) aa1
  have v2067 : (g (H (S y))) (R (R x)) = 0 := Edit.right0 v486 (atState g (R (R x))) v2002 v2066
  have v2068 : RowIncl (g (T (H (T y)))) (g (H (S y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g (H (S y))) nn fs aa0 v1995 v2005 v2065 v2067 v727
  have v2069 : (g (H (S y))) (R n) = 0 := RowIncl.forward v2068 (R n) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v2070 : RowIncl (g (T (H (S y)))) (g (H (S y))) := rowLine (Z u) (R n) (f (T (H (S y)))) (g (T (H (S y)))) (g (H (S y))) v1140 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1971 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1975 v1955 v2069 v1978
  have v2075 : (g (T (S y))) n = 0 := Covers.forward v2072 (g (T (S y))) v2074
  have v2076 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState g n) (atState k x) (T (T y)) (T (S y)) gN v96 v97 gs v99 v2075 v910 v306
  have v2077 : (T (S y)) = 0 := Covers.only v2076 (atState f (R (R x))) aa0 v2050
  have v2078 : ((atState g n).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g n).comp T) v2077
  have v2079 : ((atState g n).comp T) (H (S y)) ≠ 0 := Edit.rightHit v486 ((atState g n).comp T) v694 v362 v2078
  have v2080 : (g (T (H (S y)))) (P u₁) ≠ 0 := Covers.back v1908 (g (T (H (S y)))) v2079
  have v2081 : (g (H (S y))) = 0 := RowIncl.only v2070 (P u₁) v2080 v2064
  have v2082 : (g (H (S y))) (Q x) = 0 := zeroRow (g (H (S y))) (Q x) v2081
  have v2083 : (g (H e₀)) (Q x) ≠ 0 := Edit.offset1 v1162 (atState g (Q x)) v2061 v2082
  have v2084 : (f d) n = 0 := Covers.forward v1908 (f d) v2027
  have v2085 : (f (H y)) n ≠ 0 := Edit.right1 v15 (atState f n) v2084 v2037
  have v2086 : (f (H (S y))) (P (Q x)) = 0 := Edit.left0 v787 (f (H (S y))) v1104 v2023
  have v2087 : (f (H (S y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (H (S y))) noL
  have v2088 : (f (H (S y))) (P u₁) = 0 := Edit.zeroOffset v187 (f (H (S y))) v1903 v2086 v2087
  have v2089 : (f (H (S y))) n = 0 := Covers.forward v1908 (f (H (S y))) v2088
  have v2090 : (f (H e₀)) n = 0 := Edit.zeroOffset v1162 (atState f n) by' v2029 v2089
  have v2091 : (g (T (H (T y)))) (Q (P x)) = 0 := RowIncl.forward v2006 (Q (P x)) qp1
  have v2092 : (g (T (H (T y)))) (Q (R x)) = 0 := RowIncl.forward v2006 (Q (R x)) qa1
  have v2093 : RowIncl (g (T y)) ((g (T (H (T y)))).comp Q) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (H (T y)))).comp Q) cdv p0 a0 p1 a1 v2091 v2092 v730
  have v2094 : (g (T y)) n ≠ 0 := RowIncl.back v2093 n (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e))
  have v2097 : (T e₀) ≠ 0 := vecNonzero (T e₀) (atState f (R (R x))) v2051
  have v2098 : Covers (T e₀) (T (T y)) := vecLine (T (H y)) (atState g n) (atState k x) (T e₀) (T (T y)) gN v96 v97 v2096 v1187 gs v99 v2097
  have v2099 : (g (T e₀)) (Q (Q x)) ≠ 0 := Covers.back v2098 (atState g (Q (Q x))) bb1
  have v2100 : (g (T e₀)) ≠ 0 := rowNonzero (g (T e₀)) (Q (Q x)) v2099
  have v2101 : Covers (T (T y)) (T e₀) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T e₀) fN v96 v97 fs v99 v2041 v1187 v306
  have v2103 : (g (T e₀)) (R x) = 0 := Covers.forward v2101 (atState g (R x)) v2102
  have v2105 : (g (T e₀)) (R n) = 0 := RowIncl.forward v1974 (T e₀) (quietT e₀)
  have v2106 : Covers (R x) (R n) := vecLine n (g (T y)) (g (T e₀)) (R x) (R n) v2094 v2096 v2100 a1 v2103 v2104 v2105 v689
  have v2107 : RowIncl (f (H (T y))) (f (T (H (T y)))) := rowLine n (Q u) (g (H (H (T y)))) (f (H (T y))) (f (T (H (T y)))) nn v2009 v419 v2029 v2031 v2012 v408 v1709
  have v2108 : (f (H (T y))) (R n) ≠ 0 := RowIncl.back v2107 (R n) (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e))
  have v2109 : (f (H (T y))) (R x) ≠ 0 := Covers.back v2106 (f (H (T y))) v2108
  have v2110 : (f (T (H (H y)))) (R (P x)) = 0 := zeroVec (R (P x)) (f (T (H (H y)))) v1948
  have v2111 : (f (T (H (H y)))) (J (P x)) = 0 := Covers.forward v1951 (f (T (H (H y)))) v2110
  have v2113 : ((f (T (H (H y)))).comp J) (R (Q x)) ≠ 0 := Covers.back v1898 ((f (T (H (H y)))).comp J) (fun e => fN ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mp e))
  have v2114 : ((g (T (H y))).comp R) (R (Q x)) = 0 := Covers.forward v610 ((g (T (H y))).comp R) v1973
  have v2115 : ((f (H (S y))).comp Z) x = 0 := zeroRow ((f (H (S y))).comp Z) x v2022
  have v2116 : (f (H (S y))) (P x) = 0 := Edit.left0 v890 (f (H (S y))) v1104 v2115
  have v2117 : (f (H (S y))) (R (Q x)) = 0 := Covers.forward v610 (f (H (S y))) v2089
  have v2118 : RowIncl ((g (T (H y))).comp R) (f (H (S y))) := rowLine (P x) (R (Q x)) ((f (T (H (H y)))).comp J) ((g (T (H y))).comp R) (f (H (S y))) cdv v2111 v2113 v2042 v2114 v2116 v2117 v2046
  have v2122 : (f (H (S y))) (Q u) = 0 := Covers.forward v2030 (f (H (S y))) v2121
  have v2123 : RowIncl (f (T (T y))) (f (H (S y))) := rowLine n (Q u) (g (H (H (T y)))) (f (T (T y))) (f (H (S y))) nn v2009 v419 fs v1925 v2089 v2122 v347
  have v2124 : (f (H (S y))) (Q x) = 0 := RowIncl.forward v2123 (Q x) v1893
  have v2125 : (f (H (S y))) = 0 := RowIncl.only v2118 (Q x) v2045 v2124
  have v2126 : (f (H (S y))) (R x) = 0 := zeroRow (f (H (S y))) (R x) v2125
  have v2127 : (f (H e₀)) (R x) ≠ 0 := Edit.offset1 v1162 (atState f (R x)) v2109 v2126
  have v2128 : (f (H e₀)) ≠ 0 := rowNonzero (f (H e₀)) (R x) v2127
  have v2129 : Covers (R (R x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (R x)) (R (J x)) qc1 v145 v77 v2003 v1924 rc1 v160 v100
  have v2130 : (f (H (T y))) (R (R x)) ≠ 0 := Covers.back v2129 (f (H (T y))) rc0
  have v2131 : (f (H (S y))) (R (R x)) = 0 := zeroRow (f (H (S y))) (R (R x)) v2125
  have v2132 : (f (H e₀)) (R (R x)) ≠ 0 := Edit.offset1 v1162 (atState f (R (R x))) v2130 v2131
  have v2133 : (f d) (Z x) = 0 := Edit.zeroOffset v486 (atState f (Z x)) v694 v2043 v2115
  have v2134 : (f d) (P x) = 0 := Edit.left0 v890 (f d) v2015 v2133
  have v2135 : (f d) (R (Q x)) = 0 := Covers.forward v610 (f d) v2084
  have v2136 : RowIncl ((g (T (H y))).comp R) (f d) := rowLine (P x) (R (Q x)) ((f (T (H (H y)))).comp J) ((g (T (H y))).comp R) (f d) cdv v2111 v2113 v2042 v2114 v2134 v2135 v2046
  have v2137 : ((f (H (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp Q) noJ
  have v2139 : (f (H (H (T y)))) (Q u) = 0 := Edit.zeroOffset v148 (f (H (H (T y)))) v169 v2137 obsju10
  have v2140 : (f d) (Q u) = 0 := Edit.zeroOffset v1439 (atState f (Q u)) cthr v408 v2139
  have v2141 : RowIncl (f (T (T y))) (f d) := rowLine n (Q u) (g (H (H (T y)))) (f (T (T y))) (f d) nn v2009 v419 fs v1925 v2084 v2140 v347
  have v2142 : (f d) (Q x) = 0 := RowIncl.forward v2141 (Q x) v1893
  have v2143 : (f d) = 0 := RowIncl.only v2136 (Q x) v2045 v2142
  have v2144 : (f d) (R (R x)) = 0 := zeroRow (f d) (R (R x)) v2143
  have v2145 : RowIncl (f (T (H (T y)))) (f d) := rowLine n (Q u) (g (H (H (T y)))) (f (T (H (T y)))) (f d) nn v2009 v419 v2012 v408 v2084 v2140 v2032
  have v2146 : (f d) (Q (P (R x))) = 0 := RowIncl.forward v2145 (Q (P (R x))) v407
  have v2147 : ((f (T (T y))).comp Q) (P (R x)) = 0 := zeroRow ((f (T (T y))).comp Q) (P (R x)) v1892
  have v2148 : (f (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v36 (atState f (Q (P (R x)))) rt qpa0 v407
  have v2149 : (f (T (H y))) (Q (P (R x))) = 0 := Edit.right0 v16 (atState f (Q (P (R x)))) v2148 v2147
  have v2150 : RowIncl (atState k (M x)) (atState f (Q (P (R x)))) := rowLine (T (T y)) (T (H y)) (atState f n) (atState k (M x)) (atState f (Q (P (R x)))) v306 fs fN (dark q) (kh q) v2147 v2149 v449
  have v2151 : (f (T e₀)) (Q (P (R x))) = 0 := RowIncl.forward v2150 (T e₀) (quietT e₀)
  have v2152 : RowIncl (atState f n) (atState f (Q (P (R x)))) := rowLine d (T e₀) (atState f (R (R x))) (atState f n) (atState f (Q (P (R x)))) v1306 v2144 v2051 v2084 v2041 v2146 v2151 v1313
  have v2153 : (atState f (Q (P (R x)))) = 0 := RowIncl.only v2152 (T (H y)) fN v2149
  have v2154 : (f (H e₀)) (Q (P (R x))) = 0 := zeroRow (atState f (Q (P (R x)))) (H e₀) v2153
  have v2155 : (k (H (H (T y)))) (Q (M x)) = 0 := (bil (H (H (T y))) (Q (M x))).mpr (Or.inr v412)
  have v2156 : (k (H (H (T y)))) (Q (P x)) = 0 := Edit.left0 v578 (k (H (H (T y)))) v1928 v2155
  have v2157 : (k (H y)) (Q (P x)) = 0 := rankR0 (bil (H (H (T y))) (Q (P x))) v2156 v1922
  have v2158 : (k (H (H (T y)))) (Q (J x)) = 0 := (bil (H (H (T y))) (Q (J x))).mpr (Or.inr v144)
  have v2159 : (k (H (H (T y)))) (Q (R x)) = 0 := Edit.left0 v402 (k (H (H (T y)))) v1928 v2158
  have v2160 : (k (H y)) (Q (R x)) = 0 := rankR0 (bil (H (H (T y))) (Q (R x))) v2159 v1922
  have v2162 : RowIncl ((g (T (H (T y)))).comp Q) ((k (H y)).comp Q) := rowLine (P x) (R x) (f (T y)) ((g (T (H (T y)))).comp Q) ((k (H y)).comp Q) cdv p0 a0 v2091 v2092 v2157 v2160 v2161
  have v2163 : ((k (H y)).comp Q) (M (R x)) = 0 := RowIncl.forward v2162 (M (R x)) qma1
  have v2164 : ((k (H y)).comp Q) (P (R x)) = 0 := Edit.left0 v60 ((k (H y)).comp Q) v1929 v2163
  have v2165 : (k y) (Q (P (R x))) = 0 := (bil y (Q (P (R x)))).mpr (Or.inr v2164)
  have v2167 : (g (T e₀)) (R (R x)) = 0 := Covers.forward v2101 (atState g (R (R x))) aa1
  have v2168 : ((g (T (H (T y)))).comp R) (M (J x)) = 0 := Edit.right0 v147 ((g (T (H (T y)))).comp R) v366 v203
  have v2169 : (g d) (R (M (J x))) = 0 := Edit.zeroOffset v1439 (atState g (R (M (J x)))) cthr v2168 obsju01
  have v2170 : ((g (T (T y))).comp R) (M (J x)) = 0 := zeroRow ((g (T (T y))).comp R) (M (J x)) v1943
  have v2171 : (g (H (T y))) (R (M (J x))) = 0 := Edit.right0 v35 (atState g (R (M (J x)))) v2169 v2170
  have v2172 : (k (H y)) (R (M (J x))) = 0 := rankR0 (bil (H (H (T y))) (R (M (J x)))) obsju02 v1922
  have v2173 : (k y) (R (M (J x))) = 0 := (bil y (R (M (J x)))).mpr (Or.inr v2172)
  have v2174 : Covers (R (M (J x))) (R (R x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M (J x))) (R (R x)) qc1 v145 v77 v2171 v2173 v2003 v1924 v209
  have v2175 : (g (H (H (T y)))) (R (R x)) = 0 := Covers.forward v2174 (g (H (H (T y)))) obsju01
  have v2176 : RowIncl (g (T e₀)) (g (H (H (T y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T e₀)) (g (H (H (T y)))) nn fs aa0 v2096 v2167 v2009 v2175 v2100
  have v2177 : (g (T e₀)) (Q u) ≠ 0 := RowIncl.back v2176 (Q u) v419
  have v2178 : RowIncl (g (T (H (T y)))) (g (T e₀)) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g (T e₀)) nn fs aa0 v1995 v2005 v2096 v2167 v727
  have v2179 : (g (T e₀)) (Q (M (R x))) = 0 := RowIncl.forward v2178 (Q (M (R x))) qma1
  have v2180 : (g (T e₀)) (Q (P (R x))) ≠ 0 := Edit.leftHit v403 (g (T e₀)) (fun e => gN (rowA.mp e)) v2177 v2179
  have v2181 : (Q (P (R x))) ≠ 0 := vecNonzero (Q (P (R x))) (g (T e₀)) v2180
  have v2182 : Covers (Q (P (R x))) (Q (J x)) := vecLine (R (R x)) (f (H e₀)) (k y) (Q (P (R x))) (Q (J x)) v2132 v1924 v77 v2154 v2165 v2166 v145 v2181
  have v2183 : (f (H y)) (Q (P (R x))) = 0 := zeroRow (atState f (Q (P (R x)))) (H y) v2153
  have v2184 : (f (H y)) (Q (J x)) = 0 := Covers.forward v2182 (f (H y)) v2183
  have v2185 : (g d) n = 0 := Covers.forward v1908 (g d) v1990
  have v2187 : RowIncl (atState g n) (atState f (Q x)) := rowLine d (T e₀) (atState f (R (R x))) (atState g n) (atState f (Q x)) v1306 v2144 v2051 v2185 v2096 v2142 v2053 v2186
  have v2188 : (atState f (Q x)) = 0 := RowIncl.only v2187 (T y) v2094 b0
  have v2189 : (f (H y)) (Q x) = 0 := zeroRow (atState f (Q x)) (H y) v2188
  have v2190 : (f (H e₀)) (Q x) = 0 := zeroRow (atState f (Q x)) (H e₀) v2188
  have v2191 : Covers (Q (J x)) (Q x) := vecLine n (f (H y)) (f (H e₀)) (Q (J x)) (Q x) v2085 v2090 v2128 v2184 v2166 v2189 v2190 v1362
  have v2192 : (k (W' (W' y))) (Q x) = 0 := Covers.forward v2191 (k (W' (W' y))) v1623
  have v2193 : RowIncl (g (T (H (T y)))) (g d) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g d) nn fs aa0 v1995 v2005 v2185 v2002 v727
  have v2194 : (g d) (R n) = 0 := RowIncl.forward v2193 (R n) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v2195 : RowIncl (atState f n) (atState g (R n)) := rowLine d (T e₀) (atState f (R (R x))) (atState f n) (atState g (R n)) v1306 v2144 v2051 v2084 v2041 v2194 v2105 v1313
  have v2196 : (atState g (R n)) = 0 := RowIncl.only v2195 (T d) v711 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
  have v2197 : (g (H e₀)) (R n) = 0 := zeroRow (atState g (R n)) (H e₀) v2196
  have v2198 : RowIncl (g (T (T y))) (g d) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g d) nn fs aa0 gs aa1 v2185 v2002 v26
  have v2199 : (g d) (R x) = 0 := RowIncl.forward v2198 (R x) v2102
  have v2200 : RowIncl (atState g n) (atState g (R x)) := rowLine d (T e₀) (atState f (R (R x))) (atState g n) (atState g (R x)) v1306 v2144 v2051 v2185 v2096 v2199 v2103 v2186
  have v2201 : (atState g (R x)) = 0 := RowIncl.only v2200 (T y) v2094 a1
  have v2202 : (g (H e₀)) (R x) = 0 := zeroRow (atState g (R x)) (H e₀) v2201
  have v2203 : (g (H e₀)) ≠ 0 := rowNonzero (g (H e₀)) (Q x) v2083
  have v2216 : (g (H e₀)) n = 0 := Edit.zeroOffset v1162 (atState g n) by' v2057 v2065
  have v2217 : RowIncl (g (T (T y))) (g (H (H (T y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (H (H (T y)))) nn fs aa0 gs aa1 v2009 v2175 v26
  have v2218 : (g (T (T y))) (Q u) ≠ 0 := RowIncl.back v2217 (Q u) v419
  have v2219 : RowIncl (g (T (H (T y)))) (g (T (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g (T (T y))) nn fs aa0 v1995 v2005 gs aa1 v727
  have v2220 : (g (T (T y))) (Q (M (R x))) = 0 := RowIncl.forward v2219 (Q (M (R x))) qma1
  have v2221 : (g (T (T y))) (Q (P (R x))) ≠ 0 := Edit.leftHit v403 (g (T (T y))) (fun e => gN (rowA.mp e)) v2218 v2220
  have v2222 : (P (R x)) ≠ 0 := vecNonzero (P (R x)) ((g (T (T y))).comp Q) v2221
  have v2223 : Covers (P (R x)) n := vecLine (R x) (f (H e₀)) (g (H e₀)) (P (R x)) n v2127 v2202 v2203 v2209 v2215 v2090 v2216 v2222
  have v2224 : Covers (R (P (R x))) (R n) := Covers.map v2223 R
  have v2225 : RowIncl ((g (T (H (T y)))).comp Q) ((k (H y)).comp R) := rowLine (P x) (R x) (f (T y)) ((g (T (H (T y)))).comp Q) ((k (H y)).comp R) cdv p0 a0 v2091 v2092 v1933 v1923 v2161
  have v2226 : ((k (H y)).comp R) (M (R x)) = 0 := RowIncl.forward v2225 (M (R x)) qma1
  have v2227 : ((k (H y)).comp R) (P (R x)) = 0 := Edit.left0 v60 ((k (H y)).comp R) v1998 v2226
  have v2228 : (k (W' (W' y))) (R (P (R x))) = 0 := (bil (W' (W' y)) (R (P (R x)))).mpr (Or.inr v2227)
  have v2229 : (k (W' (W' y))) (R n) = 0 := Covers.forward v2224 (k (W' (W' y))) v2228
  have v2230 : Covers (R (J x)) (R u) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (J x)) (R u) qc1 v145 v77 rc1 v160 v1997 v1999 v219
  have v2234 : (g (H e₀)) (R u) = 0 := Covers.forward v2230 (g (H e₀)) v2233
  have v2235 : (k (W' (W' y))) (R u) = 0 := (bil (W' (W' y)) (R u)).mpr (Or.inr v1998)
  have v2236 : Covers (R n) (R u) := vecLine (Q x) (g (H e₀)) (k (W' (W' y))) (R n) (R u) v2083 v2192 v1579 v2197 v2229 v2234 v2235 v1304
  have v2237 : (g (T (H (H y)))) (R n) = 0 := RowIncl.forward v1974 (T (H (H y))) (quietT (H (H y)))
  have v2238 : (g (T (H (H y)))) (R u) = 0 := Covers.forward v2236 (g (T (H (H y)))) v2237
  have v2241 : RowIncl (atState k (M x)) (atState g (R (P (Q x)))) := rowLine (T (T y)) (T (H y)) (atState f n) (atState k (M x)) (atState g (R (P (Q x)))) v306 fs fN (dark q) (kh q) v2239 v2240 v449
  have v2242 : (g (T (H (H y)))) (R (P (Q x))) = 0 := RowIncl.forward v2241 (T (H (H y))) (quietT (H (H y)))
  have v2243 : (g (T (H (H y)))) (R (M (Q x))) = 0 := Edit.right0 v226 (g (T (H (H y)))) v2238 v2242
  have v2244 : v₀ (M (Q x)) ≠ 0 := Edit.scalar01 v278 (g (T (H (H y)))) v2243 jmb1
  have v2245 : (f (H (H y))) u ≠ 0 := Edit.offset0 v147 (f (H (H y))) v167 obsju0
  have v2246 : (f d) (J (M (Q x))) = 0 := zeroRow (f d) (J (M (Q x))) v2143
  have v2248 : RowIncl ((f (T (H (T y)))).comp R) ((f (T (H y))).comp J) := rowLine (P x) (Q x) (g (T y)) ((f (T (H (T y)))).comp R) ((f (T (H y))).comp J) cdv p1 b1 v1936 v2035 obsdj0 obs1j0 v2247
  have v2249 : ((f (T (H y))).comp J) (M (Q x)) = 0 := RowIncl.forward v2248 (M (Q x)) rmb0
  have v2250 : (f (H (H y))) (J (M (Q x))) = 0 := Edit.right0 v243 (atState f (J (M (Q x)))) v2246 v2249
  have v2251 : (f (H (H y))) (R (M (Q x))) ≠ 0 := Edit.leftHit v278 (f (H (H y))) v2244 v2245 v2250
  have v2252 : (f (H d)) (R (M (Q x))) ≠ 0 := Edit.offset0 v1157 (atState f (R (M (Q x)))) v2034 v2251
  have v2253 : Edit (H (T (T y))) (H (H (T y))) (H d) (r (T y)) := Edit.map v35 H
  have v2254 : Edit (H (S y)) (H (W' y)) (H e₁) (r y) := Edit.map v880 H
  have v2258 : (g (T e₀)) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T e₀)) noL
  have v2259 : (g (T e₀)) (P u₁) = 0 := Edit.zeroOffset v187 (g (T e₀)) v1903 v2095 v2258
  have v2260 : (g (T (H y))) (P u₁) ≠ 0 := Covers.back v1908 (g (T (H y))) gN
  have v2261 : (g (T (W' y))) (P u₁) ≠ 0 := Edit.right1 v2257 (atState g (P u₁)) v2259 v2260
  have v2262 : (g (H (W' y))) (P u₁) ≠ 0 := Edit.right1 v46 (atState g (P u₁)) v1990 v2261
  have v2263 : (g (H (W' y))) n ≠ 0 := Covers.back v2255 (g (H (W' y))) v2262
  have v2264 : (g (H e₁)) n ≠ 0 := Edit.offset0 v2254 (atState g n) v2065 v2263
  have v2265 : (g d) (R (P (R x))) = 0 := RowIncl.forward v2193 (R (P (R x))) v364
  have v2266 : ((g (T (T y))).comp R) (P (R x)) = 0 := zeroRow ((g (T (T y))).comp R) (P (R x)) v1943
  have v2267 : (g (T (H y))) (R (P (R x))) = 0 := Edit.right0 v16 (atState g (R (P (R x)))) v1379 v2266
  have v2268 : RowIncl (atState k (M x)) (atState g (R (P (R x)))) := rowLine (T (T y)) (T (H y)) (atState f n) (atState k (M x)) (atState g (R (P (R x)))) v306 fs fN (dark q) (kh q) v2266 v2267 v449
  have v2269 : (g (T e₀)) (R (P (R x))) = 0 := RowIncl.forward v2268 (T e₀) (quietT e₀)
  have v2270 : RowIncl (atState f n) (atState g (R (P (R x)))) := rowLine d (T e₀) (atState f (R (R x))) (atState f n) (atState g (R (P (R x)))) v1306 v2144 v2051 v2084 v2041 v2265 v2269 v1313
  have v2271 : (atState g (R (P (R x)))) = 0 := RowIncl.only v2270 (T (H y)) fN v2267
  have v2272 : (g (H e₁)) (R (P (R x))) = 0 := zeroRow (atState g (R (P (R x)))) (H e₁) v2271
  have v2273 : (g (H e₀)) (R (P (R x))) = 0 := zeroRow (atState g (R (P (R x)))) (H e₀) v2271
  have v2274 : (g (H e₁)) (R x) = 0 := zeroRow (atState g (R x)) (H e₁) v2201
  have v2275 : (f d) (R n) = 0 := zeroRow (f d) (R n) v2143
  have v2276 : Covers (R n) (R x) := vecLine n (g (T y)) (g (T e₀)) (R n) (R x) v2094 v2096 v2100 v2104 v2105 a1 v2103 v1304
  have v2277 : (f (T y)) (R n) ≠ 0 := Covers.back v2276 (f (T y)) a0
  have v2278 : (f (H y)) (R n) ≠ 0 := Edit.right1 v15 (atState f (R n)) v2275 v2277
  have v2279 : (f (H y)) (R (P (R x))) ≠ 0 := Covers.back v2224 (f (H y)) v2278
  have v2280 : (R (P (R x))) ≠ 0 := vecNonzero (R (P (R x))) (f (H y)) v2279
  have v2281 : Covers (R (P (R x))) (R x) := vecLine n (g (H e₁)) (g (H e₀)) (R (P (R x))) (R x) v2264 v2216 v2203 v2272 v2273 v2274 v2202 v2280
  have v2282 : (k (W' (W' y))) (R x) = 0 := Covers.forward v2281 (k (W' (W' y))) v2228
  have v2283 : Covers (R x) (R u) := vecLine (Q x) (g (H e₀)) (k (W' (W' y))) (R x) (R u) v2083 v2192 v1579 v2202 v2282 v2234 v2235 v689
  have v2284 : Edit (T (T (T y))) (H (T (T y))) d (r (T (T y))) := toggle (T (T y))
  have v2285 : (f d) (R x) = 0 := zeroRow (f d) (R x) v2143
  have v2286 : (g (T y)) (R (P (Q x))) = 0 := RowIncl.forward v2241 (T y) (quietT y)
  have v2287 : (g (T e₀)) (R (P (Q x))) = 0 := RowIncl.forward v2241 (T e₀) (quietT e₀)
  have v2288 : Covers (R (P (Q x))) (R n) := Covers.map v2072 R
  have v2289 : (f (T d)) (R (P (Q x))) ≠ 0 := Covers.back v2288 (f (T d)) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
  have v2290 : (R (P (Q x))) ≠ 0 := vecNonzero (R (P (Q x))) (f (T d)) v2289
  have v2291 : Covers (R (P (Q x))) (R x) := vecLine n (g (T y)) (g (T e₀)) (R (P (Q x))) (R x) v2094 v2096 v2100 v2286 v2287 a1 v2103 v2290
  have v2292 : (f (T (T (T y)))) (R x) = 0 := Covers.forward v2291 (f (T (T (T y)))) rpb0
  have v2293 : (f (H (T (T y)))) (R x) = 0 := Edit.right0 v2284 (atState f (R x)) v2285 v2292
  have v2294 : (f (H (T (T y)))) (R u) = 0 := Covers.forward v2283 (f (H (T (T y)))) v2293
  have v2295 : (f d) (R (P (Q x))) = 0 := zeroRow (f d) (R (P (Q x))) v2143
  have v2296 : (f (H (T (T y)))) (R (P (Q x))) = 0 := Edit.right0 v2284 (atState f (R (P (Q x)))) v2295 rpb0
  have v2297 : (f (H (T (T y)))) (R (M (Q x))) = 0 := Edit.right0 v226 (f (H (T (T y)))) v2294 v2296
  have v2298 : Covers (T e₀) (T (H (T y))) := vecLine (T (H y)) (atState g n) (atState k x) (T e₀) (T (H (T y))) gN v96 v97 v2096 v1187 v1995 v2010 v2097
  have v2299 : (f (T e₀)) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T e₀)) noL
  have v2300 : (f (T e₀)) (P u₁) = 0 := Edit.zeroOffset v187 (f (T e₀)) v1903 v2039 v2299
  have v2301 : (f (T (H (T y)))) (P u₁) = 0 := Covers.forward v2298 (atState f (P u₁)) v2300
  have v2302 : (f (H (H (T y)))) (P u₁) = 0 := Edit.right0 v1439 (atState f (P u₁)) v2027 v2301
  have v2303 : (f (H (H (T y)))) n = 0 := Covers.forward v1908 (f (H (H (T y)))) v2302
  have v2304 : RowIncl (f (T (H (T y)))) (f (H (H (T y)))) := rowLine n (Q u) (g (H (H (T y)))) (f (T (H (T y)))) (f (H (H (T y)))) nn v2009 v419 v2012 v408 v2303 v2139 v2032
  have v2305 : (f (H (H (T y)))) (R (M (Q x))) = 0 := RowIncl.forward v2304 (R (M (Q x))) rmb0
  have v2306 : (f (H d)) (R (M (Q x))) = 0 := Edit.zeroOffset v2253 (atState f (R (M (Q x)))) rt v2297 v2305
  exact (v2252 v2306)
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

set_option maxHeartbeats 5600000 in
open TwoMisses in
theorem OG.Se5333d1fc6e4bd96f9bb8798073db499 : let I := Fin 3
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
¬ ∃ (A : L → M) (D : M) (a b u v : V) (t : ℤ) (x y : V) (C : Fin 3 → M),
  let B := fun (e : L) (i j : I) => D i j + (if e.1 = some 2 then a i * b j else 0) + (if e.2 then (u i + if e.1 = some 2 then t * a i else 0) * v j else 0)
  fit A ![2,2,1] ![2,1,0] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a, (none, b), c]) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run

  rintro ⟨A,D₀,E₀,b₀,d,r,q,x,y,C,hyp⟩
  let B : L → M := fun e i j => D₀ i j + (if e.1 = some 2 then E₀ i * b₀ j else 0) +
    (if e.2 then (d i + if e.1 = some 2 then q * E₀ i else 0) * r j else 0)
  obtain ⟨⟨u,v,lu,lc⟩,ok⟩ := hyp
  have hb : B (F 0) = B D := rfl
  have hc : B (F 1) = B D := rfl
  have hd : B (G 0) = B U := rfl
  have he : B (G 1) = B U := rfl
  have ru : ∀ i j, B U i j = B D i j + d i * r j := by
    intro i j
    simp [B,U,D]
  obtain ⟨a,b,h,e⟩ := lc 0
  obtain ⟨a',b',h',e'⟩ := lc 1
  obtain ⟨av,bv,hv,ev⟩ := lc 2
  let v0 : V := fun j => v j + (h 0 * b 0 j + h 1 * b 1 j)
  have f0 : ∀ i j, A (G 0) i j = A (F 0) i j + u i * v0 j := by
    intro i j
    simpa [G,F,v0,Fin.sum_univ_succ] using (e i j).2
  let u1 : V := fun i => u i + h' 1 * a' 1 i
  let v1 : V := fun j => v j + h' 0 * b' 0 j
  have f1 : ∀ i j, A (G 1) i j = A (F 1) i j + u1 i * v1 j := by
    intro i j
    simpa [G,F,u1,v1,Fin.sum_univ_succ] using (e' i j).2
  let u2 : V := fun i => u i + hv 0 * av 0 i
  let v2 : V := fun i => bv 0 i + hv 0 * v i
  have f2 : ∀ i j, A (F 2) i j = A D i j + av 0 i * bv 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (ev i j).1
  have g2 : ∀ i j, A (G 2) i j = A (F 2) i j + u2 i * v j := by
    intro i j
    simpa [G,F,u2,Fin.sum_univ_succ] using (ev i j).2
  have w2 : ∀ i j, A (G 2) i j = A U i j + av 0 i * v2 j := by
    intro i j
    rw [g2,f2]
    unfold U D u2 v2
    rw [lu]
    ring
  let e1 : V := fun i => d i + q * E₀ i
  let r2 : V := fun j => b₀ j + q * r j
  have sf : ∀ i j, B (F 2) i j = B D i j + E₀ i * b₀ j := by
    intro i j
    simp [B,F,D]
  have wf : ∀ i j, B (G 2) i j = B (F 2) i j + e1 i * r j := by
    intro i j
    simp [B,G,F,e1]
  have wi : ∀ i j, B (G 2) i j = B U i j + E₀ i * r2 j := by
    intro i j
    rw [wf,sf,ru]
    unfold e1 r2
    ring
  apply noMiddle (fun l => action (A l)) (fun l => action (B l))
    x u y d (output C) (dot v) (dot r)
    (congrArg action hb) (congrArg action hc) (congrArg action hd) (congrArg action he)
    u1 (av 0) u2 E₀ e1 (dot v0) (dot v1) (dot (bv 0)) (dot v2) (dot b₀) (dot r2)
  · exact update f0
  · exact update f1
  · exact update f2
  · exact update g2
  · exact update w2
  · exact update sf
  · exact update wf
  · exact update wi
  · exact update lu
  · exact update ru
  · exact fun w h _ k => ok w h k
