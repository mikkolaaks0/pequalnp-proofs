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
The first part isolates the rank-one green score. Next the
right green update forces this score to vanish on the entire
unmarked right image. Finally the red and blue incidences in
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


set_option maxHeartbeats 180000000 in
theorem noMiddle (A B : L → EndW 3) (x u y d : V)
    (C : Out 3) (v r : Test)
    (hb : B (F 0) = B D) (hc : B (F 1) = B D)
    (hd : B (G 0) = B U)
    (he : B (G 1) = B U)
    (u₁ a₂ u₂ e₀ e₁ : V) (v₀ b₂ v₂ β r₂ : Test)
    (jstep : ∀ z, A (G 0) z = A (F 0) z + v₀ z • u)
    (lstep : ∀ z, A (G 1) z = A (F 1) z + v z • u₁)
    (zstep : ∀ i, A (F 2) i = A D i + b₂ i • a₂)
    (wmark : ∀ i, A (G 2) i = A (F 2) i + v i • u₂)
    (wbase : ∀ i, A (G 2) i = A U i + v₂ i • a₂)
    (sstep : ∀ i, B (F 2) i = B D i + β i • e₀)
    (wstep : ∀ i, B (G 2) i = B (F 2) i + r₂ i • d)
    (wbaseR : ∀ i, B (G 2) i = B U i + β i • e₁)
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
    have same := invisible Q L' u₁ (k h) v lstep hit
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
  have ku₁ := both Q L' u₁ v lstep b2 cl2 qc2 lc2
  have kth : k (T h) q = 0 := by
    by_contra hit
    have tsa : k (T s) q = 0 := by
      by_contra active
      have v₀a := van (invisible R J u (k w) v₀ jstep ku₀ n
        (seen _ active _ kr0) (seen _ hit _ kj0))
      have v₁b := vbn (invisible Q L' u₁ (k w) v lstep ku₁ n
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
  have obs1l0 : f h (L' b) = 0 := by
    simpa [go,hc,he] using dead [F 1,G 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0j0 : f h (J a) ≠ 0 := by
    simpa [go,hb,hd] using live [F 0,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs1j0 : f h (J b) = 0 := by
    simpa [go,hc,hd] using dead [F 1,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu12 : k (H t) (Q q) = 0 := by
    simpa [go,hc] using dead [U,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0l1 : g h (L' a) = 0 := by
    simpa [go,hb,he] using dead [F 0,G 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdj1 : g h (J p) = 0 := by
    simpa [go,hd] using dead [D,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsdj0 : f h (J p) = 0 := by
    simpa [go,hd] using dead [D,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu02 : k (H t) (R q) = 0 := by
    simpa [go,hb] using dead [U,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2 : k y x ≠ 0 := live [] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju0 : f (H w) (M c) ≠ 0 := by
    simpa [go,hd] using live [G 0,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju12 : k (H (H t)) (Q (M c)) = 0 := by
    simpa [go,hc,hd] using dead [G 0,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju02 : k (H (H t)) (R (M c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju01 : g (H (H t)) (R (M c)) = 0 := by
    simpa [go,hb,hd] using dead [G 0,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju11 : g (H (H t)) (Q (M c)) ≠ 0 := by
    simpa [go,hc,hd] using live [G 0,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju00 : f (H (H t)) (R (M c)) ≠ 0 := by
    simpa [go,hb,hd] using live [G 0,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs0ul1 : g (T (H w)) (L' (M a)) = 0 := by
    simpa [go,hb,he] using dead [F 0,U,G 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsj22 : k (H (S y)) (A (F 2) c) ≠ 0 := by
    simpa [go,hd] using live [G 0,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0j1 : g h (J a) = 0 := by
    simpa [go,hb,hd] using dead [F 0,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju21 : g (H (H (S y))) (A (F 2) (M c)) = 0 := by
    simpa [go,hd] using dead [G 0,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsjuw1 : g (H (H (W' y))) (A (G 2) (M c)) ≠ 0 := by
    simpa [go,hd] using live [G 0,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs021 : g (T (S y)) (A (F 2) a) = 0 := by
    simpa [go,hb] using dead [F 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsj21 : g (H (S y)) (A (F 2) c) = 0 := by
    simpa [go,hd] using dead [G 0,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsju20 : f (H (H (S y))) (A (F 2) (M c)) = 0 := by
    simpa [go,hd] using dead [G 0,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsj20 : f (H (S y)) (A (F 2) c) = 0 := by
    simpa [go,hd] using dead [G 0,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsd20 : f (T (S y)) (A (F 2) p) = 0 := by
    simpa [go] using dead [D,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu20 : f (H (S y)) (A (F 2) q) = 0 := by
    simpa [go] using dead [U,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw11 : g (W' t) (Q ξ) ≠ 0 := by
    simpa [go,hc] using live [G 2,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw12 : k (W' t) (Q ξ) = 0 := by
    simpa [go,hc] using dead [G 2,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs200 : f (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs211 : g (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d0 : f (S t) (P α) = 0 := by
    simpa [go] using dead [F 2,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d1 : g (S t) (P α) = 0 := by
    simpa [go] using dead [F 2,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw00 : f (W' t) (R ξ) ≠ 0 := by
    simpa [go,hb] using live [G 2,F 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw02 : k (W' t) (R ξ) = 0 := by
    simpa [go,hb] using dead [G 2,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw10 : f (W' t) (Q ξ) = 0 := by
    simpa [go,hc] using dead [G 2,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswd0 : f (W' t) (P ξ) = 0 := by
    simpa [go] using dead [G 2,D] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswd2 : k (W' t) (P ξ) = 0 := by
    simpa [go] using dead [G 2,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswd1 : g (W' t) (P ξ) = 0 := by
    simpa [go] using dead [G 2,D] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw01 : g (W' t) (R ξ) = 0 := by
    simpa [go,hb] using dead [G 2,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw22 : k (W' (S y)) (A (F 2) ξ) ≠ 0 := by
    simpa [go] using live [G 2,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs222 : k (S (S y)) (A (F 2) α) ≠ 0 := by
    simpa [go] using live [F 2,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw20 : f (W' (S y)) (A (F 2) ξ) = 0 := by
    simpa [go] using dead [G 2,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u22 : k (S (H (S y))) (A (F 2) (M α)) ≠ 0 := by
    simpa [go] using live [F 2,U,F 2] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswl2 : k (W' w) (L' ξ) ≠ 0 := by
    simpa [go,he] using live [G 2,G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswu20 : f (W' (H (S y))) (A (F 2) (M ξ)) = 0 := by
    simpa [go] using dead [G 2,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2j2 : k (S w) (J α) ≠ 0 := by
    simpa [go,hd] using live [F 2,G 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2j0 : f (S w) (J α) = 0 := by
    simpa [go,hd] using dead [F 2,G 0] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswu0 : f (W' w) (M ξ) ≠ 0 := by
    simpa [go] using live [G 2,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u0 : f (S w) (M α) = 0 := by
    simpa [go] using dead [F 2,U] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu21 : g (H (S y)) (A (F 2) q) = 0 := by
    simpa [go] using dead [U,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2j1 : g (S w) (J α) = 0 := by
    simpa [go,hd] using dead [F 2,G 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obswu1 : g (W' w) (M ξ) ≠ 0 := by
    simpa [go] using live [G 2,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs201 : g (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2w2 : k (S (W' y)) (A (G 2) α) ≠ 0 := by
    simpa [go] using live [F 2,G 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu22 : k (H (S y)) (A (F 2) q) ≠ 0 := by
    simpa [go] using live [U,F 2] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsu10 : f (H t) (Q q) = 0 := by
    simpa [go,hc] using dead [U,F 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs221 : g (S (S y)) (A (F 2) α) = 0 := by
    simpa [go] using dead [F 2,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsw21 : g (W' (S y)) (A (F 2) ξ) = 0 := by
    simpa [go] using dead [G 2,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs212 : k (S t) (Q α) = 0 := by
    simpa [go,hc] using dead [F 2,F 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2l2 : k (S w) (L' α) ≠ 0 := by
    simpa [go,he] using live [F 2,G 1] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs202 : k (S t) (R α) = 0 := by
    simpa [go,hb] using dead [F 2,F 0] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d2 : k (S t) (P α) = 0 := by
    simpa [go] using dead [F 2,D] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2uw1 : g (S (H (W' y))) (A (G 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,G 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs220 : f (S (S y)) (A (F 2) α) = 0 := by
    simpa [go] using dead [F 2,F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs20 : f (S y) α = 0 := by
    simpa [go] using dead [F 2] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obsd21 : g (T (S y)) (A (F 2) p) = 0 := by
    simpa [go] using dead [D,F 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u00 : f (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs0d21 : g (T (T (S y))) (A (F 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsdw1 : g (T (W' y)) (A (G 2) p) = 0 := by
    simpa [go] using dead [D,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs0w1 : g (T (W' y)) (A (G 2) a) = 0 := by
    simpa [go,hb] using dead [F 0,G 2] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u21 : g (S (H (S y))) (A (F 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,F 2] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u20 : f (S (H (S y))) (A (F 2) (M α)) = 0 := by
    simpa [go] using dead [F 2,U,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsju1 : g (H w) (M c) ≠ 0 := by
    simpa [go,hd] using live [G 0,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u1 : g (S w) (M α) = 0 := by
    simpa [go] using dead [F 2,U] 1 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u01 : g (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u02 : k (S (H t)) (R (M α)) = 0 := by
    simpa [go,hb] using dead [F 2,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uj2 : k (S (H w)) (J (M α)) ≠ 0 := by
    simpa [go,hd] using live [F 2,U,G 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu02 : k (W' (H t)) (R (M ξ)) = 0 := by
    simpa [go,hb] using dead [G 2,U,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs0d20 : f (T (T (S y))) (A (F 2) (P a)) = 0 := by
    simpa [go,hb] using dead [F 0,D,F 2] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswu00 : f (W' (H t)) (R (M ξ)) ≠ 0 := by
    simpa [go,hb] using live [G 2,U,F 0] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2uj1 : g (S (H w)) (J (M α)) = 0 := by
    simpa [go,hd] using dead [F 2,U,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2d01 : g (S s) (R (P α)) = 0 := by
    simpa [go,hb] using dead [F 2,D,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswd01 : g (W' s) (R (P ξ)) = 0 := by
    simpa [go,hb] using dead [G 2,D,F 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obswuj1 : g (W' (H w)) (J (M ξ)) ≠ 0 := by
    simpa [go,hd] using live [G 2,U,G 0] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obsdl0 : f h (L' p) = 0 := by
    simpa [go,he] using dead [D,G 1] 0 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2u2 : k (S w) (M α) ≠ 0 := by
    simpa [go] using live [F 2,U] 2 (by decide) (by decide) (Or.inl (by decide)) (by unfold good; decide)
  have obs2d02 : k (S s) (R (P α)) = 0 := by
    simpa [go,hb] using dead [F 2,D,F 0] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2d12 : k (S s) (Q (P α)) = 0 := by
    simpa [go,hc] using dead [F 2,D,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u12 : k (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 2 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u11 : g (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 1 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)
  have obs2u10 : f (S (H t)) (Q (M α)) = 0 := by
    simpa [go,hc] using dead [F 2,U,F 1] 0 (by decide) (by decide) (Or.inr ⟨_,_,_,rfl⟩) (by unfold good; decide)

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
  have re' : r₂ y ≠ 0 := by
    intro e
    have e' : W' y = S y := by
      change B (G 2) y = B (F 2) y
      rw [wstep,e,zero_smul,add_zero]
    rw [e'] at wd0 we0 we1
    exact separate Z W u₂ v wmark a b (f (T (S y))) (g (T (S y)))
      wd0 we0 we1 zd0 ze0 ze1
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
  have dd : δ d = 0 := by
    change δ (B (G 2) y) = 0 at wg
    rw [wstep,map_add,map_smul,smul_eq_mul,show δ (B (F 2) y) = 0 from zg,zero_add] at wg
    exact (mul_eq_zero.mp wg).resolve_left re'
  have dt : δ t = 0 := by
    change δ w = 0 at kth
    rw [wy,map_add,map_smul,smul_eq_mul,dd,mul_zero,add_zero] at kth
    exact kth
  have quietT (i : V) : k (T i) q = 0 :=
    basis s h w (atState f (R a)) (atState l n) (atState k q)
      aa0 ls lh (dark _) (kh _) q2 ((atState k q).comp T) dt kth (kh _) i
  have by' : β y ≠ 0 := by
    intro e
    change k (B (F 2) y) (Z x) ≠ 0 at gp2
    rw [sstep,e,zero_smul,add_zero] at gp2
    exact gp2 (quiet _ (quietT y) _)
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
  -- The response at h is nonzero. Its three possible supports
  -- correspond to the three branches below.
  by_cases fN : f h n = 0
  · by_cases gN : g h n = 0
    · rcases lk with e|e
      · rw [e] at lh; exact lh fN
      · rw [e] at lh; exact lh gN
    have v2 : (Q x) ≠ 0 := vecNonzero (Q x) (g (T y)) b1
    have v3 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
    have v10 : Edit (Q (Q x)) (L' (Q x)) u₁ (v (Q x)) := lstep (Q x)
    have v11 : Covers (L' (Q x)) (Q (Q x)) := Edit.eqBack v10 (rowB.mpr fN)
    have v13 : (f (T (H y))) (Q (Q x)) = 0 := Covers.forward v11 (f (T (H y))) obs1l0
    have v17 : (f (T (H y))) ≠ 0 := rowNonzero (f (T (H y))) (J (R x)) obs0j0
    have v18 : RowIncl (f (T (H y))) (f (T (T y))) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (H y))) (f (T (T y))) nn gs bb1 fN v13 fs bb0 v17
    have v20 : (f (T (T y))) (J (Q x)) = 0 := RowIncl.forward v18 (J (Q x)) obs1j0
    have v21 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
    have v24 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
    have v25 : RowIncl (f (T (T y))) (f (T (H y))) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (T y))) (f (T (H y))) nn gs bb1 fs bb0 fN v13 v24
    have v27 : (f (T (T y))) (M (R x)) ≠ 0 := RowIncl.back v25 (M (R x)) ma0
    have v28 : (f (T (T y))) u ≠ 0 := Edit.offset0 v21 (f (T (T y))) pa0 v27
    have v29 : v₀ (Q x) = 0 := Edit.scalar00 v3 (f (T (T y))) rb0 v20 v28
    have v30 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
    have v31 : Edit (T y) (H y) d (r y) := toggle y
    have v32 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v31 T
    have v34 : (g (T d)) n ≠ 0 := Edit.offset0 v32 (atState g n) gs gN
    have v38 : (f (T d)) (Q (Q x)) = 0 := Edit.zeroOffset v32 (atState f (Q (Q x))) ry bb0 v13
    have v40 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
    have v41 : RowIncl (atState k (M x)) (atState f (Q (Q x))) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f (Q (Q x))) v30 gs v34 (quietT (T y)) (quietT d) bb0 v38 v40
    have v43 : (f (T y)) (Q (Q x)) = 0 := RowIncl.forward v41 (T y) (quietT y)
    have v45 : (f (T y)) ≠ 0 := rowNonzero (f (T y)) (R x) a0
    have v46 : (f (T d)) n = 0 := Edit.zeroOffset v32 (atState f n) ry fs fN
    have v47 : RowIncl (atState k (M x)) (atState f n) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f n) v30 gs v34 (quietT (T y)) (quietT d) fs v46 v40
    have v48 : (f (T y)) n = 0 := RowIncl.forward v47 (T y) (quietT y)
    have v49 : Edit (Q x) (L' x) u₁ (v x) := lstep x
    have v50 : Edit (P (Q x)) (P (L' x)) (P u₁) (v x) := Edit.map v49 P
    have v54 : (g (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T (T y))) noL
    have v55 : (g (T (T y))) (P u₁) = 0 := Edit.zeroOffset v50 (g (T (T y))) qshift pb1 v54
    have v57 : (f (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (T y))) noL
    have v58 : (f (T (T y))) (P u₁) = 0 := Edit.zeroOffset v50 (f (T (T y))) qshift pb0 v57
    have v59 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v60 : Covers (M (Q x)) (P (Q x)) := Edit.eqBack v59 (rowB.mpr fN)
    have v62 : (f (T (H y))) (P (Q x)) = 0 := Covers.forward v60 (f (T (H y))) mb0
    have v63 : (f (T (H y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (H y))) noL
    have v64 : (f (T (H y))) (P u₁) = 0 := Edit.zeroOffset v50 (f (T (H y))) qshift v62 v63
    have v65 : (f (T d)) (P u₁) = 0 := Edit.zeroOffset v32 (atState f (P u₁)) ry v58 v64
    have v66 : RowIncl (atState k (M x)) (atState f (P u₁)) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f (P u₁)) v30 gs v34 (quietT (T y)) (quietT d) v58 v65 v40
    have v67 : (f (T y)) (P u₁) = 0 := RowIncl.forward v66 (T y) (quietT y)
    have v68 : Covers n (P u₁) := vecLine (Q (Q x)) (g (T (T y))) (f (T y)) n (P u₁) bb1 v43 v45 gs v48 v55 v67 nn
    have v69 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
    have v70 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
    have v71 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v70 T
    have v74 : Covers (R (M (Q x))) (R (P (Q x))) := Covers.map v60 R
    have v76 : (g (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v74 (g (T (H (T y)))) rmb1
    have v77 : (g (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v71 (atState g (R (P (Q x)))) rt rpb1 v76
    have v78 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
    have v79 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v78 T
    have v81 : Covers (P (Q x)) (M (Q x)) := Edit.eqForward v59 (rowB.mpr fN)
    have v82 : Covers (J (P (Q x))) (J (M (Q x))) := Covers.map v81 J
    have v84 : (g (T (H (H y)))) (J (P (Q x))) ≠ 0 := Covers.back v82 (g (T (H (H y)))) jmb1
    have v85 : (g (T d)) (J (P (Q x))) ≠ 0 := Edit.offset0 v79 (atState g (J (P (Q x)))) jpb1 v84
    have v86 : v₀ (P (Q x)) ≠ 0 := Edit.scalar01 v69 (g (T d)) v77 v85
    have v87 : v₀ (P (L' x)) = 0 := zeroVec (P (L' x)) v₀ noL
    have v88 : v₀ (P u₁) ≠ 0 := Edit.offset1 v50 v₀ v86 v87
    have v89 : v₀ n ≠ 0 := Covers.back v68 v₀ v88
    have v91 : RowIncl (f (T (H y))) (f (T d)) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (H y))) (f (T d)) nn gs bb1 fN v13 v46 v38 v17
    have v92 : (f (T d)) (J (Q x)) = 0 := RowIncl.forward v91 (J (Q x)) obs1j0
    have v93 : RowIncl (atState k (M x)) (atState f (J (Q x))) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f (J (Q x))) v30 gs v34 (quietT (T y)) (quietT d) v20 v92 v40
    have v95 : (f (T (H (H y)))) (J (Q x)) = 0 := RowIncl.forward v93 (T (H (H y))) (quietT (H (H y)))
    have v97 : RowIncl (f (T y)) ((f (T (H (H y)))).comp J) := rowLine (Q x) n v₀ (f (T y)) ((f (T (H (H y)))).comp J) v2 v29 v89 b0 v48 v95 ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mpr fN) v45
    have v99 : RowIncl (f (T (T y))) (f (T d)) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (T y))) (f (T d)) nn gs bb1 fs bb0 v46 v38 v24
    have v100 : (f (T d)) (P (R x)) = 0 := RowIncl.forward v99 (P (R x)) pa0
    have v101 : RowIncl (atState k (M x)) (atState f (P (R x))) := rowLine (T (T y)) (T d) (atState g n) (atState k (M x)) (atState f (P (R x))) v30 gs v34 (quietT (T y)) (quietT d) pa0 v100 v40
    have v102 : (f (T y)) (P (R x)) = 0 := RowIncl.forward v101 (T y) (quietT y)
    have v103 : Covers n (P (R x)) := vecLine (Q (Q x)) (g (T (T y))) (f (T y)) n (P (R x)) bb1 v43 v45 gs v48 pa1 v102 nn
    have v104 : ((f (T (H (H y)))).comp J) (P (R x)) = 0 := Covers.forward v103 ((f (T (H (H y)))).comp J) ((axisR ((f (T (H (H y)))).comp J) jma0 jmb0).mpr fN)
    have v106 : ((f (T (H (H y)))).comp J) u ≠ 0 := Edit.offset0 v21 ((f (T (H (H y)))).comp J) v104 jma0
    have v107 : (f (T y)) u ≠ 0 := RowIncl.back v97 u v106
    have v109 : (f (T (H (T y)))) n = 0 := RowIncl.forward v47 (T (H (T y))) (quietT (H (T y)))
    have v110 : (f (T (H (T y)))) (Q (Q x)) = 0 := RowIncl.forward v41 (T (H (T y))) (quietT (H (T y)))
    have v112 : (f (T (H (T y)))) ≠ 0 := rowNonzero (f (T (H (T y)))) (R (M (R x))) rma0
    have v113 : RowIncl (f (T (H (T y)))) (f (T y)) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (H (T y)))) (f (T y)) nn gs bb1 v109 v110 v48 v43 v112
    have v115 : (f (T (H (T y)))) (R (P (Q x))) = 0 := Covers.forward v74 (f (T (H (T y)))) rmb0
    have v116 : (f (T y)) (R (P (Q x))) = 0 := RowIncl.forward v113 (R (P (Q x))) v115
    have v117 : (f (T (H (H y)))) n = 0 := RowIncl.forward v47 (T (H (H y))) (quietT (H (H y)))
    have v118 : (f (T (H (H y)))) (Q (Q x)) = 0 := RowIncl.forward v41 (T (H (H y))) (quietT (H (H y)))
    have v119 : (f (T (H (H y)))) ≠ 0 := rowNonzero (f (T (H (H y)))) (J (M (R x))) jma0
    have v120 : RowIncl (f (T (H (H y)))) (f (T y)) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (H (H y)))) (f (T y)) nn gs bb1 v117 v118 v48 v43 v119
    have v121 : Covers (J (M (Q x))) (J (P (Q x))) := Covers.map v60 J
    have v123 : (f (T (H (H y)))) (J (P (Q x))) = 0 := Covers.forward v121 (f (T (H (H y)))) jmb0
    have v124 : (f (T y)) (J (P (Q x))) = 0 := RowIncl.forward v120 (J (P (Q x))) v123
    have v125 : (f (T y)) u = 0 := Edit.zeroOffset v69 (f (T y)) v86 v116 v124
    exact (v107 v125)
  by_cases gN : g h n = 0
  · have v3 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
    have v30 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
    have v31 : Edit (T y) (H y) d (r y) := toggle y
    have v32 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v31 T
    have v40 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
    have v59 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v70 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
    have v127 : Edit (P x) (M x) u (v x) := step x
    have v132 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v70 (atState k (M x)) rt act (quietT (T y))
    have v137 : Edit (Q (R x)) (L' (R x)) u₁ (v (R x)) := lstep (R x)
    have v138 : Covers (Q (R x)) (L' (R x)) := Edit.eqForward v137 (rowA.mpr gN)
    have v143 : Edit (R x) (J x) u (v₀ x) := jstep x
    have v144 : Edit (Q (R x)) (Q (J x)) (Q u) (v₀ x) := Edit.map v143 Q
    have v146 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v132
    have v147 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v146)
    have v149 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v143 R
    have v150 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v127 R
    have v152 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
    have v153 : (f (T (T y))) (L' (R x)) = 0 := Covers.forward v138 (f (T (T y))) qa0
    have v155 : (g (T (T y))) (L' (R x)) = 0 := Covers.forward v138 (g (T (T y))) qa1
    have v158 : (L' (R x)) ≠ 0 := vecNonzero (L' (R x)) (f (T (H y))) la0
    have v159 : Covers (L' (R x)) (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (L' (R x)) (R (P x)) aa0 aa1 v152 v153 v155 rp0 rp1 v158
    have v160 : Edit (R (P x)) (J (P x)) u (v₀ (P x)) := jstep (P x)
    have v162 : (g (T (H y))) (R (P x)) = 0 := Covers.forward v159 (g (T (H y))) obs0l1
    have v165 : Covers (L' (R x)) (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (L' (R x)) (R (Q x)) aa0 aa1 v152 v153 v155 rb0 rb1 v158
    have v166 : (g (T (H y))) (R (Q x)) = 0 := Covers.forward v165 (g (T (H y))) obs0l1
    have v168 : (g (T (H y))) u ≠ 0 := Edit.offset0 v3 (g (T (H y))) v166 jb1
    have v169 : v₀ (P x) = 0 := Edit.scalar00 v160 (g (T (H y))) v162 obsdj1 v168
    have v170 : Covers (J (P x)) (R (P x)) := Edit.eqBack v160 v169
    have v172 : (f (T (H y))) (R (P x)) = 0 := Covers.forward v170 (f (T (H y))) obsdj0
    have v173 : (R (P x)) = 0 := Covers.only v159 (f (T (H y))) la0 v172
    have v176 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v132
    have v177 : (k y) (R (M x)) = 0 := (bil y (R (M x))).mpr (Or.inr v176)
    have v180 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v132
    have v181 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v180)
    have v184 : (f (T d)) n ≠ 0 := Edit.offset0 v32 (atState f n) fs fN
    have v185 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (quietT (T y)))
    have v186 : (k (T d)) x = 0 := (bil (T d) x).mpr (Or.inl (quietT d))
    have v187 : Covers (L' (R x)) (Q (R x)) := Edit.eqBack v137 (rowA.mpr gN)
    have v188 : (g (T (H y))) (Q (R x)) = 0 := Covers.forward v187 (g (T (H y))) obs0l1
    have v189 : (g (T d)) (Q (R x)) = 0 := Edit.zeroOffset v32 (atState g (Q (R x))) ry qa1 v188
    have v191 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
    have v192 : RowIncl (atState k x) (atState g (Q (R x))) := rowLine (T (T y)) (T d) (atState f n) (atState k x) (atState g (Q (R x))) v30 fs v184 v185 v186 qa1 v189 v191
    have v194 : (g (T d)) n = 0 := Edit.zeroOffset v32 (atState g n) ry gs gN
    have v195 : RowIncl (atState k (M x)) (atState g n) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g n) v30 fs v184 (quietT (T y)) (quietT d) gs v194 v40
    have v196 : (g (T (H (T y)))) n = 0 := RowIncl.forward v195 (T (H (T y))) (quietT (H (T y)))
    have v198 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v152 fs gs pb0 pb1 nn
    have v200 : ((g (T (H (T y)))).comp R) (P (Q x)) = 0 := Covers.forward v198 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v201 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v59 ((g (T (H (T y)))).comp R) (fun e => fN (rowB.mp e)) v200 rmb1
    have v203 : (k y) ≠ 0 := rowNonzero (k y) x obs2
    have v207 : (R (M x)) ≠ 0 := vecNonzero (R (M x)) (f (H (T y))) rq0
    have v208 : Covers (R (M x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M x)) (R (J x)) qc1 v147 v203 rq1 v177 rc1 v181 v207
    have v209 : Covers n (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (P x)) aa0 aa1 v152 fs gs rp0 rp1 nn
    have v210 : (g (T (H (T y)))) (R (P x)) = 0 := Covers.forward v209 (g (T (H (T y)))) v196
    have v211 : (g (T (H (T y)))) (R (M x)) = 0 := Edit.right0 v150 (g (T (H (T y)))) v201 v210
    have v212 : (g (T (H (T y)))) (R (J x)) = 0 := Covers.forward v208 (g (T (H (T y)))) v211
    have v213 : (g (T (H (T y)))) (R (R x)) = 0 := Edit.left0 v149 (g (T (H (T y)))) v201 v212
    have v214 : Covers (L' (R x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (L' (R x)) n aa0 aa1 v152 v153 v155 fs gs v158
    have v215 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
    have v216 : Edit (Q (P (J x))) (Q (M (J x))) (Q u) (v (J x)) := Edit.map v215 Q
    have v218 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
    have v220 : v (J x) ≠ 0 := Edit.scalar01 v215 (f (H (H y))) v218 obsju0
    have v221 : ((k (H y)).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp Q) noJ
    have v222 : (k (H (H (T y)))) (Q (P (J x))) = 0 := (bil (H (H (T y))) (Q (P (J x)))).mpr (Or.inr v221)
    have v224 : (k (H (H (T y)))) (Q u) = 0 := Edit.zeroOffset v216 (k (H (H (T y)))) v220 v222 obsju12
    have v225 : (k (H (H (T y)))) (Q (J x)) = 0 := (bil (H (H (T y))) (Q (J x))).mpr (Or.inr v146)
    have v226 : (k (H (H (T y)))) (Q (R x)) = 0 := Edit.left0 v144 (k (H (H (T y)))) v224 v225
    have v227 : (k (H (H (T y)))) (L' (R x)) = 0 := Covers.forward v138 (k (H (H (T y)))) v226
    have v228 : (k (H (H (T y)))) n = 0 := Covers.forward v214 (k (H (H (T y)))) v227
    have v229 : Edit (R (P (J x))) (R (M (J x))) (R u) (v (J x)) := Edit.map v215 R
    have v230 : ((k (H y)).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp R) noJ
    have v231 : (k (H (H (T y)))) (R (P (J x))) = 0 := (bil (H (H (T y))) (R (P (J x)))).mpr (Or.inr v230)
    have v233 : (k (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v229 (k (H (H (T y)))) v220 v231 obsju02
    have v234 : (k (H (H (T y)))) (R (J x)) = 0 := (bil (H (H (T y))) (R (J x))).mpr (Or.inr v180)
    have v235 : (k (H (H (T y)))) (R (R x)) = 0 := Edit.left0 v149 (k (H (H (T y)))) v233 v234
    have v237 : (g (T (H (T y)))) ≠ 0 := rowNonzero (g (T (H (T y)))) (Q (M (Q x))) qmb1
    have v238 : RowIncl (g (T (H (T y)))) (k (H (H (T y)))) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (k (H (H (T y)))) nn fs aa0 v196 v213 v228 v235 v237
    have v240 : ((g (T (H (T y)))).comp Q) (P (Q x)) = 0 := Covers.forward v198 ((g (T (H (T y)))).comp Q) ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN)
    have v241 : ((g (T (H (T y)))).comp Q) u ≠ 0 := Edit.offset0 v59 ((g (T (H (T y)))).comp Q) v240 qmb1
    have v242 : ((g (T (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (T y)))).comp Q) noJ
    have v243 : ((g (T (H (T y)))).comp Q) (M (J x)) ≠ 0 := Edit.rightHit v215 ((g (T (H (T y)))).comp Q) v220 v241 v242
    have v244 : (k (H (H (T y)))) = 0 := RowIncl.only v238 (Q (M (J x))) v243 obsju12
    have v245 : (k (H (H (T y)))) x = 0 := zeroRow (k (H (H (T y)))) x v244
    have v246 : (g (H (H (T y)))) (Q (R x)) = 0 := RowIncl.forward v192 (H (H (T y))) v245
    by_cases cdv : P x = 0
    · have v129 : ((k (H y)).comp Q) (P x) = 0 := zeroVec (P x) ((k (H y)).comp Q) cdv
      have v133 : (k (H y)) (Q (M x)) = 0 := rankR0 (bil (H (T y)) (Q (M x))) obsu12 v132
      have v134 : ((k (H y)).comp Q) u = 0 := Edit.zeroOffset v127 ((k (H y)).comp Q) qshift v129 v133
      have v135 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr v134)
      have v140 : (f (T (H y))) (Q (R x)) ≠ 0 := Covers.back v138 (f (T (H y))) la0
      have v141 : (Q (R x)) ≠ 0 := vecNonzero (Q (R x)) (f (T (H y))) v140
      have v148 : (k y) (Q (R x)) = 0 := Edit.left0 v144 (k y) v135 v147
      have v174 : (k y) (R (P x)) = 0 := zeroVec (R (P x)) (k y) v173
      have v178 : (k y) (R u) = 0 := Edit.zeroOffset v150 (k y) qshift v174 v177
      have v182 : (k y) (R (R x)) = 0 := Edit.left0 v149 (k y) v178 v181
      have v247 : ((g (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp R) noJ
      have v249 : (g (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v229 (g (H (H (T y)))) v220 v247 obsju01
      have v250 : (g (H (H (T y)))) (R (P x)) = 0 := zeroVec (R (P x)) (g (H (H (T y)))) v173
      have v251 : (g (H (H (T y)))) (R (M x)) = 0 := Edit.right0 v150 (g (H (H (T y)))) v249 v250
      have v252 : (g (H (H (T y)))) (R (J x)) = 0 := Covers.forward v208 (g (H (H (T y)))) v251
      have v253 : (g (H (H (T y)))) (R (R x)) = 0 := Edit.left0 v149 (g (H (H (T y)))) v249 v252
      have v254 : RowIncl (k y) (g (H (H (T y)))) := rowLine (Q (R x)) (R (R x)) (f (T (T y))) (k y) (g (H (H (T y)))) v141 qa0 aa0 v148 v182 v246 v253 v203
      have v255 : ((g (H (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp Q) noJ
      have v257 : (g (H (H (T y)))) (Q u) ≠ 0 := Edit.offset0 v216 (g (H (H (T y)))) v255 obsju11
      have v258 : (k y) (Q u) ≠ 0 := RowIncl.back v254 (Q u) v257
      exact (v258 v135)
    have v21 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
    have v24 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
    have v71 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v70 T
    have v78 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
    have v79 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v78 T
    have v260 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
    have v262 : (k y) u₁ ≠ 0 := rankNE (bil y u₁) v260 ku₁
    have v263 : (R x) ≠ 0 := vecNonzero (R x) (f (T y)) a0
    have v264 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v152 fs gs pa0 pa1 nn
    have v265 : Edit (Q (P (R x))) (L' (P (R x))) u₁ (v (P (R x))) := lstep (P (R x))
    have v267 : Covers (M (R x)) (P (R x)) := Edit.eqBack v21 (rowA.mpr gN)
    have v268 : Covers (Q (M (R x))) (Q (P (R x))) := Covers.map v267 Q
    have v270 : (f (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v268 (f (T (H (T y)))) qma0
    have v271 : (f (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v71 (atState f (Q (P (R x)))) rt qpa0 v270
    have v273 : Covers (P (R x)) (M (R x)) := Edit.eqForward v21 (rowA.mpr gN)
    have v274 : Covers (L' (P (R x))) (L' (M (R x))) := Covers.map v273 L'
    have v276 : (f (T (H (H y)))) (L' (P (R x))) ≠ 0 := Covers.back v274 (f (T (H (H y)))) lma0
    have v277 : (f (T d)) (L' (P (R x))) ≠ 0 := Edit.offset0 v79 (atState f (L' (P (R x)))) lpa0 v276
    have v278 : v (P (R x)) ≠ 0 := Edit.scalar01 v265 (f (T d)) v271 v277
    have v279 : v n ≠ 0 := Covers.back v264 v v278
    have v281 : (f (T d)) (R (P x)) = 0 := Edit.zeroOffset v32 (atState f (R (P x))) ry rp0 v172
    have v282 : RowIncl (atState k (M x)) (atState f (R (P x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState f (R (P x))) v30 fs v184 (quietT (T y)) (quietT d) rp0 v281 v40
    have v283 : (f (T (H (T y)))) (R (P x)) = 0 := RowIncl.forward v282 (T (H (T y))) (quietT (H (T y)))
    have v286 : (g (T y)) n = 0 := RowIncl.forward v195 (T y) (quietT y)
    have v287 : (g (T (H (H y)))) n = 0 := RowIncl.forward v195 (T (H (H y))) (quietT (H (H y)))
    have v288 : (g (T (H (H y)))) (R (P x)) = 0 := Covers.forward v209 (g (T (H (H y)))) v287
    have v289 : RowIncl (g (T (H (T y)))) (g (T (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (H (T y)))) (g (T (T y))) nn fs aa0 v196 v213 gs aa1 v237
    have v290 : (g (T (T y))) (R n) = 0 := RowIncl.forward v289 (R n) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v292 : RowIncl (atState k (M x)) (atState g (R n)) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (R n)) v30 fs v184 (quietT (T y)) (quietT d) v290 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v40
    have v293 : (g (T (H (H y)))) (R n) = 0 := RowIncl.forward v292 (T (H (H y))) (quietT (H (H y)))
    have v294 : (g (T y)) ≠ 0 := rowNonzero (g (T y)) (Q x) b1
    have v295 : RowIncl (g (T y)) ((g (T (H (H y)))).comp R) := rowLine (P x) n ((f (T (H (T y)))).comp R) (g (T y)) ((g (T (H (H y)))).comp R) cdv v283 (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e)) p1 v286 v288 v293 v294
    have v296 : Covers n (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (Q x)) aa0 aa1 v152 fs gs rb0 rb1 nn
    have v297 : (g (T (H (H y)))) (R (Q x)) = 0 := Covers.forward v296 (g (T (H (H y)))) v287
    have v298 : ((g (T (H (H y)))).comp R) = 0 := RowIncl.only v295 (Q x) b1 v297
    have v299 : ((g (T (H (H y)))).comp R) x = 0 := zeroRow ((g (T (H (H y)))).comp R) x v298
    have v303 : Covers n (Q (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (Q (P x)) aa0 aa1 v152 fs gs qp0 qp1 nn
    have v304 : (g (T d)) (Q (P x)) = 0 := Covers.forward v303 (g (T d)) v194
    have v305 : RowIncl (atState k x) (atState g (Q (P x))) := rowLine (T (T y)) (T d) (atState f n) (atState k x) (atState g (Q (P x))) v30 fs v184 v185 v186 qp1 v304 v191
    have v306 : (g (H (H (T y)))) (Q (P x)) = 0 := RowIncl.forward v305 (H (H (T y))) v245
    have v307 : (k (H y)) (R (P x)) = 0 := zeroVec (R (P x)) (k (H y)) v173
    have v308 : (k (H y)) (R u) = 0 := Edit.zeroOffset v150 (k (H y)) qshift v307 v176
    have v309 : ((k (H y)).comp R) (R x) = 0 := Edit.left0 v143 ((k (H y)).comp R) v308 v180
    have v310 : ((g (H (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (H (H (T y)))).comp Q) (M (J x)) obsju11
    have v311 : RowIncl ((g (H (H (T y)))).comp Q) ((k (H y)).comp R) := rowLine (P x) (R x) (f (T y)) ((g (H (H (T y)))).comp Q) ((k (H y)).comp R) cdv p0 a0 v306 v246 v307 v309 v310
    have v312 : ((k (H y)).comp R) (M (J x)) = 0 := Edit.right0 v215 ((k (H y)).comp R) v308 v230
    have v313 : ((k (H y)).comp R) = 0 := RowIncl.only v311 (M (J x)) obsju11 v312
    have v314 : ((k (H y)).comp R) x = 0 := zeroRow ((k (H y)).comp R) x v313
    have v315 : (k y) (R x) = 0 := (bil y (R x)).mpr (Or.inr v314)
    have v317 : RowIncl (g (T y)) ((f (T (T y))).comp Q) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((f (T (T y))).comp Q) cdv p0 a0 p1 a1 qp0 qa0 v294
    have v318 : ((f (T (T y))).comp Q) = 0 := RowIncl.only v317 (Q x) b1 bb0
    have v319 : ((f (T (T y))).comp Q) x = 0 := zeroRow ((f (T (T y))).comp Q) x v318
    have v320 : (g (T y)) (R (Q x)) = 0 := Covers.forward v296 (g (T y)) v286
    have v321 : v₀ (Q x) ≠ 0 := Edit.scalar01 v3 (g (T (H y))) v166 jb1
    have v322 : RowIncl (atState k (M x)) (atState g (Q (R x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (Q (R x))) v30 fs v184 (quietT (T y)) (quietT d) qa1 v189 v40
    have v323 : (g (T (H (T y)))) (Q (R x)) = 0 := RowIncl.forward v322 (T (H (T y))) (quietT (H (T y)))
    have v324 : ((g (T (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (T (H (T y)))).comp Q) (M (Q x)) qmb1
    have v325 : RowIncl ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) := rowLine (R x) n v ((g (T (H (T y)))).comp Q) ((g (T (H (T y)))).comp R) v263 (rowA.mpr gN) v279 v323 ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN) v213 (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1) v324
    have v326 : ((g (T (H (T y)))).comp R) = 0 := RowIncl.only v325 (M (Q x)) qmb1 rmb1
    have v327 : ((g (T (H (T y)))).comp R) x = 0 := zeroRow ((g (T (H (T y)))).comp R) x v326
    have v328 : RowIncl (g (T y)) (g (T (H (T y)))) := rowLine (R x) n v (g (T y)) (g (T (H (T y)))) v263 (rowA.mpr gN) v279 a1 v286 v327 v196 v294
    have v329 : RowIncl ((g (T (H (T y)))).comp Q) (g (T y)) := rowLine (R x) n v ((g (T (H (T y)))).comp Q) (g (T y)) v263 (rowA.mpr gN) v279 v323 ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mpr gN) a1 v286 v324
    have v330 : ((g (T (H (T y)))).comp Q) (Q x) ≠ 0 := RowIncl.back v329 (Q x) b1
    have v331 : (g (T y)) (Q (Q x)) ≠ 0 := RowIncl.back v328 (Q (Q x)) v330
    have v332 : (g (T y)) (P (Q x)) = 0 := Covers.forward v198 (g (T y)) v286
    have v333 : (g (T d)) (L' (R x)) = 0 := Edit.zeroOffset v32 (atState g (L' (R x))) ry v155 obs0l1
    have v334 : RowIncl (atState k (M x)) (atState g (L' (R x))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (L' (R x))) v30 fs v184 (quietT (T y)) (quietT d) v155 v333 v40
    have v335 : (g (T y)) (L' (R x)) = 0 := RowIncl.forward v334 (T y) (quietT y)
    have v336 : Edit (R (P (Q x))) (R (M (Q x))) (R u) (v (Q x)) := Edit.map v59 R
    have v337 : Edit (T (H (T y))) (H (H (T y))) d (r (H (T y))) := toggle (H (T y))
    have v338 : (k (H (H (T y)))) (M x) = 0 := zeroRow (k (H (H (T y)))) (M x) v244
    have v339 : r (H (T y)) = 0 := Edit.scalar00 v337 (atState k (M x)) (quietT (H (T y))) v338 act
    have v340 : Covers (T (H (T y))) (H (H (T y))) := Edit.eqForward v337 v339
    have v341 : ((f (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp R) noJ
    have v343 : (f (H (H (T y)))) (R u) ≠ 0 := Edit.offset0 v229 (f (H (H (T y)))) v341 obsju00
    have v344 : (f (T (H (T y)))) (R u) ≠ 0 := Covers.back v340 (atState f (R u)) v343
    have v345 : (f (T (H (T y)))) (R (P (Q x))) ≠ 0 := Edit.leftHit v336 (f (T (H (T y)))) (fun e => fN (rowB.mp e)) v344 rmb0
    have v346 : (P (Q x)) ≠ 0 := vecNonzero (P (Q x)) ((f (T (H (T y)))).comp R) v345
    have v347 : Covers (P (Q x)) (L' (R x)) := vecLine (Q (Q x)) (g (T y)) (f (T (T y))) (P (Q x)) (L' (R x)) v331 bb0 v24 v332 pb0 v335 v153 v346
    have v348 : (f (T (H y))) (P (Q x)) ≠ 0 := Covers.back v347 (f (T (H y))) la0
    have v349 : (f (T (H y))) u ≠ 0 := Edit.offset1 v59 (f (T (H y))) v348 mb0
    have v350 : (f (T (H y))) (R (Q x)) ≠ 0 := Edit.leftHit v3 (f (T (H y))) v321 v349 obs1j0
    have v351 : (R (Q x)) ≠ 0 := vecNonzero (R (Q x)) (f (T (H y))) v350
    have v352 : Covers (R (Q x)) n := vecLine (Q x) (g (T y)) (f (T (T y))) (R (Q x)) n b1 v319 v24 v320 rb0 v286 fs v351
    have v353 : ((k (H y)).comp R) (Q x) = 0 := zeroRow ((k (H y)).comp R) (Q x) v313
    have v354 : (k y) (R (Q x)) = 0 := (bil y (R (Q x))).mpr (Or.inr v353)
    have v355 : (k y) n = 0 := Covers.forward v352 (k y) v354
    have v356 : (g (T (H (H y)))) ≠ 0 := rowNonzero (g (T (H (H y)))) (J (M (Q x))) jmb1
    have v357 : RowIncl (g (T (H (H y)))) (k y) := rowLine (R x) n v (g (T (H (H y)))) (k y) v263 (rowA.mpr gN) v279 v299 v287 v315 v355 v356
    have v359 : (g (T (H (T y)))) (Q (P (R x))) = 0 := Covers.forward v268 (g (T (H (T y)))) qma1
    have v360 : (g (T (T y))) (Q (P (R x))) = 0 := RowIncl.forward v289 (Q (P (R x))) v359
    have v362 : (g (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v71 (atState g (Q (P (R x)))) rt qpa1 v359
    have v363 : RowIncl (atState k (M x)) (atState g (Q (P (R x)))) := rowLine (T (T y)) (T d) (atState f n) (atState k (M x)) (atState g (Q (P (R x)))) v30 fs v184 (quietT (T y)) (quietT d) v360 v362 v40
    have v364 : (g (T (H (H y)))) (Q (P (R x))) = 0 := RowIncl.forward v363 (T (H (H y))) (quietT (H (H y)))
    have v365 : Covers (L' (M (R x))) (L' (P (R x))) := Covers.map v267 L'
    have v367 : (g (T (H (H y)))) (L' (P (R x))) = 0 := Covers.forward v365 (g (T (H (H y)))) obs0ul1
    have v368 : (g (T (H (H y)))) u₁ = 0 := Edit.zeroOffset v265 (g (T (H (H y)))) v278 v364 v367
    have v369 : (k y) u₁ = 0 := RowIncl.forward v357 u₁ v368
    exact (v262 v369)
  have v21 : Edit (P (R x)) (M (R x)) u (v (R x)) := step (R x)
  have v30 : (T (T y)) ≠ 0 := vecNonzero (T (T y)) (atState f (R (R x))) aa0
  have v31 : Edit (T y) (H y) d (r y) := toggle y
  have v32 : Edit (T (T y)) (T (H y)) (T d) (r y) := Edit.map v31 T
  have v40 : (atState k (M x)) ≠ 0 := rowNonzero (atState k (M x)) (H y) q2
  have v70 : Edit (T (T y)) (H (T y)) d (r (T y)) := toggle (T y)
  have v71 : Edit (T (T (T y))) (T (H (T y))) (T d) (r (T y)) := Edit.map v70 T
  have v78 : Edit (T (H y)) (H (H y)) d (r (H y)) := toggle (H y)
  have v127 : Edit (P x) (M x) u (v x) := step x
  have v132 : (k (H (T y))) (M x) ≠ 0 := Edit.rightHit v70 (atState k (M x)) rt act (quietT (T y))
  have v143 : Edit (R x) (J x) u (v₀ x) := jstep x
  have v146 : (k (H y)) (Q (J x)) = 0 := rankR0 (bil (H (T y)) (Q (J x))) qc2 v132
  have v147 : (k y) (Q (J x)) = 0 := (bil y (Q (J x))).mpr (Or.inr v146)
  have v149 : Edit (R (R x)) (R (J x)) (R u) (v₀ x) := Edit.map v143 R
  have v150 : Edit (R (P x)) (R (M x)) (R u) (v x) := Edit.map v127 R
  have v152 : (g (T (T y))) ≠ 0 := rowNonzero (g (T (T y))) (Q (Q x)) bb1
  have v160 : Edit (R (P x)) (J (P x)) u (v₀ (P x)) := jstep (P x)
  have v176 : (k (H y)) (R (M x)) = 0 := rankR0 (bil (H (T y)) (R (M x))) obsu02 v132
  have v177 : (k y) (R (M x)) = 0 := (bil y (R (M x))).mpr (Or.inr v176)
  have v180 : (k (H y)) (R (J x)) = 0 := rankR0 (bil (H (T y)) (R (J x))) rc2 v132
  have v181 : (k y) (R (J x)) = 0 := (bil y (R (J x))).mpr (Or.inr v180)
  have v185 : (k (T (T y))) x = 0 := (bil (T (T y)) x).mpr (Or.inl (quietT (T y)))
  have v191 : (atState k x) ≠ 0 := rowNonzero (atState k x) y obs2
  have v203 : (k y) ≠ 0 := rowNonzero (k y) x obs2
  have v209 : Covers n (R (P x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (P x)) aa0 aa1 v152 fs gs rp0 rp1 nn
  have v215 : Edit (P (J x)) (M (J x)) u (v (J x)) := step (J x)
  have v216 : Edit (Q (P (J x))) (Q (M (J x))) (Q u) (v (J x)) := Edit.map v215 Q
  have v218 : (f (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (H y))) noJ
  have v220 : v (J x) ≠ 0 := Edit.scalar01 v215 (f (H (H y))) v218 obsju0
  have v221 : ((k (H y)).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp Q) noJ
  have v222 : (k (H (H (T y)))) (Q (P (J x))) = 0 := (bil (H (H (T y))) (Q (P (J x)))).mpr (Or.inr v221)
  have v224 : (k (H (H (T y)))) (Q u) = 0 := Edit.zeroOffset v216 (k (H (H (T y)))) v220 v222 obsju12
  have v229 : Edit (R (P (J x))) (R (M (J x))) (R u) (v (J x)) := Edit.map v215 R
  have v230 : ((k (H y)).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((k (H y)).comp R) noJ
  have v231 : (k (H (H (T y)))) (R (P (J x))) = 0 := (bil (H (H (T y))) (R (P (J x)))).mpr (Or.inr v230)
  have v233 : (k (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v229 (k (H (H (T y)))) v220 v231 obsju02
  have v247 : ((g (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp R) noJ
  have v255 : ((g (H (H (T y)))).comp Q) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (H (T y)))).comp Q) noJ
  have v257 : (g (H (H (T y)))) (Q u) ≠ 0 := Edit.offset0 v216 (g (H (H (T y)))) v255 obsju11
  have v264 : Covers n (P (R x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (R x)) aa0 aa1 v152 fs gs pa0 pa1 nn
  have v337 : Edit (T (H (T y))) (H (H (T y))) d (r (H (T y))) := toggle (H (T y))
  have v341 : ((f (H (H (T y)))).comp R) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (H (T y)))).comp R) noJ
  have v343 : (f (H (H (T y)))) (R u) ≠ 0 := Edit.offset0 v229 (f (H (H (T y)))) v341 obsju00
  have v372 : (R (J x)) ≠ 0 := vecNonzero (R (J x)) (f (H (T y))) rc0
  have v376 : Edit (P (J x)) (Z (J x)) a₂ (b₂ (J x)) := zstep (J x)
  have v377 : (k (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (k (H (S y))) noJ
  have v379 : (k (H (S y))) a₂ ≠ 0 := Edit.offset0 v376 (k (H (S y))) v377 obsj22
  have v381 : (R (R x)) ≠ 0 := vecNonzero (R (R x)) (f (T (T y))) aa0
  have v404 : Edit (H (T y)) (H (H y)) (H d) (r y) := Edit.map v31 H
  have v409 : ((g (T (H (T y)))).comp R) (P (R x)) = 0 := Covers.forward v264 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
  have v428 : Edit (T (H (S y))) (H (H (S y))) d (r (H (S y))) := toggle (H (S y))
  have v430 : (k (T (H (S y)))) (Z (M (J x))) = 0 := (bil (T (H (S y))) (Z (M (J x)))).mpr (Or.inl (quietT (H (S y))))
  have v432 : r (H (S y)) ≠ 0 := Edit.scalar01 v428 (atState k (Z (M (J x)))) v430 zmc2
  have v434 : Edit (Z (P (J x))) (Z (M (J x))) (Z u) (v (J x)) := Edit.map v215 Z
  have v435 : Edit (T (W' y)) (H (W' y)) d (r (W' y)) := toggle (W' y)
  have v437 : ((g (T (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (W' y))).comp Z) noJ
  have v438 : ((g (H (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (W' y))).comp Z) noJ
  have v439 : (g d) (Z (P (J x))) = 0 := Edit.zeroOffset v435 (atState g (Z (P (J x)))) re v437 v438
  have v440 : ((g (T (H (S y)))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (S y)))).comp Z) noJ
  have v441 : (g (H (H (S y)))) (Z (P (J x))) = 0 := Edit.right0 v428 (atState g (Z (P (J x)))) v439 v440
  have v443 : (g (H (H (S y)))) (Z u) = 0 := Edit.zeroOffset v434 (g (H (H (S y)))) v220 v441 obsju21
  have v444 : (g d) (Z u) = 0 := Edit.zeroOffset v428 (atState g (Z u)) v432 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v443
  have v472 : ((g (H (H (T y)))).comp R) u = 0 := Edit.zeroOffset v215 ((g (H (H (T y)))).comp R) v220 v247 obsju01
  have v498 : b₂ (J x) ≠ 0 := Edit.scalar01 v376 (k (H (S y))) v377 obsj22
  have v499 : (g d) (P (J x)) = 0 := zeroVec (P (J x)) (g d) noJ
  have v500 : Edit (Z (R x)) (Z (J x)) (Z u) (v₀ x) := Edit.map v143 Z
  have v501 : Edit (T (S y)) (H (S y)) d (r (S y)) := toggle (S y)
  have v503 : (k (T (S y))) (Z (J x)) = 0 := (bil (T (S y)) (Z (J x))).mpr (Or.inl (quietT (S y)))
  have v504 : r (S y) ≠ 0 := Edit.scalar01 v501 (atState k (Z (J x))) v503 obsj22
  have v506 : Edit (P (R x)) (Z (R x)) a₂ (b₂ (R x)) := zstep (R x)
  have v507 : (g (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (H (S y))) noJ
  have v509 : (g (H (S y))) a₂ = 0 := Edit.zeroOffset v376 (g (H (S y))) v498 v507 obsj21
  have v517 : (k (T (H y))) x = 0 := (bil (T (H y)) x).mpr (Or.inl (quietT (H y)))
  have v524 : Edit (P (Q x)) (Z (Q x)) a₂ (b₂ (Q x)) := zstep (Q x)
  have v525 : (f d) (P (J x)) = 0 := zeroVec (P (J x)) (f d) noJ
  have v527 : ((f (T (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (W' y))).comp Z) noJ
  have v528 : ((f (H (W' y))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (H (W' y))).comp Z) noJ
  have v529 : (f d) (Z (P (J x))) = 0 := Edit.zeroOffset v435 (atState f (Z (P (J x)))) re v527 v528
  have v530 : ((f (T (H (S y)))).comp Z) (P (J x)) = 0 := zeroVec (P (J x)) ((f (T (H (S y)))).comp Z) noJ
  have v531 : (f (H (H (S y)))) (Z (P (J x))) = 0 := Edit.right0 v428 (atState f (Z (P (J x)))) v529 v530
  have v533 : (f (H (H (S y)))) (Z u) = 0 := Edit.zeroOffset v434 (f (H (H (S y)))) v220 v531 obsju20
  have v534 : (f d) (Z u) = 0 := Edit.zeroOffset v428 (atState f (Z u)) v432 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v533
  have v536 : (f (H (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (H (S y))) noJ
  have v538 : (f (H (S y))) a₂ = 0 := Edit.zeroOffset v376 (f (H (S y))) v498 v536 obsj20
  have v550 : (k (T (S y))) x = 0 := (bil (T (S y)) x).mpr (Or.inl (quietT (S y)))
  by_cases c0dv : P a = 0
  · have v49 : Edit (Q x) (L' x) u₁ (v x) := lstep x
    have v50 : Edit (P (Q x)) (P (L' x)) (P u₁) (v x) := Edit.map v49 P
    have v54 : (g (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (g (T (T y))) noL
    have v55 : (g (T (T y))) (P u₁) = 0 := Edit.zeroOffset v50 (g (T (T y))) qshift pb1 v54
    have v57 : (f (T (T y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (T y))) noL
    have v58 : (f (T (T y))) (P u₁) = 0 := Edit.zeroOffset v50 (f (T (T y))) qshift pb0 v57
    have v59 : Edit (P (Q x)) (M (Q x)) u (v (Q x)) := step (Q x)
    have v63 : (f (T (H y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (H y))) noL
    have v69 : Edit (R (P (Q x))) (J (P (Q x))) u (v₀ (P (Q x))) := jstep (P (Q x))
    have v79 : Edit (T (T (H y))) (T (H (H y))) (T d) (r (H y)) := Edit.map v78 T
    have v198 : Covers n (P (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (P (Q x)) aa0 aa1 v152 fs gs pb0 pb1 nn
    have v200 : ((g (T (H (T y)))).comp R) (P (Q x)) = 0 := Covers.forward v198 ((g (T (H (T y)))).comp R) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v207 : (R (M x)) ≠ 0 := vecNonzero (R (M x)) (f (H (T y))) rq0
    have v208 : Covers (R (M x)) (R (J x)) := vecLine (Q (J x)) (g (H (T y))) (k y) (R (M x)) (R (J x)) qc1 v147 v203 rq1 v177 rc1 v181 v207
    have v234 : (k (H (H (T y)))) (R (J x)) = 0 := (bil (H (H (T y))) (R (J x))).mpr (Or.inr v180)
    have v235 : (k (H (H (T y)))) (R (R x)) = 0 := Edit.left0 v149 (k (H (H (T y)))) v233 v234
    have v237 : (g (T (H (T y)))) ≠ 0 := rowNonzero (g (T (H (T y)))) (Q (M (Q x))) qmb1
    have v249 : (g (H (H (T y)))) (R u) = 0 := Edit.zeroOffset v229 (g (H (H (T y)))) v220 v247 obsju01
    have v260 : (k y) (M x) ≠ 0 := rankL1 (bil y x) obs2
    have v373 : (k (H (S y))) (R (J x)) = 0 := (bil (H (S y)) (R (J x))).mpr (Or.inr v180)
    have v374 : (k (H (S y))) (Q (J x)) = 0 := (bil (H (S y)) (Q (J x))).mpr (Or.inr v146)
    have v375 : RowIncl (k y) (k (H (S y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k y) (k (H (S y))) v372 rc1 qc1 v181 v147 v373 v374 v203
    have v380 : (k y) a₂ ≠ 0 := RowIncl.back v375 a₂ v379
    have v382 : (T (H y)) ≠ 0 := vecNonzero (T (H y)) (atState f (J (R x))) obs0j0
    have v385 : (g (T (H y))) (P (R x)) = 0 := zeroVec (P (R x)) (g (T (H y))) c0dv
    have v387 : (g (T (H y))) u = 0 := Edit.zeroOffset v21 (g (T (H y))) (fun e => gN (rowA.mp e)) v385 ma1
    have v388 : (g (T d)) (R (P (Q x))) = 0 := Edit.zeroOffset v71 (atState g (R (P (Q x)))) rt rpb1 v200
    have v389 : ((g (T (H (H y)))).comp J) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (H y)))).comp J) c0dv
    have v391 : ((g (T (H (H y)))).comp J) u = 0 := Edit.zeroOffset v21 ((g (T (H (H y)))).comp J) (fun e => gN (rowA.mp e)) v389 jma1
    have v392 : ((g (T (H (H y)))).comp J) (P (Q x)) ≠ 0 := Edit.left1 v59 ((g (T (H (H y)))).comp J) v391 jmb1
    have v393 : (g (T d)) (J (P (Q x))) ≠ 0 := Edit.offset0 v79 (atState g (J (P (Q x)))) jpb1 v392
    have v394 : (g (T d)) u ≠ 0 := Edit.offset0 v69 (g (T d)) v388 v393
    have v396 : Edit (R (R x)) (J (R x)) u (v₀ (R x)) := jstep (R x)
    have v398 : (g (T (H y))) (R (R x)) = 0 := Edit.left0 v396 (g (T (H y))) v387 obs0j1
    have v399 : (g (T d)) (R (R x)) = 0 := Edit.zeroOffset v32 (atState g (R (R x))) ry aa1 v398
    have v400 : RowIncl (atState k (M x)) (atState g (R (R x))) := rowLine (T (H y)) (T d) (atState g u) (atState k (M x)) (atState g (R (R x))) v382 v387 v394 (quietT (H y)) (quietT d) v398 v399 v40
    have v402 : (g (T (H d))) (R (R x)) = 0 := RowIncl.forward v400 (T (H d)) (quietT (H d))
    have v403 : Covers (R n) (R (P (Q x))) := Covers.map v198 R
    have v405 : Edit (T (H (T y))) (T (H (H y))) (T (H d)) (r y) := Edit.map v404 T
    have v406 : Edit (R (M (R x))) (J (M (R x))) u (v₀ (M (R x))) := jstep (M (R x))
    have v408 : (R u) ≠ 0 := vecNonzero (R u) (f (H (H (T y)))) v343
    have v410 : ((g (T (H (T y)))).comp R) u = 0 := Edit.zeroOffset v21 ((g (T (H (T y)))).comp R) (fun e => gN (rowA.mp e)) v409 rma1
    have v411 : ((g (T (H (T y)))).comp Q) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (T y)))).comp Q) c0dv
    have v412 : ((g (T (H (T y)))).comp Q) u = 0 := Edit.zeroOffset v21 ((g (T (H (T y)))).comp Q) (fun e => gN (rowA.mp e)) v411 qma1
    have v413 : ((g (H (H (T y)))).comp Q) u ≠ 0 := Edit.offset0 v215 ((g (H (H (T y)))).comp Q) v255 obsju11
    have v414 : ((g (H (H (T y)))).comp Q) (P (R x)) = 0 := zeroVec (P (R x)) ((g (H (H (T y)))).comp Q) c0dv
    have v415 : ((g (H (H (T y)))).comp Q) (M (R x)) ≠ 0 := Edit.rightHit v21 ((g (H (H (T y)))).comp Q) (fun e => gN (rowA.mp e)) v413 v414
    have v416 : r (H (T y)) ≠ 0 := Edit.scalar01 v337 (atState g (Q (M (R x)))) qma1 v415
    have v417 : (k (H (H (T y)))) (M x) ≠ 0 := Edit.rightHit v337 (atState k (M x)) v416 act (quietT (H (T y)))
    have v418 : (k (H y)) (R u) = 0 := rankR0 (bil (H (H (T y))) (R u)) v233 v417
    have v419 : (k (H y)) (Q u) = 0 := rankR0 (bil (H (H (T y))) (Q u)) v224 v417
    have v420 : RowIncl (g (T (H (T y)))) (k (H y)) := rowLine (R u) (Q u) (g (H (H (T y)))) (g (T (H (T y)))) (k (H y)) v408 v249 v257 v410 v412 v418 v419 v237
    have v422 : ((k (H y)).comp J) (P (R x)) = 0 := zeroVec (P (R x)) ((k (H y)).comp J) c0dv
    have v423 : ((k (H y)).comp J) (M (R x)) ≠ 0 := Edit.rightHit v21 ((k (H y)).comp J) (fun e => gN (rowA.mp e)) uj v422
    have v424 : (g (T (H (T y)))) (J (M (R x))) ≠ 0 := RowIncl.back v420 (J (M (R x))) v423
    have v425 : v₀ (M (R x)) ≠ 0 := Edit.scalar01 v406 (g (T (H (T y)))) rma1 v424
    have v427 : (k y) (Z u) ≠ 0 := rankNE (bil y (Z u)) v260 uz
    have v445 : Edit (T (H (W' y))) (H (H (W' y))) d (r (H (W' y))) := toggle (H (W' y))
    have v446 : ((g (T (H (W' y)))).comp W) (P (R x)) = 0 := zeroVec (P (R x)) ((g (T (H (W' y)))).comp W) c0dv
    have v448 : ((g (T (H (W' y)))).comp W) u = 0 := Edit.zeroOffset v21 ((g (T (H (W' y)))).comp W) (fun e => gN (rowA.mp e)) v446 wma1
    have v449 : Edit (W (P (J x))) (W (M (J x))) (W u) (v (J x)) := Edit.map v215 W
    have v450 : ((g (T (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (W' y))).comp W) noJ
    have v451 : ((g (H (W' y))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (H (W' y))).comp W) noJ
    have v452 : (g d) (W (P (J x))) = 0 := Edit.zeroOffset v435 (atState g (W (P (J x)))) re v450 v451
    have v453 : ((g (T (H (W' y)))).comp W) (P (J x)) = 0 := zeroVec (P (J x)) ((g (T (H (W' y)))).comp W) noJ
    have v454 : (g (H (H (W' y)))) (W (P (J x))) = 0 := Edit.right0 v445 (atState g (W (P (J x)))) v452 v453
    have v456 : (g (H (H (W' y)))) (W u) ≠ 0 := Edit.offset0 v449 (g (H (H (W' y)))) v454 obsjuw1
    have v457 : (g d) (W u) ≠ 0 := Edit.offset0 v445 (atState g (W u)) v448 v456
    have v458 : (g d) ≠ 0 := rowNonzero (g d) (W u) v457
    have v459 : (k (H y)) (R (R x)) = 0 := rankR0 (bil (H (H (T y))) (R (R x))) v235 v417
    have v460 : (k y) (R (R x)) = 0 := (bil y (R (R x))).mpr (Or.inr v459)
    have v461 : (g d) (R u) = 0 := Edit.zeroOffset v337 (atState g (R u)) v416 v410 v249
    have v462 : (g (T (H y))) (R (P x)) = 0 := Edit.left0 v160 (g (T (H y))) v387 obsdj1
    have v463 : (R (P x)) = 0 := Covers.only v209 (g (T (H y))) gN v462
    have v464 : (g d) (R (P x)) = 0 := zeroVec (R (P x)) (g d) v463
    have v465 : (g d) (R (M x)) = 0 := Edit.right0 v150 (g d) v461 v464
    have v466 : (g d) (R (J x)) = 0 := Covers.forward v208 (g d) v465
    have v467 : (g d) (R (R x)) = 0 := Edit.left0 v149 (g d) v461 v466
    have v468 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr v418)
    have v469 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr v419)
    have v470 : RowIncl (g (T (H (T y)))) (k y) := rowLine (R u) (Q u) (g (H (H (T y)))) (g (T (H (T y)))) (k y) v408 v249 v257 v410 v412 v468 v469 v237
    have v471 : (k y) (R (M (R x))) = 0 := RowIncl.forward v470 (R (M (R x))) rma1
    have v473 : ((g (H (H (T y)))).comp R) (P (R x)) = 0 := zeroVec (P (R x)) ((g (H (H (T y)))).comp R) c0dv
    have v474 : ((g (H (H (T y)))).comp R) (M (R x)) = 0 := Edit.right0 v21 ((g (H (H (T y)))).comp R) v472 v473
    have v475 : (g d) (R (M (R x))) = 0 := Edit.zeroOffset v337 (atState g (R (M (R x)))) v416 rma1 v474
    have v476 : Covers (R (R x)) (R (M (R x))) := vecLine (Z u) (k y) (g d) (R (R x)) (R (M (R x))) v427 v444 v458 v460 v467 v471 v475 v381
    have v477 : (k (T (H y))) (J (M (R x))) = 0 := (bil (T (H y)) (J (M (R x)))).mpr (Or.inl (quietT (H y)))
    have v478 : (k (T d)) (J (M (R x))) = 0 := (bil (T d) (J (M (R x)))).mpr (Or.inl (quietT d))
    have v479 : (atState k (J (M (R x)))) ≠ 0 := rowNonzero (atState k (J (M (R x)))) (H y) v423
    have v480 : RowIncl (atState k (J (M (R x)))) (atState g (R (R x))) := rowLine (T (H y)) (T d) (atState g u) (atState k (J (M (R x)))) (atState g (R (R x))) v382 v387 v394 v477 v478 v398 v399 v479
    have v482 : (g (T (H (H y)))) (R (R x)) = 0 := RowIncl.forward v480 (T (H (H y))) jma2
    have v483 : (g (T (H (H y)))) (R (M (R x))) = 0 := Covers.forward v476 (g (T (H (H y)))) v482
    have v484 : (g (T (H (H y)))) u = 0 := Edit.zeroOffset v406 (g (T (H (H y)))) v425 v483 jma1
    have v485 : (g (T (H (H y)))) (R (P (Q x))) ≠ 0 := Edit.left1 v69 (g (T (H (H y)))) v484 v392
    have v486 : (g (T (H d))) (R (P (Q x))) ≠ 0 := Edit.offset0 v405 (atState g (R (P (Q x)))) v200 v485
    have v487 : (g (T (H d))) (R n) ≠ 0 := Covers.back v403 (g (T (H d))) v486
    have v488 : (k (H (S y))) (R (R x)) = 0 := (bil (H (S y)) (R (R x))).mpr (Or.inr v459)
    have v489 : (k (T (H y))) (Z (M (R x))) = 0 := (bil (T (H y)) (Z (M (R x)))).mpr (Or.inl (quietT (H y)))
    have v490 : (k (T d)) (Z (M (R x))) = 0 := (bil (T d) (Z (M (R x)))).mpr (Or.inl (quietT d))
    have v491 : ((k (H y)).comp Z) (P (R x)) = 0 := zeroVec (P (R x)) ((k (H y)).comp Z) c0dv
    have v492 : ((k (H y)).comp Z) (M (R x)) ≠ 0 := Edit.rightHit v21 ((k (H y)).comp Z) (fun e => gN (rowA.mp e)) uz v491
    have v493 : (atState k (Z (M (R x)))) ≠ 0 := rowNonzero (atState k (Z (M (R x)))) (H y) v492
    have v494 : RowIncl (atState k (Z (M (R x)))) (atState g (R (R x))) := rowLine (T (H y)) (T d) (atState g u) (atState k (Z (M (R x)))) (atState g (R (R x))) v382 v387 v394 v489 v490 v398 v399 v493
    have v496 : (g (T (H (S y)))) (R (R x)) = 0 := RowIncl.forward v494 (T (H (S y))) zma2
    have v497 : RowIncl (g d) (g (T (H (S y)))) := rowLine (R (R x)) (Z u) (k (H y)) (g d) (g (T (H (S y)))) v381 v459 uz v467 v444 v496 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v458
    have v510 : (g (H (S y))) (P (R x)) = 0 := zeroVec (P (R x)) (g (H (S y))) c0dv
    have v511 : (g (H (S y))) (Z (R x)) = 0 := Edit.right0 v506 (g (H (S y))) v509 v510
    have v512 : (g d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState g (Z (R x))) v504 obs021 v511
    have v513 : (g d) (Z (J x)) = 0 := Edit.right0 v500 (g d) v444 v512
    have v514 : (g d) a₂ = 0 := Edit.zeroOffset v376 (g d) v498 v499 v513
    have v515 : (g (T (H (S y)))) a₂ = 0 := RowIncl.forward v497 a₂ v514
    have v518 : (f (T (H y))) (P (R x)) = 0 := zeroVec (P (R x)) (f (T (H y))) c0dv
    have v519 : (f (T (H y))) u ≠ 0 := Edit.offset0 v21 (f (T (H y))) v518 ma0
    have v520 : (f (T (H y))) (P (Q x)) ≠ 0 := Edit.leftHit v59 (f (T (H y))) (fun e => fN (rowB.mp e)) v519 mb0
    have v521 : (f (T (H y))) (P u₁) ≠ 0 := Edit.offset1 v50 (f (T (H y))) v520 v63
    have v522 : (P u₁) ≠ 0 := vecNonzero (P u₁) (f (T (H y))) v521
    have v523 : Covers (P u₁) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P u₁) n aa0 aa1 v152 v58 v55 fs gs v522
    have v539 : (f (H (S y))) (P (R x)) = 0 := zeroVec (P (R x)) (f (H (S y))) c0dv
    have v540 : (f (H (S y))) (Z (R x)) = 0 := Edit.right0 v506 (f (H (S y))) v538 v539
    have v541 : (f d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState f (Z (R x))) v504 zd0 v540
    have v542 : (f d) (Z (J x)) = 0 := Edit.right0 v500 (f d) v534 v541
    have v543 : (f d) a₂ = 0 := Edit.zeroOffset v376 (f d) v498 v525 v542
    have v544 : (f (T (S y))) a₂ = 0 := Edit.left0 v501 (atState f a₂) v543 v538
    have v546 : (f (T (S y))) (P (Q x)) = 0 := Edit.left0 v524 (f (T (S y))) v544 ze0
    have v547 : (f (T (S y))) (P (L' x)) = 0 := zeroVec (P (L' x)) (f (T (S y))) noL
    have v548 : (f (T (S y))) (P u₁) = 0 := Edit.zeroOffset v50 (f (T (S y))) qshift v546 v547
    have v549 : (f (T (S y))) n = 0 := Covers.forward v523 (f (T (S y))) v548
    have v551 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v517 v191 fs v185 v549 v550 v30
    have v553 : ((atState g (Q n)).comp T) (T (S y)) = 0 := Covers.forward v551 ((atState g (Q n)).comp T) (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)
    have v554 : ((atState g (Q n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState g (Q n)).comp T) v504 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v553
    have v555 : (g (T (H (S y)))) ≠ 0 := rowNonzero (g (T (H (S y)))) (Q n) v554
    have v556 : RowIncl (g (T (H (S y)))) (g d) := rowLine (R (R x)) a₂ (k (H (S y))) (g (T (H (S y)))) (g d) v381 v488 v379 v496 v515 v467 v514 v555
    have v558 : ((atState g (R n)).comp T) (T (S y)) = 0 := Covers.forward v551 ((atState g (R n)).comp T) (old ((g (T (T (T y)))).comp R) rpa1 rpb1)
    have v559 : ((atState g (R n)).comp T) (H (S y)) = 0 := Edit.right0 v501 ((atState g (R n)).comp T) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v558
    have v560 : (g d) (R n) = 0 := RowIncl.forward v556 (R n) v559
    have v561 : (k y) (R n) = 0 := RowIncl.forward v470 (R n) (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)
    have v562 : RowIncl (g d) (k y) := rowLine (R (R x)) (R n) (g (T (H d))) (g d) (k y) v381 v402 v487 v467 v560 v460 v561 v458
    have v563 : (k y) a₂ = 0 := RowIncl.forward v562 a₂ v514
    exact (v380 v563)
  have v2 : (Q x) ≠ 0 := vecNonzero (Q x) (g (T y)) b1
  have v184 : (f (T d)) n ≠ 0 := Edit.offset0 v32 (atState f n) fs fN
  have v566 : Covers (P (R x)) n := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) (P (R x)) n aa0 aa1 v152 pa0 pa1 fs gs c0dv
  have v572 : ((atState f n).comp T) ≠ 0 := rowNonzero ((atState f n).comp T) d v184
  have v578 : (f (T (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (S y))) noJ
  by_cases ctttv : T s = 0
  · have v568 : (f (T (T (T y)))) (R (R x)) = 0 := zeroVec (T (T (T y))) (atState f (R (R x))) ctttv
    have v569 : (f (T (T (T y)))) n = 0 := zeroVec (T (T (T y))) (atState f n) ctttv
    have v570 : (k (T (T y))) (Z x) = 0 := (bil (T (T y)) (Z x)).mpr (Or.inl (quietT (T y)))
    have v571 : (k (T y)) (Z x) = 0 := (bil (T y) (Z x)).mpr (Or.inl (quietT y))
    have v573 : RowIncl ((atState f n).comp T) (atState k (Z x)) := rowLine (T (T y)) (T y) ((atState f (R (R x))).comp T) ((atState f n).comp T) (atState k (Z x)) v30 v568 aa0 v569 fs v570 v571 v572
    have v575 : ((atState f n).comp T) (S y) ≠ 0 := RowIncl.back v573 (S y) gp2
    have v576 : (f (T (S y))) (P (R x)) ≠ 0 := Covers.back v566 (f (T (S y))) v575
    have v577 : (f (T (S y))) a₂ ≠ 0 := Edit.offset1 v506 (f (T (S y))) v576 zd0
    have v579 : (f (T (S y))) (Z (J x)) ≠ 0 := Edit.rightHit v376 (f (T (S y))) v498 v577 v578
    have v580 : (f (T (S y))) (Z u) ≠ 0 := Edit.offset0 v500 (f (T (S y))) zd0 v579
    have v581 : ((f (T (S y))).comp Z) ≠ 0 := rowNonzero ((f (T (S y))).comp Z) (J x) v579
    have v583 : Covers (Q x) (P x) := vecLine (R x) ((f (T (H y))).comp J) ((f (T (S y))).comp Z) (Q x) (P x) obs0j0 zd0 v581 obs1j0 ze0 obsdj0 obsd20 v2
    have v584 : (P x) = 0 := Covers.only v583 (g (T y)) b1 p1
    have v585 : ((f (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((f (H (S y))).comp Z) v584
    have v587 : ((f (H (S y))).comp Z) u = 0 := Edit.zeroOffset v127 ((f (H (S y))).comp Z) qshift v585 obsu20
    have v588 : (f d) (Z u) ≠ 0 := Edit.offset1 v501 (atState f (Z u)) v580 v587
    exact (v588 v534)
  have v24 : (f (T (T y))) ≠ 0 := rowNonzero (f (T (T y))) (R (R x)) aa0
  have v594 : Edit (H (T y)) (W' (T y)) e₁ (β (T y)) := wbaseR (T y)
  have v600 : Edit (T (T y)) (S (T y)) e₀ (β (T y)) := sstep (T y)
  have v618 : ((g (T (T y))).comp Q) ≠ 0 := rowNonzero ((g (T (T y))).comp Q) (Q x) bb1
  have v632 : Edit (R (P (R x))) (J (P (R x))) u (v₀ (P (R x))) := jstep (P (R x))
  have v634 : (g (T d)) (R (P (R x))) = 0 := Edit.zeroOffset v71 (atState g (R (P (R x)))) rt rpa1 v409
  have v635 : Covers (J (P (R x))) (J n) := Covers.map v566 J
  have v637 : (g (T d)) (J (P (R x))) ≠ 0 := Covers.back v635 (g (T d)) (fun e => gN (((moveRight w (atState g (J n)) rw' (old ((g (T (T (H y)))).comp J) jpa1 jpb1)).trans (axisB ((g (T (H (H y)))).comp J) jma1 jmb1)).mp e))
  have v638 : v₀ (P (R x)) ≠ 0 := Edit.scalar01 v632 (g (T d)) v634 v637
  have v639 : (g (T (H y))) (P (R x)) ≠ 0 := Covers.back v566 (g (T (H y))) gN
  have v640 : (g (T (H y))) u ≠ 0 := Edit.offset1 v21 (g (T (H y))) v639 ma1
  have v645 : RowIncl (atState k (M x)) (atState g (R (P (R x)))) := rowLine (T (T (T y))) (T d) (atState f (R n)) (atState k (M x)) (atState g (R (P (R x)))) ctttv (old ((f (T (T (T y)))).comp R) rpa0 rpb0) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) (quietT (T (T y))) (quietT d) rpa1 v634 v40
  have v646 : (g (T (H y))) (R (P (R x))) = 0 := RowIncl.forward v645 (T (H y)) (quietT (H y))
  have v647 : (g (T (H y))) (J (P (R x))) ≠ 0 := Edit.rightHit v632 (g (T (H y))) v638 v640 v646
  have v658 : Edit (P x) (Z x) a₂ (b₂ x) := zstep x
  have v666 : Edit (M x) (W x) a₂ (v₂ x) := wbase x
  have v667 : Edit (R (M x)) (R (W x)) (R a₂) (v₂ x) := Edit.map v666 R
  have v669 : (f (T (H y))) (P (R x)) ≠ 0 := Covers.back v566 (f (T (H y))) fN
  have v683 : (Q (W x)) ≠ 0 := vecNonzero (Q (W x)) (g (W' (T y))) obsw11
  have v722 : Edit (T (S y)) (S (S y)) e₀ (β (S y)) := sstep (S y)
  have v723 : (k (T (S y))) (Z (Z x)) = 0 := (bil (T (S y)) (Z (Z x))).mpr (Or.inl (quietT (S y)))
  have v725 : β (S y) ≠ 0 := Edit.scalar01 v722 (atState k (Z (Z x))) v723 obs222
  have v727 : Edit (S (S y)) (W' (S y)) d (r₂ (S y)) := wstep (S y)
  have v743 : Edit (H (S y)) (W' (S y)) e₁ (β (S y)) := wbaseR (S y)
  have v745 : Edit (T (H (S y))) (S (H (S y))) e₀ (β (H (S y))) := sstep (H (S y))
  have v746 : (k (T (H (S y)))) (Z (M (Z x))) = 0 := (bil (T (H (S y))) (Z (M (Z x)))).mpr (Or.inl (quietT (H (S y))))
  have v748 : β (H (S y)) ≠ 0 := Edit.scalar01 v745 (atState k (Z (M (Z x)))) v746 obs2u22
  have v749 : Edit (P (W x)) (M (W x)) u (v (W x)) := step (W x)
  have v772 : Edit (S (H y)) (W' (H y)) d (r₂ (H y)) := wstep (H y)
  have v793 : Edit (P (Z x)) (M (Z x)) u (v (Z x)) := step (Z x)
  have v798 : (g (T (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (T (S y))) noJ
  by_cases ctb : β t = 0
  · have v590 : (Z x) ≠ 0 := vecNonzero (Z x) (k (S y)) gp2
    have v595 : Covers (W' (T y)) (H (T y)) := Edit.eqBack v594 ctb
    have v596 : (k (W' (T y))) (M x) ≠ 0 := Covers.back v595 (atState k (M x)) v132
    have v597 : (k (H y)) (Q (W x)) = 0 := rankR0 (bil (W' (T y)) (Q (W x))) obsw12 v596
    have v598 : (k y) (Q (W x)) = 0 := (bil y (Q (W x))).mpr (Or.inr v597)
    have v599 : Covers (H (T y)) (W' (T y)) := Edit.eqForward v594 ctb
    have v601 : Covers (S (T y)) (T (T y)) := Edit.eqBack v600 ctb
    have v602 : (f (S (T y))) (R (R x)) ≠ 0 := Covers.back v601 (atState f (R (R x))) aa0
    have v603 : Covers (T (T y)) (S (T y)) := Edit.eqForward v600 ctb
    have v604 : (g (S (T y))) (R (R x)) = 0 := Covers.forward v603 (atState g (R (R x))) aa1
    have v605 : (g (S (T y))) (Q (Q x)) ≠ 0 := Covers.back v601 (atState g (Q (Q x))) bb1
    have v606 : (g (S (T y))) ≠ 0 := rowNonzero (g (S (T y))) (Q (Q x)) v605
    have v607 : (f (S (T y))) (P (R x)) = 0 := Covers.forward v603 (atState f (P (R x))) pa0
    have v608 : (g (S (T y))) (P (R x)) = 0 := Covers.forward v603 (atState g (P (R x))) pa1
    have v609 : (f (S (T y))) n = 0 := Covers.forward v603 (atState f n) fs
    have v610 : (f (S (T y))) (Q (Q x)) = 0 := Covers.forward v603 (atState f (Q (Q x))) bb0
    have v611 : RowIncl (f (T (T y))) (f (S (T y))) := rowLine n (Q (Q x)) (g (T (T y))) (f (T (T y))) (f (S (T y))) nn gs bb1 fs bb0 v609 v610 v24
    have v613 : (f (T (T y))) (R (Z x)) = 0 := Covers.forward v601 (atState f (R (Z x))) obs200
    have v615 : (g (T (T y))) (Q (Z x)) = 0 := Covers.forward v601 (atState g (Q (Z x))) obs211
    have v617 : (f (T (T y))) (P (Z x)) = 0 := Covers.forward v601 (atState f (P (Z x))) obs2d0
    have v619 : RowIncl ((g (T (T y))).comp Q) ((f (T (T y))).comp P) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) ((f (T (T y))).comp P) v590 v613 aa0 v615 qa1 v617 pa0 v618
    have v620 : ((f (T (T y))).comp P) = 0 := RowIncl.only v619 (Q x) bb1 pb0
    have v621 : ((f (T (T y))).comp P) x = 0 := zeroRow ((f (T (T y))).comp P) x v620
    have v622 : (f (S (T y))) (P x) = 0 := RowIncl.forward v611 (P x) v621
    have v623 : (g (S (T y))) n = 0 := Covers.forward v603 (atState g n) gs
    have v624 : RowIncl (g (T (T y))) (g (S (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (S (T y))) nn fs aa0 gs aa1 v623 v604 v152
    have v626 : (g (T (T y))) (P (Z x)) = 0 := Covers.forward v601 (atState g (P (Z x))) obs2d1
    have v627 : RowIncl ((g (T (T y))).comp Q) ((g (T (T y))).comp P) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) ((g (T (T y))).comp P) v590 v613 aa0 v615 qa1 v626 pa1 v618
    have v628 : ((g (T (T y))).comp P) = 0 := RowIncl.only v627 (Q x) bb1 pb1
    have v629 : ((g (T (T y))).comp P) x = 0 := zeroRow ((g (T (T y))).comp P) x v628
    have v630 : (g (S (T y))) (P x) = 0 := RowIncl.forward v624 (P x) v629
    have v631 : Covers (P (R x)) (P x) := vecLine (R (R x)) (f (S (T y))) (g (S (T y))) (P (R x)) (P x) v602 v604 v606 v607 v608 v622 v630 c0dv
    have v648 : (P x) = 0 := Covers.only v631 ((g (T (H y))).comp J) v647 obsdj1
    have v649 : ((g (H (T y))).comp R) (P x) = 0 := zeroVec (P x) ((g (H (T y))).comp R) v648
    have v650 : ((g (H (T y))).comp R) u = 0 := Edit.zeroOffset v127 ((g (H (T y))).comp R) qshift v649 rq1
    have v651 : (g (W' (T y))) (R u) = 0 := Covers.forward v599 (atState g (R u)) v650
    have v652 : (g (W' (T y))) (R (J x)) = 0 := Covers.forward v599 (atState g (R (J x))) rc1
    have v653 : (g (W' (T y))) (R (R x)) = 0 := Edit.left0 v149 (g (W' (T y))) v651 v652
    have v654 : ((k (H y)).comp R) (P x) = 0 := zeroVec (P x) ((k (H y)).comp R) v648
    have v655 : ((k (H y)).comp R) u = 0 := Edit.zeroOffset v127 ((k (H y)).comp R) qshift v654 v176
    have v656 : (k y) (R u) = 0 := (bil y (R u)).mpr (Or.inr v655)
    have v657 : (k y) (R (R x)) = 0 := Edit.left0 v149 (k y) v656 v181
    have v659 : (k (S y)) (P x) = 0 := zeroVec (P x) (k (S y)) v648
    have v660 : b₂ x ≠ 0 := Edit.scalar01 v658 (k (S y)) v659 gp2
    have v661 : ((f (T (T y))).comp R) a₂ = 0 := Edit.zeroOffset v658 ((f (T (T y))).comp R) v660 rp0 v613
    have v662 : ((g (T (T y))).comp Q) a₂ = 0 := Edit.zeroOffset v658 ((g (T (T y))).comp Q) v660 qp1 v615
    have v663 : a₂ ≠ 0 := vecNonzero a₂ (k (H (S y))) v379
    have v664 : Covers a₂ (Z x) := vecLine (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) a₂ (Z x) aa0 qa1 v618 v661 v662 v613 v615 v663
    have v665 : Covers (R a₂) (R (Z x)) := Covers.map v664 R
    have v668 : Edit (P (R x)) (P (J x)) (P u) (v₀ x) := Edit.map v143 P
    have v670 : (f (T (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (T (H y))) noJ
    have v671 : (f (T (H y))) (P u) ≠ 0 := Edit.offset1 v668 (f (T (H y))) v669 v670
    have v672 : ((f (T (H y))).comp P) (P x) = 0 := zeroVec (P x) ((f (T (H y))).comp P) v648
    have v673 : ((f (T (H y))).comp P) (M x) ≠ 0 := Edit.rightHit v127 ((f (T (H y))).comp P) qshift v671 v672
    have v676 : (k (H y)) (R (W x)) = 0 := rankR0 (bil (W' (T y)) (R (W x))) obsw02 v596
    have v677 : (k y) (R (W x)) = 0 := (bil y (R (W x))).mpr (Or.inr v676)
    have v681 : (k (H y)) (P (W x)) = 0 := rankR0 (bil (W' (T y)) (P (W x))) obswd2 v596
    have v682 : (k y) (P (W x)) = 0 := (bil y (P (W x))).mpr (Or.inr v681)
    have v684 : Covers (Q (W x)) (P (W x)) := vecLine (R (W x)) (f (W' (T y))) (k y) (Q (W x)) (P (W x)) obsw00 v677 v203 obsw10 v598 obswd0 v682 v683
    have v686 : (P (W x)) = 0 := Covers.only v684 (g (W' (T y))) obsw11 obswd1
    have v687 : (f (T (H y))) (P (W x)) = 0 := zeroVec (P (W x)) (f (T (H y))) v686
    have v688 : v₂ x ≠ 0 := Edit.scalar10 v666 ((f (T (H y))).comp P) v673 v687
    have v689 : (g (W' (T y))) (R (M x)) = 0 := Covers.forward v599 (atState g (R (M x))) rq1
    have v691 : (g (W' (T y))) (R a₂) = 0 := Edit.zeroOffset v667 (g (W' (T y))) v688 v689 obsw01
    have v692 : (g (W' (T y))) (R (Z x)) = 0 := Covers.forward v665 (g (W' (T y))) v691
    have v693 : (k y) (R a₂) = 0 := Edit.zeroOffset v667 (k y) v688 v177 v677
    have v694 : (k y) (R (Z x)) = 0 := Covers.forward v665 (k y) v693
    have v695 : Covers (R (R x)) (R (Z x)) := vecLine (Q (W x)) (g (W' (T y))) (k y) (R (R x)) (R (Z x)) obsw11 v598 v203 v653 v657 v692 v694 v381
    have v696 : (R (Z x)) = 0 := Covers.only v695 (f (S (T y))) v602 obs200
    have v697 : (f (T (H (T y)))) (R (Z x)) = 0 := zeroVec (R (Z x)) (f (T (H (T y)))) v696
    have v698 : Edit (P (W x)) (Z (W x)) a₂ (b₂ (W x)) := zstep (W x)
    have v699 : ((f (T (T y))).comp R) (P (W x)) = 0 := zeroVec (P (W x)) ((f (T (T y))).comp R) v686
    have v700 : ((f (T (T y))).comp R) (Z (W x)) = 0 := Edit.right0 v698 ((f (T (T y))).comp R) v661 v699
    have v701 : ((g (T (T y))).comp Q) (P (W x)) = 0 := zeroVec (P (W x)) ((g (T (T y))).comp Q) v686
    have v702 : ((g (T (T y))).comp Q) (Z (W x)) = 0 := Edit.right0 v698 ((g (T (T y))).comp Q) v662 v701
    have v704 : (Z (W x)) ≠ 0 := vecNonzero (Z (W x)) (k (W' (S y))) obsw22
    have v705 : Covers (Z (W x)) (Z x) := vecLine (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) (Z (W x)) (Z x) aa0 qa1 v618 v700 v702 v613 v615 v704
    have v706 : ((f (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((f (H (S y))).comp Z) v648
    have v707 : ((f (H (S y))).comp Z) u = 0 := Edit.zeroOffset v127 ((f (H (S y))).comp Z) qshift v706 obsu20
    have v708 : (f (T (S y))) (Z u) = 0 := Edit.left0 v501 (atState f (Z u)) v534 v707
    have v709 : (f (T (S y))) (Z (J x)) = 0 := Edit.right0 v500 (f (T (S y))) v708 zd0
    have v710 : (f (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (f (T (S y))) v498 v578 v709
    have v711 : (f (T (S y))) (P (W x)) = 0 := zeroVec (P (W x)) (f (T (S y))) v686
    have v712 : (f (T (S y))) (Z (W x)) = 0 := Edit.right0 v698 (f (T (S y))) v710 v711
    have v713 : (f (H (S y))) (P (W x)) = 0 := zeroVec (P (W x)) (f (H (S y))) v686
    have v714 : (f (H (S y))) (Z (W x)) = 0 := Edit.right0 v698 (f (H (S y))) v538 v713
    have v715 : (f d) (Z (W x)) = 0 := Edit.zeroOffset v501 (atState f (Z (W x))) v504 v712 v714
    have v716 : (f d) (Z x) = 0 := Covers.forward v705 (f d) v715
    have v717 : (f d) a₂ = 0 := Edit.zeroOffset v501 (atState f a₂) v504 v710 v538
    have v718 : (f (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (f (H (S y))) v707 obsj20
    have v719 : (f d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState f (Z (R x))) v504 zd0 v718
    have v720 : (f d) (P (R x)) = 0 := Edit.left0 v506 (f d) v717 v719
    have v721 : (f d) n = 0 := Covers.forward v566 (f d) v720
    have v726 : (f (T (S y))) (Z x) = 0 := Covers.forward v705 (f (T (S y))) v712
    have v728 : (k (W' (S y))) (R (J x)) = 0 := (bil (W' (S y)) (R (J x))).mpr (Or.inr v180)
    have v729 : (k (W' (S y))) (Q (J x)) = 0 := (bil (W' (S y)) (Q (J x))).mpr (Or.inr v146)
    have v730 : (k (H (T y))) ≠ 0 := rowNonzero (k (H (T y))) (M x) v132
    have v731 : RowIncl (k (H (T y))) (k (W' (S y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (H (T y))) (k (W' (S y))) v372 rc1 qc1 rc2 qc2 v728 v729 v730
    have v732 : (k (H (T y))) (Z (W x)) ≠ 0 := RowIncl.back v731 (Z (W x)) obsw22
    have v733 : (k (W' (T y))) (Z (W x)) ≠ 0 := Covers.back v595 (atState k (Z (W x))) v732
    have v734 : b₂ (W x) ≠ 0 := Edit.scalar01 v698 (k (W' (T y))) obswd2 v733
    have v735 : (f (W' (S y))) (P (W x)) = 0 := zeroVec (P (W x)) (f (W' (S y))) v686
    have v737 : (f (W' (S y))) a₂ = 0 := Edit.zeroOffset v698 (f (W' (S y))) v734 v735 obsw20
    have v738 : (f (W' (S y))) (P x) = 0 := zeroVec (P x) (f (W' (S y))) v648
    have v739 : (f (W' (S y))) (Z x) = 0 := Edit.right0 v658 (f (W' (S y))) v737 v738
    have v740 : (f (S (S y))) (Z x) = 0 := Edit.left0 v727 (atState f (Z x)) v716 v739
    have v741 : (f e₀) (Z x) = 0 := Edit.zeroOffset v722 (atState f (Z x)) v725 v726 v740
    have v742 : (f (T (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (T (S y))) v710 zd0
    have v744 : Edit (H (H (S y))) (W' (H (S y))) e₁ (β (H (S y))) := wbaseR (H (S y))
    have v750 : Edit (Z (P (W x))) (Z (M (W x))) (Z u) (v (W x)) := Edit.map v749 Z
    have v751 : Edit (Q (W x)) (L' (W x)) u₁ (v (W x)) := lstep (W x)
    have v752 : (k (W' (H y))) (R (J x)) = 0 := (bil (W' (H y)) (R (J x))).mpr (Or.inr v180)
    have v753 : (k (W' (H y))) (Q (J x)) = 0 := (bil (W' (H y)) (Q (J x))).mpr (Or.inr v146)
    have v754 : RowIncl (k (H (T y))) (k (W' (H y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (H (T y))) (k (W' (H y))) v372 rc1 qc1 rc2 qc2 v752 v753 v730
    have v756 : (k (H (T y))) (L' (W x)) ≠ 0 := RowIncl.back v754 (L' (W x)) obswl2
    have v757 : (k (W' (T y))) (L' (W x)) ≠ 0 := Covers.back v595 (atState k (L' (W x))) v756
    have v758 : v (W x) ≠ 0 := Edit.scalar01 v751 (k (W' (T y))) obsw12 v757
    have v759 : (Z (P (W x))) = 0 := zeroImage Z (P (W x)) v686
    have v760 : (f (W' (H (S y)))) (Z (P (W x))) = 0 := zeroVec (Z (P (W x))) (f (W' (H (S y)))) v759
    have v762 : (f (W' (H (S y)))) (Z u) = 0 := Edit.zeroOffset v750 (f (W' (H (S y)))) v758 v760 obswu20
    have v763 : (f e₁) (Z u) = 0 := Edit.zeroOffset v744 (atState f (Z u)) v748 v533 v762
    have v764 : (f (W' (S y))) (Z u) = 0 := Edit.right0 v743 (atState f (Z u)) v763 v707
    have v765 : (f (W' (S y))) (P (J x)) = 0 := zeroVec (P (J x)) (f (W' (S y))) noJ
    have v766 : (f (W' (S y))) (Z (J x)) = 0 := Edit.right0 v376 (f (W' (S y))) v737 v765
    have v767 : (f (W' (S y))) (Z (R x)) = 0 := Edit.left0 v500 (f (W' (S y))) v764 v766
    have v768 : (f (W' (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (W' (S y))) v737 v767
    have v769 : (f (S (S y))) (P (R x)) = 0 := Edit.left0 v727 (atState f (P (R x))) v720 v768
    have v770 : (f e₀) (P (R x)) = 0 := Edit.zeroOffset v722 (atState f (P (R x))) v725 v742 v769
    have v771 : (f e₀) n = 0 := Covers.forward v566 (f e₀) v770
    have v773 : Edit (R (Z x)) (J (Z x)) u (v₀ (Z x)) := jstep (Z x)
    have v774 : (k (S (H y))) (R (M x)) = 0 := (bil (S (H y)) (R (M x))).mpr (Or.inr v176)
    have v775 : (k (S (H y))) (R (W x)) = 0 := (bil (S (H y)) (R (W x))).mpr (Or.inr v676)
    have v776 : (k (S (H y))) (R a₂) = 0 := Edit.zeroOffset v667 (k (S (H y))) v688 v774 v775
    have v777 : (k (S (H y))) (R (Z x)) = 0 := Covers.forward v665 (k (S (H y))) v776
    have v779 : v₀ (Z x) ≠ 0 := Edit.scalar01 v773 (k (S (H y))) v777 obs2j2
    have v780 : (f (S (H y))) (R (Z x)) = 0 := zeroVec (R (Z x)) (f (S (H y))) v696
    have v782 : (f (S (H y))) u = 0 := Edit.zeroOffset v773 (f (S (H y))) v779 v780 obs2j0
    have v783 : (f (W' (H y))) (P (W x)) = 0 := zeroVec (P (W x)) (f (W' (H y))) v686
    have v785 : (f (W' (H y))) u ≠ 0 := Edit.offset0 v749 (f (W' (H y))) v783 obswu0
    have v786 : (f d) u ≠ 0 := Edit.offset0 v772 (atState f u) v782 v785
    have v787 : (f d) ≠ 0 := rowNonzero (f d) u v786
    have v788 : RowIncl (f d) (f e₀) := rowLine (Z x) n ((f (T (H (T y)))).comp R) (f d) (f e₀) v590 v697 (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e)) v716 v721 v741 v771 v787
    have v789 : Edit (T (H y)) (S (H y)) e₀ (β (H y)) := sstep (H y)
    have v790 : Covers (Z x) a₂ := vecLine (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) (Z x) a₂ aa0 qa1 v618 v613 v615 v661 v662 v590
    have v791 : ((f (T (H y))).comp P) a₂ ≠ 0 := Edit.offset1 v666 ((f (T (H y))).comp P) v673 v687
    have v792 : ((f (T (H y))).comp P) (Z x) ≠ 0 := Covers.back v790 ((f (T (H y))).comp P) v791
    have v795 : (f (S (H y))) (P (Z x)) = 0 := Edit.left0 v793 (f (S (H y))) v782 obs2u0
    have v796 : (f e₀) (P (Z x)) ≠ 0 := Edit.offset1 v789 (atState f (P (Z x))) v792 v795
    have v797 : (f d) (P (Z x)) ≠ 0 := RowIncl.back v788 (P (Z x)) v796
    have v799 : ((g (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((g (H (S y))).comp Z) v648
    have v801 : ((g (H (S y))).comp Z) u = 0 := Edit.zeroOffset v127 ((g (H (S y))).comp Z) qshift v799 obsu21
    have v802 : (g (T (S y))) (Z u) = 0 := Edit.left0 v501 (atState g (Z u)) v444 v801
    have v803 : (g (T (S y))) (Z (J x)) = 0 := Edit.right0 v500 (g (T (S y))) v802 obs021
    have v804 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (g (T (S y))) v498 v798 v803
    have v805 : (g (T (S y))) (P (W x)) = 0 := zeroVec (P (W x)) (g (T (S y))) v686
    have v806 : (g (T (S y))) (Z (W x)) = 0 := Edit.right0 v698 (g (T (S y))) v804 v805
    have v807 : (g (H (S y))) (P (W x)) = 0 := zeroVec (P (W x)) (g (H (S y))) v686
    have v808 : (g (H (S y))) (Z (W x)) = 0 := Edit.right0 v698 (g (H (S y))) v509 v807
    have v809 : (g d) (Z (W x)) = 0 := Edit.zeroOffset v501 (atState g (Z (W x))) v504 v806 v808
    have v810 : (g d) (Z x) = 0 := Covers.forward v705 (g d) v809
    have v811 : (g d) a₂ = 0 := Edit.zeroOffset v501 (atState g a₂) v504 v804 v509
    have v812 : (g (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (g (H (S y))) v801 obsj21
    have v813 : (g d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState g (Z (R x))) v504 obs021 v812
    have v814 : (g d) (P (R x)) = 0 := Edit.left0 v506 (g d) v811 v813
    have v815 : (g d) n = 0 := Covers.forward v566 (g d) v814
    have v816 : (g (S (H y))) (R (Z x)) = 0 := zeroVec (R (Z x)) (g (S (H y))) v696
    have v818 : (g (S (H y))) u = 0 := Edit.zeroOffset v773 (g (S (H y))) v779 v816 obs2j1
    have v819 : (g (W' (H y))) (P (W x)) = 0 := zeroVec (P (W x)) (g (W' (H y))) v686
    have v821 : (g (W' (H y))) u ≠ 0 := Edit.offset0 v749 (g (W' (H y))) v819 obswu1
    have v822 : (g d) u ≠ 0 := Edit.offset0 v772 (atState g u) v818 v821
    have v823 : (g d) ≠ 0 := rowNonzero (g d) u v822
    have v824 : RowIncl (g d) (f d) := rowLine (Z x) n ((f (T (H (T y)))).comp R) (g d) (f d) v590 v697 (fun e => fN ((axisR ((f (T (H (T y)))).comp R) rma0 rmb0).mp e)) v810 v815 v716 v721 v823
    have v826 : (g (T (T y))) (R (Z x)) = 0 := Covers.forward v601 (atState g (R (Z x))) obs201
    have v827 : RowIncl ((g (T (T y))).comp Q) ((g (T (T y))).comp R) := rowLine (Z x) (R x) ((f (T (T y))).comp R) ((g (T (T y))).comp Q) ((g (T (T y))).comp R) v590 v613 aa0 v615 qa1 v826 aa1 v618
    have v828 : ((g (T (T y))).comp R) = 0 := RowIncl.only v827 (Q x) bb1 rb1
    have v829 : ((g (T (T y))).comp R) u = 0 := zeroRow ((g (T (T y))).comp R) u v828
    have v830 : (g d) (R u) = 0 := Edit.zeroOffset v70 (atState g (R u)) rt v829 v650
    have v831 : ((g (T (T y))).comp R) (J x) = 0 := zeroRow ((g (T (T y))).comp R) (J x) v828
    have v832 : (g d) (R (J x)) = 0 := Edit.zeroOffset v70 (atState g (R (J x))) rt v831 rc1
    have v833 : (g d) (R (R x)) = 0 := Edit.left0 v149 (g d) v830 v832
    have v834 : (f d) (R (R x)) = 0 := RowIncl.forward v824 (R (R x)) v833
    have v835 : RowIncl (g (S (T y))) (f d) := rowLine n (R (R x)) (f (T (T y))) (g (S (T y))) (f d) nn fs aa0 v623 v604 v721 v834 v606
    have v836 : (f d) (P (Z x)) = 0 := RowIncl.forward v835 (P (Z x)) obs2d1
    exact (v797 v836)
  have v10 : Edit (Q (Q x)) (L' (Q x)) u₁ (v (Q x)) := lstep (Q x)
  have v133 : (k (H y)) (Q (M x)) = 0 := rankR0 (bil (H (T y)) (Q (M x))) obsu12 v132
  have v263 : (R x) ≠ 0 := vecNonzero (R x) (f (T y)) a0
  have v853 : (T y) ≠ 0 := vecNonzero (T y) (atState f (R x)) a0
  have v855 : Edit (T (W' y)) (S (W' y)) e₀ (β (W' y)) := sstep (W' y)
  have v858 : (k (S (W' y))) (R (J x)) = 0 := (bil (S (W' y)) (R (J x))).mpr (Or.inr v180)
  have v859 : (k (S (W' y))) (Q (J x)) = 0 := (bil (S (W' y)) (Q (J x))).mpr (Or.inr v146)
  have v861 : (k (S (W' y))) ≠ 0 := rowNonzero (k (S (W' y))) (W (Z x)) obs2w2
  have v865 : Edit (T y) (S y) e₀ (β y) := sstep y
  have v866 : Edit (T (T y)) (T (S y)) (T e₀) (β y) := Edit.map v865 T
  have v872 : (Z u) ≠ 0 := vecNonzero (Z u) (k (H y)) uz
  have v877 : RowIncl (atState k (M x)) (atState g (R n)) := rowLine (T (T (T y))) (T d) (atState f (R n)) (atState k (M x)) (atState g (R n)) ctttv (old ((f (T (T (T y)))).comp R) rpa0 rpb0) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) (quietT (T (T y))) (quietT d) (old ((g (T (T (T y)))).comp R) rpa1 rpb1) ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v40
  have v922 : RowIncl (atState k (M x)) (atState f (Q n)) := rowLine (T (T (T y))) (T d) (atState f (R n)) (atState k (M x)) (atState f (Q n)) ctttv (old ((f (T (T (T y)))).comp R) rpa0 rpb0) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) (quietT (T (T y))) (quietT d) (old ((f (T (T (T y)))).comp Q) qpa0 qpb0) ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v40
  have v945 : (g (T (T y))) (R n) = 0 := RowIncl.forward v877 (T (T y)) (quietT (T y))
  have v950 : (f (T d)) (P (R x)) ≠ 0 := Covers.back v566 (f (T d)) v184
  have v951 : (atState f (P (R x))) ≠ 0 := rowNonzero (atState f (P (R x))) (T d) v950
  have v971 : (atState f n) ≠ 0 := rowNonzero (atState f n) (T (H y)) fN
  have v975 : Edit (T (H (W' y))) (S (H (W' y))) e₀ (β (H (W' y))) := sstep (H (W' y))
  have v976 : Edit (Q (Z x)) (L' (Z x)) u₁ (v (Z x)) := lstep (Z x)
  have v979 : (k (T (W' y))) (L' (Z x)) = 0 := (bil (T (W' y)) (L' (Z x))).mpr (Or.inl (quietT (W' y)))
  have v980 : (k (S (H y))) (R (J x)) = 0 := (bil (S (H y)) (R (J x))).mpr (Or.inr v180)
  have v981 : (k (S (H y))) (Q (J x)) = 0 := (bil (S (H y)) (Q (J x))).mpr (Or.inr v146)
  have v982 : RowIncl (k (S (W' y))) (k (S (H y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k (S (H y))) v372 rc1 qc1 v858 v859 v980 v981 v861
  have v984 : (k (S (W' y))) (L' (Z x)) ≠ 0 := RowIncl.back v982 (L' (Z x)) obs2l2
  have v985 : (k e₀) (L' (Z x)) ≠ 0 := Edit.offset0 v855 (atState k (L' (Z x))) v979 v984
  have v986 : (k (T (T y))) (L' (Z x)) = 0 := (bil (T (T y)) (L' (Z x))).mpr (Or.inl (quietT (T y)))
  have v987 : (k (S (T y))) (L' (Z x)) ≠ 0 := Edit.rightHit v600 (atState k (L' (Z x))) ctb v985 v986
  have v988 : v (Z x) ≠ 0 := Edit.scalar01 v976 (k (S (T y))) obs212 v987
  have v990 : ((g (T (H (W' y)))).comp W) (P (R x)) ≠ 0 := Covers.back v566 ((g (T (H (W' y)))).comp W) (fun e => gN ((axisB ((g (T (H (W' y)))).comp W) wma1 wmb1).mp e))
  have v991 : ((g (T (H (W' y)))).comp W) u ≠ 0 := Edit.offset1 v21 ((g (T (H (W' y)))).comp W) v990 wma1
  have v994 : (k (S (W' y))) (M x) ≠ 0 := rankL1 (bil (S (W' y)) (W (Z x))) obs2w2
  have v995 : (k e₀) (M x) ≠ 0 := Edit.offset0 v855 (atState k (M x)) (quietT (W' y)) v994
  have v996 : (k (S (T y))) (M x) ≠ 0 := Edit.rightHit v600 (atState k (M x)) ctb v995 (quietT (T y))
  have v997 : (k (H y)) (R (Z x)) = 0 := rankR0 (bil (S (T y)) (R (Z x))) obs202 v996
  have v1001 : (k (H y)) (Q (Z x)) = 0 := rankR0 (bil (S (T y)) (Q (Z x))) obs212 v996
  have v1005 : Edit (S (T y)) (W' (T y)) d (r₂ (T y)) := wstep (T y)
  have v1006 : Edit (P (Z x)) (Z (Z x)) a₂ (b₂ (Z x)) := zstep (Z x)
  have v1033 : (k (H y)) (P (Z x)) = 0 := rankR0 (bil (S (T y)) (P (Z x))) obs2d2 v996
  have v1048 : (k (T (W' y))) (Z (Z x)) = 0 := (bil (T (W' y)) (Z (Z x))).mpr (Or.inl (quietT (W' y)))
  have v1049 : (k (S (S y))) (R (J x)) = 0 := (bil (S (S y)) (R (J x))).mpr (Or.inr v180)
  have v1050 : (k (S (S y))) (Q (J x)) = 0 := (bil (S (S y)) (Q (J x))).mpr (Or.inr v146)
  have v1051 : RowIncl (k (S (W' y))) (k (S (S y))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k (S (S y))) v372 rc1 qc1 v858 v859 v1049 v1050 v861
  have v1052 : (k (S (W' y))) (Z (Z x)) ≠ 0 := RowIncl.back v1051 (Z (Z x)) obs222
  have v1053 : (k e₀) (Z (Z x)) ≠ 0 := Edit.offset0 v855 (atState k (Z (Z x))) v1048 v1052
  have v1054 : (k (T (T y))) (Z (Z x)) = 0 := (bil (T (T y)) (Z (Z x))).mpr (Or.inl (quietT (T y)))
  have v1055 : (k (S (T y))) (Z (Z x)) ≠ 0 := Edit.rightHit v600 (atState k (Z (Z x))) ctb v1053 v1054
  have v1056 : b₂ (Z x) ≠ 0 := Edit.scalar01 v1006 (k (S (T y))) obs2d2 v1055
  have v1063 : (f (T (T y))) (Q n) = 0 := RowIncl.forward v922 (T (T y)) (quietT (T y))
  by_cases cdv : P x = 0
  · have v45 : (f (T y)) ≠ 0 := rowNonzero (f (T y)) (R x) a0
    have v129 : ((k (H y)).comp Q) (P x) = 0 := zeroVec (P x) ((k (H y)).comp Q) cdv
    have v134 : ((k (H y)).comp Q) u = 0 := Edit.zeroOffset v127 ((k (H y)).comp Q) qshift v129 v133
    have v135 : (k y) (Q u) = 0 := (bil y (Q u)).mpr (Or.inr v134)
    have v137 : Edit (Q (R x)) (L' (R x)) u₁ (v (R x)) := lstep (R x)
    have v144 : Edit (Q (R x)) (Q (J x)) (Q u) (v₀ x) := Edit.map v143 Q
    have v148 : (k y) (Q (R x)) = 0 := Edit.left0 v144 (k y) v135 v147
    have v838 : ((f (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((f (H (S y))).comp Z) cdv
    have v839 : ((f (H (S y))).comp Z) u = 0 := Edit.zeroOffset v127 ((f (H (S y))).comp Z) qshift v838 obsu20
    have v840 : (f (T (S y))) (Z u) = 0 := Edit.left0 v501 (atState f (Z u)) v534 v839
    have v841 : (f (T (S y))) (Z (J x)) = 0 := Edit.right0 v500 (f (T (S y))) v840 zd0
    have v842 : (f (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (f (T (S y))) v498 v578 v841
    have v843 : (f d) a₂ = 0 := Edit.zeroOffset v501 (atState f a₂) v504 v842 v538
    have v844 : (f (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (f (H (S y))) v839 obsj20
    have v845 : (f d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState f (Z (R x))) v504 zd0 v844
    have v846 : (f d) (P (R x)) = 0 := Edit.left0 v506 (f d) v843 v845
    have v847 : (f (H (T y))) (P (R x)) = 0 := Edit.right0 v70 (atState f (P (R x))) v846 pa0
    have v848 : (f (H (T y))) n = 0 := Covers.forward v566 (f (H (T y))) v847
    have v849 : (f (H (H y))) (P (R x)) ≠ 0 := Edit.right1 v78 (atState f (P (R x))) v846 v669
    have v850 : (f (H (H y))) n ≠ 0 := Covers.back v264 (f (H (H y))) v849
    have v851 : (f (H d)) n ≠ 0 := Edit.offset0 v404 (atState f n) v848 v850
    have v852 : (f (H (T y))) ≠ 0 := rowNonzero (f (H (T y))) (R (J x)) rc0
    have v854 : (k (T y)) x = 0 := (bil (T y) x).mpr (Or.inl (quietT y))
    have v857 : (k (T (W' y))) x = 0 := (bil (T (W' y)) x).mpr (Or.inl (quietT (W' y)))
    have v862 : RowIncl (k (S (W' y))) (k y) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k y) v372 rc1 qc1 v858 v859 v181 v147 v861
    have v863 : (k (S (W' y))) x ≠ 0 := RowIncl.back v862 x obs2
    have v864 : (k e₀) x ≠ 0 := Edit.offset0 v855 (atState k x) v857 v863
    have v868 : (f (T (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (T (S y))) v842 zd0
    have v869 : (f (T e₀)) (P (R x)) = 0 := Edit.zeroOffset v866 (atState f (P (R x))) by' pa0 v868
    have v870 : (f (T e₀)) n = 0 := Covers.forward v566 (f (T e₀)) v869
    have v871 : (Z (J x)) ≠ 0 := vecNonzero (Z (J x)) (k (H (S y))) obsj22
    have v873 : (f (T (S y))) n = 0 := Covers.forward v566 (f (T (S y))) v868
    have v874 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v517 v191 fs v185 v873 v550 v30
    have v875 : ((atState f (R n)).comp T) (T (S y)) = 0 := Covers.forward v874 ((atState f (R n)).comp T) (old ((f (T (T (T y)))).comp R) rpa0 rpb0)
    have v876 : ((atState f (R n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState f (R n)).comp T) v504 (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) v875
    have v878 : (g (T (H (S y)))) (R n) = 0 := RowIncl.forward v877 (T (H (S y))) (quietT (H (S y)))
    have v879 : ((atState g (Q n)).comp T) (T (S y)) = 0 := Covers.forward v874 ((atState g (Q n)).comp T) (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)
    have v880 : ((atState g (Q n)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState g (Q n)).comp T) v504 (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e)) v879
    have v881 : (g (T (H (S y)))) ≠ 0 := rowNonzero (g (T (H (S y)))) (Q n) v880
    have v882 : ((f (T (H (S y)))).comp Z) (P x) = 0 := zeroVec (P x) ((f (T (H (S y)))).comp Z) cdv
    have v883 : ((f (T (H (S y)))).comp Z) (M x) = 0 := Edit.right0 v127 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v882
    have v884 : ((g (T (H (S y)))).comp Z) (P x) = 0 := zeroVec (P x) ((g (T (H (S y)))).comp Z) cdv
    have v885 : ((g (T (H (S y)))).comp Z) (M x) = 0 := Edit.right0 v127 ((g (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v884
    have v887 : (Z (M x)) ≠ 0 := vecNonzero (Z (M x)) (k (H (S y))) obsu22
    have v888 : Covers (Z (M x)) (Z u) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z (M x)) (Z u) v876 v878 v881 v883 v885 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v887
    have v889 : Edit (Z (M x)) (Z (W x)) (Z a₂) (v₂ x) := Edit.map v666 Z
    have v890 : ((f (H (T y))).comp Q) (P x) = 0 := zeroVec (P x) ((f (H (T y))).comp Q) cdv
    have v892 : ((f (H (T y))).comp Q) u = 0 := Edit.zeroOffset v127 ((f (H (T y))).comp Q) qshift v890 obsu10
    have v894 : (f (H (T y))) (Q (R x)) = 0 := Edit.left0 v144 (f (H (T y))) v892 qc0
    have v895 : (Q u) ≠ 0 := vecNonzero (Q u) (g (H (H (T y)))) v257
    have v896 : Covers (Q u) (Q (R x)) := vecLine (R (J x)) (f (H (T y))) (k y) (Q u) (Q (R x)) rc0 v181 v203 v892 v135 v894 v148 v895
    have v897 : ((g (H (S y))).comp Z) (P x) = 0 := zeroVec (P x) ((g (H (S y))).comp Z) cdv
    have v898 : ((g (H (S y))).comp Z) u = 0 := Edit.zeroOffset v127 ((g (H (S y))).comp Z) qshift v897 obsu21
    have v899 : (g (T (S y))) (Z u) = 0 := Edit.left0 v501 (atState g (Z u)) v444 v898
    have v900 : (g (T (S y))) (Z (J x)) = 0 := Edit.right0 v500 (g (T (S y))) v899 obs021
    have v901 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (g (T (S y))) v498 v798 v900
    have v902 : (g d) a₂ = 0 := Edit.zeroOffset v501 (atState g a₂) v504 v901 v509
    have v903 : (g (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (g (H (S y))) v898 obsj21
    have v904 : (g d) (Z (R x)) = 0 := Edit.zeroOffset v501 (atState g (Z (R x))) v504 obs021 v903
    have v905 : (g d) (P (R x)) = 0 := Edit.left0 v506 (g d) v902 v904
    have v906 : (g (H (T y))) (P (R x)) = 0 := Edit.right0 v70 (atState g (P (R x))) v905 pa1
    have v907 : (g (H (T y))) n = 0 := Covers.forward v566 (g (H (T y))) v906
    have v908 : ((g (H (T y))).comp R) (P x) = 0 := zeroVec (P x) ((g (H (T y))).comp R) cdv
    have v909 : ((g (H (T y))).comp R) u = 0 := Edit.zeroOffset v127 ((g (H (T y))).comp R) qshift v908 rq1
    have v910 : (g (H (T y))) (R (R x)) = 0 := Edit.left0 v149 (g (H (T y))) v909 rc1
    have v911 : RowIncl (g (T (T y))) (g (H (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g (H (T y))) nn fs aa0 gs aa1 v907 v910 v152
    have v912 : ((g (H (T y))).comp Q) (P x) = 0 := zeroVec (P x) ((g (H (T y))).comp Q) cdv
    have v914 : ((g (H (T y))).comp Q) u ≠ 0 := Edit.offset0 v127 ((g (H (T y))).comp Q) v912 zq1
    have v915 : (g (T (T y))) (Q u) ≠ 0 := RowIncl.back v911 (Q u) v914
    have v916 : (Q (R x)) = 0 := Covers.only v896 (g (T (T y))) v915 qa1
    have v917 : (g (T (H (T y)))) (Q (R x)) = 0 := zeroVec (Q (R x)) (g (T (H (T y)))) v916
    have v919 : (f (T (H y))) (Q (R x)) = 0 := zeroVec (Q (R x)) (f (T (H y))) v916
    have v923 : (f (T (H y))) (Q n) = 0 := RowIncl.forward v922 (T (H y)) (quietT (H y))
    have v924 : (g (T (S y))) (R n) = 0 := RowIncl.forward v877 (T (S y)) (quietT (S y))
    have v925 : RowIncl (g (T (H (S y)))) (g (T (S y))) := rowLine (Z u) (R n) (f (T (H (S y)))) (g (T (H (S y)))) (g (T (S y))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v876 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v878 v899 v924 v881
    have v927 : (g (T (S y))) (Z n) = 0 := RowIncl.forward v925 (Z n) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1)
    have v928 : (f (T (H y))) u₁ ≠ 0 := Edit.offset0 v137 (f (T (H y))) v919 la0
    have v929 : (f (T (H y))) (Q (Q x)) ≠ 0 := Edit.leftHit v10 (f (T (H y))) (fun e => fN (rowB.mp e)) v928 obs1l0
    have v930 : ((f (T (H y))).comp Q) ≠ 0 := rowNonzero ((f (T (H y))).comp Q) (Q x) v929
    have v931 : RowIncl ((f (T (H y))).comp Q) ((g (T (S y))).comp Z) := rowLine (R x) n ((g (T (H (T y)))).comp Q) ((f (T (H y))).comp Q) ((g (T (S y))).comp Z) v263 v917 (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) v919 v923 obs021 v927 v930
    have v933 : ((g (T (S y))).comp Z) = 0 := RowIncl.only v931 (Q x) v929 ze1
    have v934 : ((g (T (S y))).comp Z) a₂ = 0 := zeroRow ((g (T (S y))).comp Z) a₂ v933
    have v935 : Edit (Z (P x)) (Z (Z x)) (Z a₂) (b₂ x) := Edit.map v658 Z
    have v936 : (k (S y)) (P x) = 0 := zeroVec (P x) (k (S y)) cdv
    have v937 : b₂ x ≠ 0 := Edit.scalar01 v658 (k (S y)) v936 gp2
    have v938 : (Z (P x)) = 0 := zeroImage Z (P x) cdv
    have v939 : (g (S (S y))) (Z (P x)) = 0 := zeroVec (Z (P x)) (g (S (S y))) v938
    have v941 : (g (S (S y))) (Z a₂) = 0 := Edit.zeroOffset v935 (g (S (S y))) v937 v939 obs221
    have v942 : (g e₀) (Z a₂) = 0 := Edit.zeroOffset v722 (atState g (Z a₂)) v725 v934 v941
    have v943 : ((g (T (S y))).comp Z) (W x) = 0 := zeroRow ((g (T (S y))).comp Z) (W x) v933
    have v944 : ((g (H (S y))).comp Z) (R x) = 0 := Edit.left0 v143 ((g (H (S y))).comp Z) v898 obsj21
    have v946 : (g d) n = 0 := Covers.forward v566 (g d) v905
    have v947 : (g d) (R (R x)) = 0 := Edit.zeroOffset v70 (atState g (R (R x))) rt aa1 v910
    have v948 : RowIncl (g (T (T y))) (g d) := rowLine n (R (R x)) (f (T (T y))) (g (T (T y))) (g d) nn fs aa0 gs aa1 v946 v947 v152
    have v949 : (g d) (R n) = 0 := RowIncl.forward v948 (R n) v945
    have v952 : RowIncl (atState f (P (R x))) (atState g (R n)) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R n)) v30 (quietT (T y)) act pa0 v846 v945 v949 v951
    have v953 : (f (H (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (H (S y))) v538 v844
    have v954 : (g (H (S y))) (R n) = 0 := RowIncl.forward v952 (H (S y)) v953
    have v955 : RowIncl (g (T (H (S y)))) (g (H (S y))) := rowLine (Z u) (R n) (f (T (H (S y)))) (g (T (H (S y)))) (g (H (S y))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v876 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v878 v898 v954 v881
    have v956 : (g (H (S y))) (Z n) = 0 := RowIncl.forward v955 (Z n) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1)
    have v957 : RowIncl ((f (T (H y))).comp Q) ((g (H (S y))).comp Z) := rowLine (R x) n ((g (T (H (T y)))).comp Q) ((f (T (H y))).comp Q) ((g (H (S y))).comp Z) v263 v917 (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) v919 v923 v944 v956 v930
    have v958 : (g d) (P (Q x)) = 0 := RowIncl.forward v948 (P (Q x)) pb1
    have v959 : RowIncl (atState f (P (R x))) (atState g (P (Q x))) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (P (Q x))) v30 (quietT (T y)) act pa0 v846 pb1 v958 v951
    have v960 : (g (H (S y))) (P (Q x)) = 0 := RowIncl.forward v959 (H (S y)) v953
    have v961 : (g (H (S y))) (Z (Q x)) = 0 := Edit.right0 v524 (g (H (S y))) v509 v960
    have v962 : ((g (H (S y))).comp Z) = 0 := RowIncl.only v957 (Q x) v929 v961
    have v963 : ((g (H (S y))).comp Z) (W x) = 0 := zeroRow ((g (H (S y))).comp Z) (W x) v962
    have v964 : (g d) (Z (W x)) = 0 := Edit.zeroOffset v501 (atState g (Z (W x))) v504 v943 v963
    have v966 : (g (S (S y))) (Z (W x)) = 0 := Edit.left0 v727 (atState g (Z (W x))) v964 obsw21
    have v967 : (g e₀) (Z (W x)) = 0 := Edit.zeroOffset v722 (atState g (Z (W x))) v725 v943 v966
    have v968 : (g e₀) (Z (M x)) = 0 := Edit.left0 v889 (g e₀) v942 v967
    have v969 : (g e₀) (Z u) = 0 := Covers.forward v888 (g e₀) v968
    have v970 : (f d) n = 0 := Covers.forward v566 (f d) v846
    have v972 : RowIncl (atState f n) (atState g (R n)) := rowLine (T (T y)) d (atState k (M x)) (atState f n) (atState g (R n)) v30 (quietT (T y)) act fs v970 v945 v949 v971
    have v973 : (atState g (R n)) = 0 := RowIncl.only v972 (T d) v184 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1))
    have v974 : (g e₀) (R n) = 0 := zeroRow (atState g (R n)) e₀ v973
    have v992 : ((k (H y)).comp R) (P x) = 0 := zeroVec (P x) ((k (H y)).comp R) cdv
    have v998 : ((k (H y)).comp R) a₂ = 0 := Edit.zeroOffset v658 ((k (H y)).comp R) v937 v992 v997
    have v999 : ((k (H y)).comp R) (W x) = 0 := Edit.right0 v666 ((k (H y)).comp R) v998 v176
    have v1000 : (k y) (R (W x)) = 0 := (bil y (R (W x))).mpr (Or.inr v999)
    have v1002 : ((k (H y)).comp Q) a₂ = 0 := Edit.zeroOffset v658 ((k (H y)).comp Q) v937 v129 v1001
    have v1003 : ((k (H y)).comp Q) (W x) = 0 := Edit.right0 v666 ((k (H y)).comp Q) v1002 v133
    have v1004 : (k y) (Q (W x)) = 0 := (bil y (Q (W x))).mpr (Or.inr v1003)
    have v1007 : (f (T (H (S y)))) (Q n) = 0 := RowIncl.forward v922 (T (H (S y))) (quietT (H (S y)))
    have v1008 : (f (T (S y))) (Q n) = 0 := RowIncl.forward v922 (T (S y)) (quietT (S y))
    have v1009 : (f (T (H (S y)))) ≠ 0 := rowNonzero (f (T (H (S y)))) (R n) v876
    have v1010 : RowIncl (f (T (H (S y)))) (f (T (S y))) := rowLine (Z u) (Q n) (g (T (H (S y)))) (f (T (H (S y)))) (f (T (S y))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v880 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1007 v840 v1008 v1009
    have v1012 : (f (T (S y))) (Z n) = 0 := RowIncl.forward v1010 (Z n) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0)
    have v1013 : RowIncl ((f (T (H y))).comp Q) ((f (T (S y))).comp Z) := rowLine (R x) n ((g (T (H (T y)))).comp Q) ((f (T (H y))).comp Q) ((f (T (S y))).comp Z) v263 v917 (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) v919 v923 zd0 v1012 v930
    have v1014 : ((f (T (S y))).comp Z) = 0 := RowIncl.only v1013 (Q x) v929 ze0
    have v1015 : ((f (T (S y))).comp Z) (Z x) = 0 := zeroRow ((f (T (S y))).comp Z) (Z x) v1014
    have v1016 : ((f (H (S y))).comp Z) (R x) = 0 := Edit.left0 v143 ((f (H (S y))).comp Z) v839 obsj20
    have v1017 : Covers (Z (M x)) (Z n) := vecLine (R n) (f (T (H (S y)))) (g (T (H (S y)))) (Z (M x)) (Z n) v876 v878 v881 v883 v885 (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0) (viaMarked ((g (T (H (S y)))).comp Z) zma1 zmb1) v887
    have v1018 : (f (H (S y))) (Z n) = 0 := Covers.forward v1017 (f (H (S y))) obsu20
    have v1019 : RowIncl ((f (T (H y))).comp Q) ((f (H (S y))).comp Z) := rowLine (R x) n ((g (T (H (T y)))).comp Q) ((f (T (H y))).comp Q) ((f (H (S y))).comp Z) v263 v917 (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) v919 v923 v1016 v1018 v930
    have v1020 : (g (H (T y))) ≠ 0 := rowNonzero (g (H (T y))) (Q (J x)) qc1
    have v1021 : RowIncl (g (H (T y))) (g (T (T y))) := rowLine n (R (R x)) (f (T (T y))) (g (H (T y))) (g (T (T y))) nn fs aa0 v907 v910 gs aa1 v1020
    have v1022 : (g (H (T y))) (Q (Q x)) ≠ 0 := RowIncl.back v1021 (Q (Q x)) bb1
    have v1023 : (g (H (T y))) (P (Q x)) = 0 := RowIncl.forward v911 (P (Q x)) pb1
    have v1024 : Covers (P (R x)) (P (Q x)) := vecLine (Q (Q x)) (g (H (T y))) (f (T (T y))) (P (R x)) (P (Q x)) v1022 bb0 v24 v906 pa0 v1023 pb0 c0dv
    have v1025 : (f (H (S y))) (P (Q x)) = 0 := Covers.forward v1024 (f (H (S y))) v953
    have v1026 : (f (H (S y))) (Z (Q x)) = 0 := Edit.right0 v524 (f (H (S y))) v538 v1025
    have v1027 : ((f (H (S y))).comp Z) = 0 := RowIncl.only v1019 (Q x) v929 v1026
    have v1028 : ((f (H (S y))).comp Z) (Z x) = 0 := zeroRow ((f (H (S y))).comp Z) (Z x) v1027
    have v1029 : (f d) (Z (Z x)) = 0 := Edit.zeroOffset v501 (atState f (Z (Z x))) v504 v1015 v1028
    have v1030 : (f d) (P (Z x)) = 0 := Edit.left0 v1006 (f d) v843 v1029
    have v1031 : (f (W' (T y))) (P (Z x)) = 0 := Edit.right0 v1005 (atState f (P (Z x))) v1030 obs2d0
    have v1034 : (k y) (P (Z x)) = 0 := (bil y (P (Z x))).mpr (Or.inr v1033)
    have v1035 : Covers (Q (W x)) (P (Z x)) := vecLine (R (W x)) (f (W' (T y))) (k y) (Q (W x)) (P (Z x)) obsw00 v1000 v203 obsw10 v1004 v1031 v1034 v683
    have v1036 : ((g (T (S y))).comp Z) (Z x) = 0 := zeroRow ((g (T (S y))).comp Z) (Z x) v933
    have v1037 : ((g (H (S y))).comp Z) (Z x) = 0 := zeroRow ((g (H (S y))).comp Z) (Z x) v962
    have v1038 : (g d) (Z (Z x)) = 0 := Edit.zeroOffset v501 (atState g (Z (Z x))) v504 v1036 v1037
    have v1039 : (g d) (P (Z x)) = 0 := Edit.left0 v1006 (g d) v902 v1038
    have v1040 : (g (W' (T y))) (P (Z x)) = 0 := Edit.right0 v1005 (atState g (P (Z x))) v1039 obs2d1
    have v1041 : (P (Z x)) = 0 := Covers.only v1035 (g (W' (T y))) obsw11 v1040
    have v1042 : ((g (T (H (W' y)))).comp W) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (T (H (W' y)))).comp W) v1041
    have v1043 : ((g (T (H (W' y)))).comp W) (M (Z x)) ≠ 0 := Edit.rightHit v793 ((g (T (H (W' y)))).comp W) v988 v991 v1042
    have v1045 : (g e₀) (W (M (Z x))) ≠ 0 := Edit.offset1 v975 (atState g (W (M (Z x)))) v1043 obs2uw1
    have v1046 : (g e₀) ≠ 0 := rowNonzero (g e₀) (W (M (Z x))) v1045
    have v1047 : RowIncl (g e₀) (g (T (H (S y)))) := rowLine (Z u) (R n) (f (T (H (S y)))) (g e₀) (g (T (H (S y)))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v876 v969 v974 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v878 v1046
    have v1057 : (g e₀) (P (Z x)) = 0 := zeroVec (P (Z x)) (g e₀) v1041
    have v1058 : (g e₀) (Z (Z x)) = 0 := Edit.zeroOffset v722 (atState g (Z (Z x))) v725 v1036 obs221
    have v1059 : (g e₀) a₂ = 0 := Edit.zeroOffset v1006 (g e₀) v1056 v1057 v1058
    have v1060 : (g e₀) (P (J x)) = 0 := zeroVec (P (J x)) (g e₀) noJ
    have v1061 : (g e₀) (Z (J x)) = 0 := Edit.right0 v376 (g e₀) v1059 v1060
    have v1062 : (g (T (H (S y)))) (Z (J x)) = 0 := RowIncl.forward v1047 (Z (J x)) v1061
    have v1064 : RowIncl ((f (T (H y))).comp Q) ((f (T (T y))).comp Q) := rowLine (R x) n ((g (T (H (T y)))).comp Q) ((f (T (H y))).comp Q) ((f (T (T y))).comp Q) v263 v917 (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) v919 v923 qa0 v1063 v930
    have v1065 : ((f (T (T y))).comp Q) = 0 := RowIncl.only v1064 (Q x) v929 bb0
    have v1066 : ((f (T (T y))).comp Q) u = 0 := zeroRow ((f (T (T y))).comp Q) u v1065
    have v1067 : RowIncl (f (T (T y))) (f (H (T y))) := rowLine n (Q u) (g (H (T y))) (f (T (T y))) (f (H (T y))) nn v907 v914 fs v1066 v848 v892 v24
    have v1068 : ((f (T (T y))).comp Q) (W x) = 0 := zeroRow ((f (T (T y))).comp Q) (W x) v1065
    have v1069 : (f (H (T y))) (Q (W x)) = 0 := RowIncl.forward v1067 (Q (W x)) v1068
    have v1070 : Covers (Q (W x)) (Q u) := vecLine (R (J x)) (f (H (T y))) (k y) (Q (W x)) (Q u) rc0 v181 v203 v1069 v1004 v892 v135 v683
    have v1071 : (f (W' (T y))) (Q u) = 0 := Covers.forward v1070 (f (W' (T y))) obsw10
    have v1072 : Covers (Q u) (P (Z x)) := vecLine (R (W x)) (f (W' (T y))) (k y) (Q u) (P (Z x)) obsw00 v1000 v203 v1071 v135 v1031 v1034 v895
    have v1073 : (f d) (Q u) = 0 := Edit.zeroOffset v70 (atState f (Q u)) rt v1066 v892
    have v1074 : (f (S (T y))) (Q u) = 0 := Edit.left0 v1005 (atState f (Q u)) v1073 v1071
    have v1075 : (f e₀) (Q u) = 0 := Edit.zeroOffset v600 (atState f (Q u)) ctb v1066 v1074
    have v1076 : (f e₀) (P (Z x)) = 0 := Covers.forward v1072 (f e₀) v1075
    have v1078 : (f e₀) (Z (Z x)) = 0 := Edit.zeroOffset v722 (atState f (Z (Z x))) v725 v1015 obs220
    have v1079 : (f e₀) a₂ = 0 := Edit.zeroOffset v1006 (f e₀) v1056 v1076 v1078
    have v1080 : (f e₀) (P (J x)) = 0 := zeroVec (P (J x)) (f e₀) noJ
    have v1081 : (f e₀) (Z (J x)) = 0 := Edit.right0 v376 (f e₀) v1079 v1080
    have v1082 : (f (S y)) (P x) = 0 := zeroVec (P x) (f (S y)) cdv
    have v1084 : (f (S y)) a₂ = 0 := Edit.zeroOffset v658 (f (S y)) v937 v1082 obs20
    have v1085 : (f (S y)) (P (J x)) = 0 := zeroVec (P (J x)) (f (S y)) noJ
    have v1086 : (f (S y)) (Z (J x)) = 0 := Edit.right0 v376 (f (S y)) v1084 v1085
    have v1087 : (f (T y)) (Z (J x)) = 0 := Edit.left0 v865 (atState f (Z (J x))) v1081 v1086
    have v1088 : (f (T y)) (Q n) = 0 := RowIncl.forward v922 (T y) (quietT y)
    have v1089 : RowIncl (f (T (T y))) (f d) := rowLine n (Q u) (g (H (T y))) (f (T (T y))) (f d) nn v907 v914 fs v1066 v970 v1073 v24
    have v1090 : (f d) (Q n) = 0 := RowIncl.forward v1089 (Q n) v1063
    have v1091 : RowIncl (atState f n) (atState f (Q n)) := rowLine (T (T y)) d (atState k (M x)) (atState f n) (atState f (Q n)) v30 (quietT (T y)) act fs v970 v1063 v1090 v971
    have v1092 : (atState f (Q n)) = 0 := RowIncl.only v1091 (T d) v184 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0))
    have v1093 : (f e₀) (Q n) = 0 := zeroRow (atState f (Q n)) e₀ v1092
    have v1094 : RowIncl (f (T y)) (f e₀) := rowLine (Z (J x)) (Q n) (g (T (H (S y)))) (f (T y)) (f e₀) v871 v1062 v880 v1087 v1088 v1081 v1093 v45
    have v1095 : (f e₀) (Q x) = 0 := RowIncl.forward v1094 (Q x) b0
    have v1096 : RowIncl ((atState f n).comp T) (atState f (Q x)) := rowLine (T y) e₀ (atState k x) ((atState f n).comp T) (atState f (Q x)) v853 v854 v864 fs v870 b0 v1095 v572
    have v1097 : ((f (T (T y))).comp Q) x = 0 := zeroRow ((f (T (T y))).comp Q) x v1065
    have v1098 : (f d) (Q x) = 0 := RowIncl.forward v1089 (Q x) v1097
    have v1099 : (atState f (Q x)) = 0 := RowIncl.only v1096 d v184 v1098
    have v1100 : (f (H d)) (Q x) = 0 := zeroRow (atState f (Q x)) (H d) v1099
    have v1101 : (f (H (T y))) (Q x) = 0 := RowIncl.forward v1067 (Q x) v1097
    have v1102 : (f (H d)) (Q n) = 0 := zeroRow (atState f (Q n)) (H d) v1092
    have v1103 : (f (H (T y))) (Q n) = 0 := RowIncl.forward v1067 (Q n) v1063
    have v1104 : Covers (Q x) (Q n) := vecLine n (f (H d)) (f (H (T y))) (Q x) (Q n) v851 v848 v852 v1100 v1101 v1102 v1103 v2
    have v1105 : (g e₀) (Q n) ≠ 0 := RowIncl.back v1047 (Q n) v880
    have v1106 : (g e₀) (Q x) ≠ 0 := Covers.back v1104 (g e₀) v1105
    have v1107 : (f (S y)) (P (Z x)) = 0 := zeroVec (P (Z x)) (f (S y)) v1041
    have v1108 : (f (S y)) (Z (Z x)) = 0 := Edit.right0 v1006 (f (S y)) v1084 v1107
    have v1109 : (f (T y)) (Z (Z x)) = 0 := Edit.left0 v865 (atState f (Z (Z x))) v1078 v1108
    have v1110 : RowIncl ((atState f n).comp T) (atState f (Z (Z x))) := rowLine (T y) e₀ (atState k x) ((atState f n).comp T) (atState f (Z (Z x))) v853 v854 v864 fs v870 v1109 v1078 v572
    have v1111 : (atState f (Z (Z x))) = 0 := RowIncl.only v1110 d v184 v1029
    have v1112 : (f (H d)) (Z (Z x)) = 0 := zeroRow (atState f (Z (Z x))) (H d) v1111
    have v1113 : (f (H (T y))) (Z (Z x)) = 0 := zeroRow (atState f (Z (Z x))) (H (T y)) v1111
    have v1114 : (Z (Z x)) ≠ 0 := vecNonzero (Z (Z x)) (k (S (S y))) obs222
    have v1115 : Covers (Z (Z x)) (Q x) := vecLine n (f (H d)) (f (H (T y))) (Z (Z x)) (Q x) v851 v848 v852 v1112 v1113 v1100 v1101 v1114
    have v1116 : (g e₀) (Q x) = 0 := Covers.forward v1115 (g e₀) v1058
    exact (v1106 v1116)
  have v34 : (g (T d)) n ≠ 0 := Edit.offset0 v32 (atState g n) gs gN
  have v294 : (g (T y)) ≠ 0 := rowNonzero (g (T y)) (Q x) b1
  have v317 : RowIncl (g (T y)) ((f (T (T y))).comp Q) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((f (T (T y))).comp Q) cdv p0 a0 p1 a1 qp0 qa0 v294
  have v318 : ((f (T (T y))).comp Q) = 0 := RowIncl.only v317 (Q x) b1 bb0
  have v319 : ((f (T (T y))).comp Q) x = 0 := zeroRow ((f (T (T y))).comp Q) x v318
  have v1118 : Edit (T (H (T y))) (S (H (T y))) e₀ (β (H (T y))) := sstep (H (T y))
  have v1119 : RowIncl (g (T y)) ((g (T (H y))).comp J) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (H y))).comp J) cdv p0 a0 p1 a1 obsdj1 obs0j1 v294
  have v1120 : ((g (T (H y))).comp J) n ≠ 0 := Covers.back v264 ((g (T (H y))).comp J) v647
  have v1121 : (g (T y)) n ≠ 0 := RowIncl.back v1119 n v1120
  have v1122 : RowIncl (atState k (M x)) (atState f (Q x)) := rowLine (T (T y)) (T y) (atState g n) (atState k (M x)) (atState f (Q x)) v30 gs v1121 (quietT (T y)) (quietT y) v319 b0 v40
  have v1123 : (f (T d)) (Q x) = 0 := RowIncl.forward v1122 (T d) (quietT d)
  have v1124 : Covers (Q x) (Q n) := vecLine n (f (T d)) (f (T (T y))) (Q x) (Q n) v184 fs v24 v1123 v319 ((moveRight t (atState f (Q n)) rt (old ((f (T (T (T y)))).comp Q) qpa0 qpb0)).mpr (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)) v1063 v2
  have v1125 : (g (T d)) (Q x) ≠ 0 := Covers.back v1124 (g (T d)) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
  have v1126 : RowIncl (g (T y)) ((f (T (S y))).comp Z) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((f (T (S y))).comp Z) cdv p0 a0 p1 a1 obsd20 zd0 v294
  have v1127 : ((f (T (S y))).comp Z) = 0 := RowIncl.only v1126 (Q x) b1 ze0
  have v1128 : ((f (T (S y))).comp Z) (J x) = 0 := zeroRow ((f (T (S y))).comp Z) (J x) v1127
  have v1129 : (f (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (f (T (S y))) v498 v578 v1128
  have v1130 : (f (T (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (T (S y))) v1129 zd0
  have v1131 : (f (T (S y))) n = 0 := Covers.forward v566 (f (T (S y))) v1130
  have v1132 : Covers (T (T y)) (T (S y)) := vecLine (T (H y)) (atState f n) (atState k x) (T (T y)) (T (S y)) fN v517 v191 fs v185 v1131 v550 v30
  have v1134 : ((f (T (H (T y)))).comp Q) (P (R x)) = 0 := Covers.forward v264 ((f (T (H (T y)))).comp Q) (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)
  have v1135 : (f (T d)) (Q (P (R x))) = 0 := Edit.zeroOffset v71 (atState f (Q (P (R x)))) rt qpa0 v1134
  have v1136 : RowIncl (atState k (M x)) (atState f (Q (P (R x)))) := rowLine (T (T (T y))) (T d) (atState f (R n)) (atState k (M x)) (atState f (Q (P (R x)))) ctttv (old ((f (T (T (T y)))).comp R) rpa0 rpb0) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e)) (quietT (T (T y))) (quietT d) qpa0 v1135 v40
  have v1137 : (f (T (T y))) (Q (P (R x))) = 0 := RowIncl.forward v1136 (T (T y)) (quietT (T y))
  have v1138 : Covers (Q (P (R x))) (Q n) := Covers.map v566 Q
  have v1139 : (g (T d)) (Q (P (R x))) ≠ 0 := Covers.back v1138 (g (T d)) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
  have v1140 : (Q (P (R x))) ≠ 0 := vecNonzero (Q (P (R x))) (g (T d)) v1139
  have v1141 : Covers (Q (P (R x))) (Q x) := vecLine n (f (T d)) (f (T (T y))) (Q (P (R x))) (Q x) v184 fs v24 v1135 v1137 v1123 v319 v1140
  have v1142 : (g (T (T (T y)))) (Q x) = 0 := Covers.forward v1141 (g (T (T (T y)))) qpa1
  have v1143 : ((atState g (Q x)).comp T) (T (S y)) = 0 := Covers.forward v1132 ((atState g (Q x)).comp T) v1142
  have v1144 : ((atState g (Q x)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState g (Q x)).comp T) v504 v1125 v1143
  have v1145 : (f (T (H (S y)))) (Q x) = 0 := RowIncl.forward v1122 (T (H (S y))) (quietT (H (S y)))
  have v1147 : RowIncl (g (T y)) ((g (T (S y))).comp Z) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (S y))).comp Z) cdv p0 a0 p1 a1 obsd21 obs021 v294
  have v1148 : ((g (T (S y))).comp Z) = 0 := RowIncl.only v1147 (Q x) b1 ze1
  have v1149 : ((g (T (S y))).comp Z) (J x) = 0 := zeroRow ((g (T (S y))).comp Z) (J x) v1148
  have v1150 : (g d) (Z (J x)) = 0 := Edit.zeroOffset v501 (atState g (Z (J x))) v504 v1149 obsj21
  have v1151 : (g d) a₂ = 0 := Edit.zeroOffset v376 (g d) v498 v499 v1150
  have v1152 : (g d) (Z (R x)) = 0 := Edit.left0 v500 (g d) v444 v1150
  have v1153 : (g d) (P (R x)) = 0 := Edit.left0 v506 (g d) v1151 v1152
  have v1154 : (g (H (T y))) (P (R x)) = 0 := Edit.right0 v70 (atState g (P (R x))) v1153 pa1
  have v1155 : ((f (T (T y))).comp Q) (J x) = 0 := zeroRow ((f (T (T y))).comp Q) (J x) v318
  have v1156 : (f d) (Z (J x)) = 0 := Edit.zeroOffset v501 (atState f (Z (J x))) v504 v1128 obsj20
  have v1157 : (f d) a₂ = 0 := Edit.zeroOffset v376 (f d) v498 v525 v1156
  have v1158 : (f d) (Z (R x)) = 0 := Edit.left0 v500 (f d) v534 v1156
  have v1159 : (f d) (P (R x)) = 0 := Edit.left0 v506 (f d) v1157 v1158
  have v1160 : (f d) (Q (J x)) = 0 := Edit.zeroOffset v70 (atState f (Q (J x))) rt v1155 qc0
  have v1161 : RowIncl (f (T (T y))) (f d) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f d) c0dv v1154 qc1 pa0 v1155 v1159 v1160 v24
  have v1162 : (f d) (Q x) = 0 := RowIncl.forward v1161 (Q x) v319
  have v1163 : RowIncl (g (T y)) ((g (T (T y))).comp R) := rowLine (P x) (R x) (f (T y)) (g (T y)) ((g (T (T y))).comp R) cdv p0 a0 p1 a1 rp1 aa1 v294
  have v1164 : ((g (T (T y))).comp R) = 0 := RowIncl.only v1163 (Q x) b1 rb1
  have v1165 : ((g (T (T y))).comp R) x = 0 := zeroRow ((g (T (T y))).comp R) x v1164
  have v1166 : RowIncl (atState k (M x)) (atState g (R x)) := rowLine (T (T y)) (T y) (atState g n) (atState k (M x)) (atState g (R x)) v30 gs v1121 (quietT (T y)) (quietT y) v1165 a1 v40
  have v1167 : (g (T d)) (R x) = 0 := RowIncl.forward v1166 (T d) (quietT d)
  have v1168 : Covers (R x) (R n) := vecLine n (g (T d)) (g (T (T y))) (R x) (R n) v34 gs v152 v1167 v1165 ((moveRight t (atState g (R n)) rt (old ((g (T (T (T y)))).comp R) rpa1 rpb1)).mpr (viaMarked ((g (T (H (T y)))).comp R) rma1 rmb1)) v945 v263
  have v1169 : (f (T d)) (R x) ≠ 0 := Covers.back v1168 (f (T d)) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
  have v1170 : (g (T (T y))) (R (P (R x))) = 0 := RowIncl.forward v645 (T (T y)) (quietT (T y))
  have v1171 : Covers (R (P (R x))) (R n) := Covers.map v566 R
  have v1172 : (f (T d)) (R (P (R x))) ≠ 0 := Covers.back v1171 (f (T d)) (fun e => fN (((moveRight t (atState f (R n)) rt (old ((f (T (T (T y)))).comp R) rpa0 rpb0)).trans (axisR ((f (T (H (T y)))).comp R) rma0 rmb0)).mp e))
  have v1173 : (R (P (R x))) ≠ 0 := vecNonzero (R (P (R x))) (f (T d)) v1172
  have v1174 : Covers (R (P (R x))) (R x) := vecLine n (g (T d)) (g (T (T y))) (R (P (R x))) (R x) v34 gs v152 v634 v1170 v1167 v1165 v1173
  have v1176 : (f (T (T (T y)))) (R x) = 0 := Covers.forward v1174 (f (T (T (T y)))) rpa0
  have v1177 : ((atState f (R x)).comp T) (T (S y)) = 0 := Covers.forward v1132 ((atState f (R x)).comp T) v1176
  have v1178 : ((atState f (R x)).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState f (R x)).comp T) v504 v1169 v1177
  have v1179 : (f (T (H (S y)))) ≠ 0 := rowNonzero (f (T (H (S y)))) (R x) v1178
  have v1180 : RowIncl (f (T (H (S y)))) (f d) := rowLine (Z u) (Q x) (g (T (H (S y)))) (f (T (H (S y)))) (f d) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1144 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1145 v534 v1162 v1179
  have v1181 : (g (T (S y))) a₂ = 0 := Edit.zeroOffset v376 (g (T (S y))) v498 v798 v1149
  have v1182 : ((g (T (S y))).comp Z) x = 0 := zeroRow ((g (T (S y))).comp Z) x v1148
  have v1183 : (g (T (S y))) (P x) = 0 := Edit.left0 v658 (g (T (S y))) v1181 v1182
  have v1184 : (g (T (S y))) (R x) = 0 := RowIncl.forward v1166 (T (S y)) (quietT (S y))
  have v1185 : RowIncl (g (T y)) (g (T (S y))) := rowLine (P x) (R x) (f (T y)) (g (T y)) (g (T (S y))) cdv p0 a0 p1 a1 v1183 v1184 v294
  have v1186 : ((g (T (H y))).comp J) ≠ 0 := rowNonzero ((g (T (H y))).comp J) (Q x) jb1
  have v1187 : RowIncl ((g (T (H y))).comp J) (g (T (S y))) := rowLine (P x) (R x) (f (T y)) ((g (T (H y))).comp J) (g (T (S y))) cdv p0 a0 obsdj1 obs0j1 v1183 v1184 v1186
  have v1188 : (g (T (S y))) (P (R x)) = 0 := Edit.left0 v506 (g (T (S y))) v1181 obs021
  have v1189 : (g (T (S y))) = 0 := RowIncl.only v1187 (P (R x)) v647 v1188
  have v1190 : (g (T (S y))) (Q x) = 0 := zeroRow (g (T (S y))) (Q x) v1189
  have v1191 : (g (T (S y))) = 0 := RowIncl.only v1185 (Q x) b1 v1190
  have v1192 : (g (T (S y))) (Q (Q x)) = 0 := zeroRow (g (T (S y))) (Q (Q x)) v1191
  have v1193 : (T (S y)) = 0 := Covers.only v1132 (atState g (Q (Q x))) bb1 v1192
  have v1194 : ((atState f n).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState f n).comp T) v1193
  have v1195 : ((atState f n).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState f n).comp T) v504 v184 v1194
  have v1196 : (f d) n = 0 := Covers.forward v566 (f d) v1159
  have v1197 : (f d) = 0 := RowIncl.only v1180 n v1195 v1196
  have v1206 : Edit (S y) (W' y) d (r₂ y) := wstep y
  have v1208 : Edit (T (S y)) (T (W' y)) (T d) (r₂ y) := Edit.map v1206 T
  have v1209 : Edit (Z (R x)) (W (R x)) u₂ (v (R x)) := wmark (R x)
  have v1210 : Edit (Z (P (R x))) (W (P (R x))) u₂ (v (P (R x))) := wmark (P (R x))
  have v1211 : Edit (T (T (S y))) (T (H (S y))) (T d) (r (S y)) := Edit.map v501 T
  have v1213 : Edit (Z (P (R x))) (Z (M (R x))) (Z u) (v (R x)) := Edit.map v21 Z
  have v1215 : (g (T (H (S y)))) (Z (P (R x))) = 0 := Edit.left0 v1213 (g (T (H (S y)))) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) zma1
  have v1216 : (g (T d)) (Z (P (R x))) = 0 := Edit.zeroOffset v1211 (atState g (Z (P (R x)))) v504 obs0d21 v1215
  have v1217 : ((g (T (S y))).comp Z) (P (R x)) = 0 := zeroRow ((g (T (S y))).comp Z) (P (R x)) v1148
  have v1218 : (g (T (W' y))) (Z (P (R x))) = 0 := Edit.right0 v1208 (atState g (Z (P (R x)))) v1216 v1217
  have v1222 : ((g (T (W' y))).comp W) ≠ 0 := rowNonzero ((g (T (W' y))).comp W) (Q x) we1
  have v1223 : RowIncl ((g (T (W' y))).comp W) ((g (T (H y))).comp J) := rowLine (P x) (R x) (f (T y)) ((g (T (W' y))).comp W) ((g (T (H y))).comp J) cdv p0 a0 obsdw1 obs0w1 obsdj1 obs0j1 v1222
  have v1224 : ((g (T (W' y))).comp W) (P (R x)) ≠ 0 := RowIncl.back v1223 (P (R x)) v647
  have v1225 : (g (T (W' y))) u₂ ≠ 0 := Edit.offset0 v1210 (g (T (W' y))) v1218 v1224
  have v1226 : (g (T (W' y))) (Z (R x)) ≠ 0 := Edit.leftHit v1209 (g (T (W' y))) (fun e => gN (rowA.mp e)) v1225 obs0w1
  have v1227 : r₂ y ≠ 0 := Edit.scalar01 v1208 (atState g (Z (R x))) obs021 v1226
  have v1228 : (g (T (H (S y)))) (R x) = 0 := RowIncl.forward v1166 (T (H (S y))) (quietT (H (S y)))
  have v1229 : ((g (T (S y))).comp Z) u = 0 := zeroRow ((g (T (S y))).comp Z) u v1148
  have v1230 : (g (H (S y))) (Z u) = 0 := Edit.right0 v501 (atState g (Z u)) v444 v1229
  have v1231 : (f (H (T y))) (P (R x)) = 0 := Edit.right0 v70 (atState f (P (R x))) v1159 pa0
  have v1232 : ((g (T (T y))).comp R) (J x) = 0 := zeroRow ((g (T (T y))).comp R) (J x) v1164
  have v1233 : (g d) (R (J x)) = 0 := Edit.zeroOffset v70 (atState g (R (J x))) rt v1232 rc1
  have v1234 : RowIncl (g (T (T y))) (g d) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g d) c0dv v1231 rc0 pa1 v1232 v1153 v1233 v152
  have v1235 : (g d) (R x) = 0 := RowIncl.forward v1234 (R x) v1165
  have v1236 : RowIncl (atState f (P (R x))) (atState g (R x)) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R x)) v30 (quietT (T y)) act pa0 v1159 v1165 v1235 v951
  have v1237 : ((f (T (S y))).comp Z) u = 0 := zeroRow ((f (T (S y))).comp Z) u v1127
  have v1238 : (f (H (S y))) (Z u) = 0 := Edit.right0 v501 (atState f (Z u)) v534 v1237
  have v1239 : (f (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (f (H (S y))) v1238 obsj20
  have v1240 : (f (H (S y))) (P (R x)) = 0 := Edit.left0 v506 (f (H (S y))) v538 v1239
  have v1241 : (g (H (S y))) (R x) = 0 := RowIncl.forward v1236 (H (S y)) v1240
  have v1242 : (g (T (H (S y)))) ≠ 0 := rowNonzero (g (T (H (S y)))) (Q x) v1144
  have v1243 : RowIncl (g (T (H (S y)))) (g (H (S y))) := rowLine (Z u) (R x) (f (T (H (S y)))) (g (T (H (S y)))) (g (H (S y))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1178 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1228 v1230 v1241 v1242
  have v1244 : ((atState g n).comp T) (T (S y)) = 0 := zeroVec (T (S y)) ((atState g n).comp T) v1193
  have v1245 : ((atState g n).comp T) (H (S y)) ≠ 0 := Edit.rightHit v501 ((atState g n).comp T) v504 v34 v1244
  have v1246 : (g (H (S y))) (Z (R x)) = 0 := Edit.left0 v500 (g (H (S y))) v1230 obsj21
  have v1247 : (g (H (S y))) (P (R x)) = 0 := Edit.left0 v506 (g (H (S y))) v509 v1246
  have v1248 : (g (H (S y))) n = 0 := Covers.forward v566 (g (H (S y))) v1247
  have v1249 : (g (H (S y))) = 0 := RowIncl.only v1243 n v1245 v1248
  have v1251 : (f d) (R x) = 0 := zeroRow (f d) (R x) v1197
  have v1252 : RowIncl (g (T (H (S y)))) (g d) := rowLine (Z u) (R x) (f (T (H (S y)))) (g (T (H (S y)))) (g d) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1178 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1228 v444 v1235 v1242
  have v1253 : (g d) n = 0 := Covers.forward v566 (g d) v1153
  have v1254 : (g d) = 0 := RowIncl.only v1252 n v1245 v1253
  have v1255 : (g d) (Q x) = 0 := zeroRow (g d) (Q x) v1254
  have v1256 : (atState f (R x)) ≠ 0 := rowNonzero (atState f (R x)) (T y) a0
  have v1257 : RowIncl (atState f (R x)) (atState g (Q x)) := rowLine (T (T (T y))) d (atState k (M x)) (atState f (R x)) (atState g (Q x)) ctttv (quietT (T (T y))) act v1176 v1251 v1142 v1255 v1256
  have v1258 : RowIncl ((g (T (T y))).comp Q) ((g (T (H y))).comp J) := rowLine (P x) (R x) (f (T y)) ((g (T (T y))).comp Q) ((g (T (H y))).comp J) cdv p0 a0 qp1 qa1 obsdj1 obs0j1 v618
  have v1259 : ((g (T (T y))).comp Q) n ≠ 0 := RowIncl.back v1258 n v1120
  have v1260 : (g (T (T y))) (Q x) ≠ 0 := Covers.back v1124 (g (T (T y))) v1259
  have v1261 : (g (T e₀)) (Q x) ≠ 0 := Edit.offset1 v866 (atState g (Q x)) v1260 v1190
  have v1262 : (f (T e₀)) (R x) ≠ 0 := RowIncl.back v1257 (T e₀) v1261
  have v1263 : (f (T e₀)) (P (R x)) = 0 := Edit.zeroOffset v866 (atState f (P (R x))) by' pa0 v1130
  have v1264 : (f (T e₀)) n = 0 := Covers.forward v566 (f (T e₀)) v1263
  have v1265 : RowIncl (atState f (P (R x))) (atState f (Q x)) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState f (Q x)) v30 (quietT (T y)) act pa0 v1159 v319 v1162 v951
  have v1266 : (f (H (S y))) (Q x) = 0 := RowIncl.forward v1265 (H (S y)) v1240
  have v1267 : RowIncl (f (T (H (S y)))) (f (H (S y))) := rowLine (Z u) (Q x) (g (T (H (S y)))) (f (T (H (S y)))) (f (H (S y))) v872 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1144 (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1145 v1238 v1266 v1179
  have v1268 : (f (H (S y))) n = 0 := Covers.forward v566 (f (H (S y))) v1240
  have v1269 : (f (H (S y))) = 0 := RowIncl.only v1267 n v1195 v1268
  have v1270 : (f (H (S y))) (R x) = 0 := zeroRow (f (H (S y))) (R x) v1269
  have v1271 : (H (S y)) ≠ 0 := vecNonzero (H (S y)) (atState k (Z (J x))) obsj22
  have v1272 : Covers (H (S y)) d := vecLine (T e₀) (atState f (R x)) (atState f n) (H (S y)) d v1262 v1264 v971 v1270 v1268 v1251 v1196 v1271
  have v1330 : Edit (H (H (T y))) (W' (H (T y))) e₁ (β (H (T y))) := wbaseR (H (T y))
  have v1334 : Edit (S (H (T y))) (W' (H (T y))) d (r₂ (H (T y))) := wstep (H (T y))
  have v1340 : ((g (T (T y))).comp R) (M (Z x)) = 0 := zeroRow ((g (T (T y))).comp R) (M (Z x)) v1164
  have v1341 : (g d) (R (M (Z x))) = 0 := RowIncl.forward v1234 (R (M (Z x))) v1340
  by_cases c2dv : P (Z x) = 0
  · have v1198 : (f d) (R u) = 0 := zeroRow (f d) (R u) v1197
    have v1199 : (f (T (H (T y)))) (R u) ≠ 0 := Edit.left1 v337 (atState f (R u)) v1198 v343
    have v1201 : ((f (T (H (T y)))).comp R) (P (Z x)) = 0 := zeroVec (P (Z x)) ((f (T (H (T y)))).comp R) c2dv
    have v1202 : ((f (T (H (T y)))).comp R) (M (Z x)) ≠ 0 := Edit.rightHit v793 ((f (T (H (T y)))).comp R) v988 v1199 v1201
    have v1204 : (f e₀) (R (M (Z x))) ≠ 0 := Edit.offset1 v1118 (atState f (R (M (Z x)))) v1202 obs2u00
    have v1205 : (Z (M (Z x))) ≠ 0 := vecNonzero (Z (M (Z x))) (k (S (H (S y)))) obs2u22
    have v1207 : Edit (H (S y)) (H (W' y)) (H d) (r₂ y) := Edit.map v1206 H
    have v1250 : (g (H (S y))) (Z (M (Z x))) = 0 := zeroRow (g (H (S y))) (Z (M (Z x))) v1249
    have v1273 : Covers (H (H (S y))) (H d) := Covers.map v1272 H
    have v1274 : (g (H d)) (Z u) = 0 := Covers.forward v1273 (atState g (Z u)) v443
    have v1275 : (g (H (W' y))) (Z u) = 0 := Edit.right0 v1207 (atState g (Z u)) v1274 v1230
    have v1276 : ((g (H (W' y))).comp Z) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (H (W' y))).comp Z) c2dv
    have v1277 : ((g (H (W' y))).comp Z) (M (Z x)) = 0 := Edit.right0 v793 ((g (H (W' y))).comp Z) v1275 v1276
    have v1278 : (g (H d)) (Z (M (Z x))) = 0 := Edit.zeroOffset v1207 (atState g (Z (M (Z x)))) v1227 v1250 v1277
    have v1279 : (g (H d)) (P (J x)) = 0 := zeroVec (P (J x)) (g (H d)) noJ
    have v1280 : (g (H (W' y))) (Z (R x)) ≠ 0 := Edit.right1 v435 (atState g (Z (R x))) v1152 v1226
    have v1281 : (g (H d)) (Z (R x)) ≠ 0 := Edit.offset0 v1207 (atState g (Z (R x))) v1246 v1280
    have v1282 : (g (H d)) (Z (J x)) ≠ 0 := Edit.right1 v500 (g (H d)) v1274 v1281
    have v1283 : (g (H d)) a₂ ≠ 0 := Edit.offset0 v376 (g (H d)) v1279 v1282
    have v1284 : (atState g n) ≠ 0 := rowNonzero (atState g n) (T (H y)) gN
    have v1285 : RowIncl (atState g n) (atState g (R x)) := rowLine (T (T y)) d (atState k (M x)) (atState g n) (atState g (R x)) v30 (quietT (T y)) act gs v1253 v1165 v1235 v1284
    have v1286 : (atState g (R x)) = 0 := RowIncl.only v1285 (T y) v1121 a1
    have v1287 : (g (H d)) (R x) = 0 := zeroRow (atState g (R x)) (H d) v1286
    have v1288 : (g e₀) (R x) = 0 := zeroRow (atState g (R x)) e₀ v1286
    have v1289 : (g e₀) (P (Z x)) = 0 := zeroVec (P (Z x)) (g e₀) c2dv
    have v1290 : ((g (T (S y))).comp Z) (Z x) = 0 := zeroRow ((g (T (S y))).comp Z) (Z x) v1148
    have v1291 : (g e₀) (Z (Z x)) = 0 := Edit.zeroOffset v722 (atState g (Z (Z x))) v725 v1290 obs221
    have v1292 : (g e₀) a₂ = 0 := Edit.zeroOffset v1006 (g e₀) v1056 v1289 v1291
    have v1293 : (g e₁) (R x) = 0 := zeroRow (atState g (R x)) e₁ v1286
    have v1294 : (g e₁) (P (Z x)) = 0 := zeroVec (P (Z x)) (g e₁) c2dv
    have v1295 : (g (H (S y))) (Z (Z x)) = 0 := zeroRow (g (H (S y))) (Z (Z x)) v1249
    have v1296 : (g d) (Z (Z x)) = 0 := zeroRow (g d) (Z (Z x)) v1254
    have v1297 : (g (W' (S y))) (Z (Z x)) = 0 := Edit.right0 v727 (atState g (Z (Z x))) v1296 obs221
    have v1298 : (g e₁) (Z (Z x)) = 0 := Edit.zeroOffset v743 (atState g (Z (Z x))) v725 v1295 v1297
    have v1299 : (g e₁) a₂ = 0 := Edit.zeroOffset v1006 (g e₁) v1056 v1294 v1298
    have v1300 : ((g (T (H (W' y)))).comp W) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (T (H (W' y)))).comp W) c2dv
    have v1301 : ((g (T (H (W' y)))).comp W) (M (Z x)) ≠ 0 := Edit.rightHit v793 ((g (T (H (W' y)))).comp W) v988 v991 v1300
    have v1302 : (g e₀) (W (M (Z x))) ≠ 0 := Edit.offset1 v975 (atState g (W (M (Z x)))) v1301 obs2uw1
    have v1303 : (g e₀) ≠ 0 := rowNonzero (g e₀) (W (M (Z x))) v1302
    have v1304 : RowIncl (g e₀) (g e₁) := rowLine (R x) a₂ (g (H d)) (g e₀) (g e₁) v263 v1287 v1283 v1288 v1292 v1293 v1299 v1303
    have v1305 : ((g (T (H (S y)))).comp Z) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (T (H (S y)))).comp Z) c2dv
    have v1306 : ((g (T (H (S y)))).comp Z) (M (Z x)) = 0 := Edit.right0 v793 ((g (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((g (T (H (S y)))).comp Z) zma1 zmb1) v1305
    have v1308 : (g e₀) (Z (M (Z x))) = 0 := Edit.zeroOffset v745 (atState g (Z (M (Z x)))) v748 v1306 obs2u21
    have v1309 : (g e₁) (Z (M (Z x))) = 0 := RowIncl.forward v1304 (Z (M (Z x))) v1308
    have v1310 : ((f (T (H (S y)))).comp Z) (P (Z x)) = 0 := zeroVec (P (Z x)) ((f (T (H (S y)))).comp Z) c2dv
    have v1311 : ((f (T (H (S y)))).comp Z) (M (Z x)) = 0 := Edit.right0 v793 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1310
    have v1313 : (f e₀) (Z (M (Z x))) = 0 := Edit.zeroOffset v745 (atState f (Z (M (Z x)))) v748 v1311 obs2u20
    have v1314 : (f e₀) (P (Z x)) = 0 := zeroVec (P (Z x)) (f e₀) c2dv
    have v1315 : ((f (T (S y))).comp Z) (Z x) = 0 := zeroRow ((f (T (S y))).comp Z) (Z x) v1127
    have v1316 : (f e₀) (Z (Z x)) = 0 := Edit.zeroOffset v722 (atState f (Z (Z x))) v725 v1315 obs220
    have v1317 : (f e₀) a₂ = 0 := Edit.zeroOffset v1006 (f e₀) v1056 v1314 v1316
    have v1318 : Edit (H (H y)) (W' (H y)) e₁ (β (H y)) := wbaseR (H y)
    have v1319 : (g (H (H y))) (P (J x)) = 0 := zeroVec (P (J x)) (g (H (H y))) noJ
    have v1321 : (g (H (H y))) u ≠ 0 := Edit.offset0 v215 (g (H (H y))) v1319 obsju1
    have v1322 : (g (W' (H y))) (P (Z x)) = 0 := zeroVec (P (Z x)) (g (W' (H y))) c2dv
    have v1323 : (g d) (M (Z x)) = 0 := zeroRow (g d) (M (Z x)) v1254
    have v1325 : (g (W' (H y))) (M (Z x)) = 0 := Edit.right0 v772 (atState g (M (Z x))) v1323 obs2u1
    have v1326 : (g (W' (H y))) u = 0 := Edit.zeroOffset v793 (g (W' (H y))) v988 v1322 v1325
    have v1327 : (g e₁) u ≠ 0 := Edit.offset1 v1318 (atState g u) v1321 v1326
    have v1328 : (g e₁) ≠ 0 := rowNonzero (g e₁) u v1327
    have v1329 : RowIncl (g e₁) (f e₀) := rowLine (Z (M (Z x))) a₂ (g (H d)) (g e₁) (f e₀) v1205 v1278 v1283 v1309 v1299 v1313 v1317 v1328
    have v1331 : ((f (H (H (T y)))).comp R) u ≠ 0 := Edit.offset0 v215 ((f (H (H (T y)))).comp R) v341 obsju00
    have v1332 : ((f (H (H (T y)))).comp R) (P (Z x)) = 0 := zeroVec (P (Z x)) ((f (H (H (T y)))).comp R) c2dv
    have v1333 : ((f (H (H (T y)))).comp R) (M (Z x)) ≠ 0 := Edit.rightHit v793 ((f (H (H (T y)))).comp R) v988 v1331 v1332
    have v1335 : (f d) (R (M (Z x))) = 0 := zeroRow (f d) (R (M (Z x))) v1197
    have v1336 : (f (W' (H (T y)))) (R (M (Z x))) = 0 := Edit.right0 v1334 (atState f (R (M (Z x)))) v1335 obs2u00
    have v1337 : β (H (T y)) ≠ 0 := Edit.scalar10 v1330 (atState f (R (M (Z x)))) v1333 v1336
    have v1338 : ((g (H (H (T y)))).comp R) (P (Z x)) = 0 := zeroVec (P (Z x)) ((g (H (H (T y)))).comp R) c2dv
    have v1339 : ((g (H (H (T y)))).comp R) (M (Z x)) = 0 := Edit.right0 v793 ((g (H (H (T y)))).comp R) v472 v1338
    have v1343 : (g (W' (H (T y)))) (R (M (Z x))) = 0 := Edit.right0 v1334 (atState g (R (M (Z x)))) v1341 obs2u01
    have v1344 : (g e₁) (R (M (Z x))) = 0 := Edit.zeroOffset v1330 (atState g (R (M (Z x)))) v1337 v1339 v1343
    have v1345 : (f e₀) (R (M (Z x))) = 0 := RowIncl.forward v1329 (R (M (Z x))) v1344
    exact (v1204 v1345)
  have v3 : Edit (R (Q x)) (J (Q x)) u (v₀ (Q x)) := jstep (Q x)
  have v296 : Covers n (R (Q x)) := vecLine (R (R x)) (f (T (T y))) (g (T (T y))) n (R (Q x)) aa0 aa1 v152 fs gs rb0 rb1 nn
  have v1375 : (f d) (P (Z x)) = 0 := zeroRow (f d) (P (Z x)) v1197
  have v1376 : (f (W' (T y))) (P (Z x)) = 0 := Edit.right0 v1005 (atState f (P (Z x))) v1375 obs2d0
  have v1377 : Edit (Z x) (W x) u₂ (v x) := wmark x
  have v1378 : Edit (R (Z x)) (R (W x)) (R u₂) (v x) := Edit.map v1377 R
  have v1379 : (f d) (R (Z x)) = 0 := zeroRow (f d) (R (Z x)) v1197
  have v1380 : (f (W' (T y))) (R (Z x)) = 0 := Edit.right0 v1005 (atState f (R (Z x))) v1379 obs200
  have v1381 : (f (W' (T y))) (R u₂) ≠ 0 := Edit.offset0 v1378 (f (W' (T y))) v1380 obsw00
  have v1382 : (g d) (P (Z x)) = 0 := zeroRow (g d) (P (Z x)) v1254
  have v1383 : (g (W' (T y))) (P (Z x)) = 0 := Edit.right0 v1005 (atState g (P (Z x))) v1382 obs2d1
  have v1384 : ((g (T (T y))).comp R) (Z x) = 0 := zeroRow ((g (T (T y))).comp R) (Z x) v1164
  have v1385 : (g d) (R (Z x)) = 0 := RowIncl.forward v1234 (R (Z x)) v1384
  have v1386 : (g (W' (T y))) (R (Z x)) = 0 := Edit.right0 v1005 (atState g (R (Z x))) v1385 obs201
  have v1387 : (g (W' (T y))) (R u₂) = 0 := Edit.zeroOffset v1378 (g (W' (T y))) qshift v1386 obsw01
  have v1388 : (k (W' (T y))) (P (Z x)) = 0 := (bil (W' (T y)) (P (Z x))).mpr (Or.inr v1033)
  have v1389 : (k (W' (T y))) (R (Z x)) = 0 := (bil (W' (T y)) (R (Z x))).mpr (Or.inr v997)
  have v1390 : (k (W' (T y))) (R u₂) = 0 := Edit.zeroOffset v1378 (k (W' (T y))) qshift v1389 obsw02
  have v1391 : (g (W' (T y))) ≠ 0 := rowNonzero (g (W' (T y))) (Q (W x)) obsw11
  have v1392 : RowIncl (g (W' (T y))) (k (W' (T y))) := rowLine (P (Z x)) (R u₂) (f (W' (T y))) (g (W' (T y))) (k (W' (T y))) c2dv v1376 v1381 v1383 v1387 v1388 v1390 v1391
  have v1393 : (k (W' (T y))) = 0 := RowIncl.only v1392 (Q (W x)) obsw11 obsw12
  have v1394 : (k (W' (T y))) (M x) = 0 := zeroRow (k (W' (T y))) (M x) v1393
  have v1396 : (k (H (H (T y)))) (P (Z x)) = 0 := (bil (H (H (T y))) (P (Z x))).mpr (Or.inr v1033)
  have v1397 : (k (H (H (T y)))) (R (Z x)) = 0 := (bil (H (H (T y))) (R (Z x))).mpr (Or.inr v997)
  have v1398 : Edit (R (P x)) (R (Z x)) (R a₂) (b₂ x) := Edit.map v658 R
  have v1399 : Edit (J (P x)) (J (Z x)) (J a₂) (b₂ x) := Edit.map v658 J
  have v1400 : (f (T (H (S y)))) (Z (M (J x))) = 0 := Edit.right0 v434 (f (T (H (S y)))) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v530
  have v1401 : Edit (Z (Q x)) (W (Q x)) u₂ (v (Q x)) := wmark (Q x)
  have v1402 : Covers (T (H (S y))) (T d) := Covers.map v1272 T
  have v1405 : (f (T (H (S y)))) (Z (P (R x))) = 0 := Edit.left0 v1213 (f (T (H (S y)))) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) zma0
  have v1406 : (f (T d)) (Z (P (R x))) = 0 := Edit.zeroOffset v1211 (atState f (Z (P (R x)))) v504 obs0d20 v1405
  have v1407 : Covers (W (P (R x))) (W n) := Covers.map v566 W
  have v1409 : (f (T d)) (W (P (R x))) ≠ 0 := Covers.back v1407 (f (T d)) (fun e => fN (((moveRight (W' y) (atState f (W n)) re (old ((f (T (T (W' y)))).comp W) wpa0 wpb0)).trans (axisR ((f (T (H (W' y)))).comp W) wma0 wmb0)).mp e))
  have v1410 : (f (T d)) u₂ ≠ 0 := Edit.offset0 v1210 (f (T d)) v1406 v1409
  have v1411 : (f (T (H (S y)))) u₂ ≠ 0 := Covers.back v1402 (atState f u₂) v1410
  have v1412 : d ≠ 0 := vecNonzero d (atState k (M x)) act
  have v1413 : Covers d (H (S y)) := vecLine (T e₀) (atState f (R x)) (atState f n) d (H (S y)) v1262 v1264 v971 v1251 v1196 v1270 v1268 v1412
  have v1414 : Covers (T d) (T (H (S y))) := Covers.map v1413 T
  have v1415 : (f (T (S y))) (W (Q x)) = 0 := zeroVec (T (S y)) (atState f (W (Q x))) v1193
  have v1417 : (f (T d)) (W (Q x)) = 0 := Edit.zeroOffset v1208 (atState f (W (Q x))) v1227 v1415 we0
  have v1418 : (f (T (H (S y)))) (W (Q x)) = 0 := Covers.forward v1414 (atState f (W (Q x))) v1417
  have v1419 : (f (T (H (S y)))) (Z (Q x)) ≠ 0 := Edit.leftHit v1401 (f (T (H (S y)))) (fun e => fN (rowB.mp e)) v1411 v1418
  have v1420 : ((f (T (H (S y)))).comp Z) ≠ 0 := rowNonzero ((f (T (H (S y)))).comp Z) (Q x) v1419
  have v1421 : (f d) (J (Q x)) = 0 := zeroRow (f d) (J (Q x)) v1197
  have v1422 : (f (H (H y))) (J (Q x)) = 0 := Edit.right0 v78 (atState f (J (Q x))) v1421 obs1j0
  have v1423 : ((f (T (H (S y)))).comp Z) (R (Q x)) = 0 := Covers.forward v296 ((f (T (H (S y)))).comp Z) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0)
  have v1424 : ((f (T (H (S y)))).comp Z) (J (Q x)) = 0 := Edit.right0 v3 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1423
  have v1425 : (f d) (J (P x)) = 0 := zeroRow (f d) (J (P x)) v1197
  have v1426 : (f (H (H y))) (J (P x)) = 0 := Edit.right0 v78 (atState f (J (P x))) v1425 obsdj0
  have v1427 : ((f (T (H (S y)))).comp Z) (R (P x)) = 0 := Covers.forward v209 ((f (T (H (S y)))).comp Z) (viaMarked ((f (T (H (S y)))).comp Z) zma0 zmb0)
  have v1428 : ((f (T (H (S y)))).comp Z) (J (P x)) = 0 := Edit.right0 v160 ((f (T (H (S y)))).comp Z) (reach P M u a b v (f h) (g h) step ma0 mb0 ma1 mb1 dep ((f (T (H (S y)))).comp Z) zma0 zmb0) v1427
  have v1429 : (J (Q x)) ≠ 0 := vecNonzero (J (Q x)) (g (T (H y))) jb1
  have v1430 : Covers (J (Q x)) (J (P x)) := vecLine (M (J x)) (f (H (H y))) ((f (T (H (S y)))).comp Z) (J (Q x)) (J (P x)) obsju0 v1400 v1420 v1422 v1424 v1426 v1428 v1429
  have v1431 : (J (P x)) = 0 := Covers.only v1430 (g (T (H y))) jb1 obsdj1
  have v1432 : (k (S (H y))) (J (P x)) = 0 := zeroVec (J (P x)) (k (S (H y))) v1431
  have v1433 : b₂ x ≠ 0 := Edit.scalar01 v1399 (k (S (H y))) v1432 obs2j2
  have v1434 : (k (H (H (T y)))) (R (M x)) = 0 := (bil (H (H (T y))) (R (M x))).mpr (Or.inr v176)
  have v1435 : (k (H (H (T y)))) (R (P x)) = 0 := Edit.left0 v150 (k (H (H (T y)))) v233 v1434
  have v1436 : (k (H (H (T y)))) (R a₂) = 0 := Edit.zeroOffset v1398 (k (H (H (T y)))) v1433 v1435 v1397
  have v1437 : (k (H (H (T y)))) (R (W x)) = 0 := Edit.right0 v667 (k (H (H (T y)))) v1436 v1434
  have v1438 : (k (H (H (T y)))) (R u₂) = 0 := Edit.zeroOffset v1378 (k (H (H (T y)))) qshift v1397 v1437
  have v1439 : RowIncl (g (W' (T y))) (k (H (H (T y)))) := rowLine (P (Z x)) (R u₂) (f (W' (T y))) (g (W' (T y))) (k (H (H (T y)))) c2dv v1376 v1381 v1383 v1387 v1396 v1438 v1391
  have v1440 : Edit (Q (M x)) (Q (W x)) (Q a₂) (v₂ x) := Edit.map v666 Q
  have v1441 : Edit (Q (P x)) (Q (Z x)) (Q a₂) (b₂ x) := Edit.map v658 Q
  have v1442 : Edit (Q (P x)) (Q (M x)) (Q u) (v x) := Edit.map v127 Q
  have v1443 : (k (H (H (T y)))) (Q (M x)) = 0 := (bil (H (H (T y))) (Q (M x))).mpr (Or.inr v133)
  have v1444 : (k (H (H (T y)))) (Q (P x)) = 0 := Edit.left0 v1442 (k (H (H (T y)))) v224 v1443
  have v1445 : (k (H (H (T y)))) (Q (Z x)) = 0 := (bil (H (H (T y))) (Q (Z x))).mpr (Or.inr v1001)
  have v1446 : (k (H (H (T y)))) (Q a₂) = 0 := Edit.zeroOffset v1441 (k (H (H (T y)))) v1433 v1444 v1445
  have v1447 : (k (H (H (T y)))) (Q (W x)) = 0 := Edit.right0 v1440 (k (H (H (T y)))) v1446 v1443
  have v1448 : (k (H (H (T y)))) = 0 := RowIncl.only v1439 (Q (W x)) obsw11 v1447
  have v1449 : (k (H (H (T y)))) (M x) = 0 := zeroRow (k (H (H (T y)))) (M x) v1448
  have v1474 : Edit (R (P (Z x))) (R (M (Z x))) (R u) (v (Z x)) := Edit.map v793 R
  have v1476 : Edit (T (T (T y))) (S (T (T y))) e₀ (β (T (T y))) := sstep (T (T y))
  by_cases cttb : β s = 0
  · have v1347 : Edit (R (M (Z x))) (J (M (Z x))) u (v₀ (M (Z x))) := jstep (M (Z x))
    have v1349 : β (T (S y)) = 0 := zeroVec (T (S y)) β v1193
    have v1350 : β d ≠ 0 := Edit.offset0 v501 β v1349 v748
    have v1352 : β (H (T y)) ≠ 0 := Edit.rightHit v70 β rt v1350 cttb
    have v1353 : (k (T (W' y))) (J (M (Z x))) = 0 := (bil (T (W' y)) (J (M (Z x)))).mpr (Or.inl (quietT (W' y)))
    have v1354 : (k (S (H (H y)))) (R (J x)) = 0 := (bil (S (H (H y))) (R (J x))).mpr (Or.inr v180)
    have v1355 : (k (S (H (H y)))) (Q (J x)) = 0 := (bil (S (H (H y))) (Q (J x))).mpr (Or.inr v146)
    have v1356 : RowIncl (k (S (W' y))) (k (S (H (H y)))) := rowLine (R (J x)) (Q (J x)) (g (H (T y))) (k (S (W' y))) (k (S (H (H y)))) v372 rc1 qc1 v858 v859 v1354 v1355 v861
    have v1358 : (k (S (W' y))) (J (M (Z x))) ≠ 0 := RowIncl.back v1356 (J (M (Z x))) obs2uj2
    have v1359 : (k e₀) (J (M (Z x))) ≠ 0 := Edit.offset0 v855 (atState k (J (M (Z x)))) v1353 v1358
    have v1360 : (k (T (H (T y)))) (J (M (Z x))) = 0 := (bil (T (H (T y))) (J (M (Z x)))).mpr (Or.inl (quietT (H (T y))))
    have v1361 : (k (S (H (T y)))) (J (M (Z x))) ≠ 0 := Edit.rightHit v1118 (atState k (J (M (Z x)))) v1352 v1359 v1360
    have v1362 : v₀ (M (Z x)) ≠ 0 := Edit.scalar01 v1347 (k (S (H (T y)))) obs2u02 v1361
    have v1363 : Edit (H (T y)) (H (S y)) (H e₀) (β y) := Edit.map v865 H
    have v1364 : (g (H (S y))) (Q (J x)) = 0 := zeroRow (g (H (S y))) (Q (J x)) v1249
    have v1365 : (g (H e₀)) (Q (J x)) ≠ 0 := Edit.offset1 v1363 (atState g (Q (J x))) qc1 v1364
    have v1366 : RowIncl (g (T (T y))) (g (H (T y))) := rowLine (P (R x)) (R (J x)) (f (H (T y))) (g (T (T y))) (g (H (T y))) c0dv v1231 rc0 pa1 v1232 v1154 rc1 v152
    have v1367 : ((g (T (T y))).comp R) (M (W x)) = 0 := zeroRow ((g (T (T y))).comp R) (M (W x)) v1164
    have v1368 : (g (H (T y))) (R (M (W x))) = 0 := RowIncl.forward v1366 (R (M (W x))) v1367
    have v1369 : (g d) (R (M (W x))) = 0 := RowIncl.forward v1234 (R (M (W x))) v1367
    have v1370 : RowIncl (atState f (P (R x))) (atState g (R (M (W x)))) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R (M (W x)))) v30 (quietT (T y)) act pa0 v1159 v1367 v1369 v951
    have v1371 : (g (H (S y))) (R (M (W x))) = 0 := RowIncl.forward v1370 (H (S y)) v1240
    have v1372 : (g (H e₀)) (R (M (W x))) = 0 := Edit.zeroOffset v1363 (atState g (R (M (W x)))) by' v1368 v1371
    have v1395 : (k e₁) (M x) ≠ 0 := Edit.offset1 v594 (atState k (M x)) v132 v1394
    have v1450 : (k (W' (H (T y)))) (M x) ≠ 0 := Edit.rightHit v1330 (atState k (M x)) v1352 v1395 v1449
    have v1451 : (k (H y)) (R (M (W x))) = 0 := rankR0 (bil (W' (H (T y))) (R (M (W x)))) obswu02 v1450
    have v1452 : (k y) (R (M (W x))) = 0 := (bil y (R (M (W x)))).mpr (Or.inr v1451)
    have v1453 : (g (H (T y))) (R (M (Z x))) = 0 := RowIncl.forward v1366 (R (M (Z x))) v1340
    have v1454 : RowIncl (atState f (P (R x))) (atState g (R (M (Z x)))) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g (R (M (Z x)))) v30 (quietT (T y)) act pa0 v1159 v1340 v1341 v951
    have v1455 : (g (H (S y))) (R (M (Z x))) = 0 := RowIncl.forward v1454 (H (S y)) v1240
    have v1456 : (g (H e₀)) (R (M (Z x))) = 0 := Edit.zeroOffset v1363 (atState g (R (M (Z x)))) by' v1453 v1455
    have v1457 : (k (S (H (T y)))) (M x) ≠ 0 := Edit.rightHit v1118 (atState k (M x)) v1352 v995 (quietT (H (T y)))
    have v1458 : (k (H y)) (R (M (Z x))) = 0 := rankR0 (bil (S (H (T y))) (R (M (Z x)))) obs2u02 v1457
    have v1459 : (k y) (R (M (Z x))) = 0 := (bil y (R (M (Z x)))).mpr (Or.inr v1458)
    have v1461 : (R (M (W x))) ≠ 0 := vecNonzero (R (M (W x))) (f (W' (H (T y)))) obswu00
    have v1462 : Covers (R (M (W x))) (R (M (Z x))) := vecLine (Q (J x)) (g (H e₀)) (k y) (R (M (W x))) (R (M (Z x))) v1365 v147 v203 v1372 v1452 v1456 v1459 v1461
    have v1463 : (f d) (R (M (W x))) = 0 := zeroRow (f d) (R (M (W x))) v1197
    have v1464 : (f (S (H (T y)))) (R (M (W x))) ≠ 0 := Edit.left1 v1334 (atState f (R (M (W x)))) v1463 obswu00
    have v1465 : (R (M (Z x))) = 0 := Covers.only v1462 (f (S (H (T y)))) v1464 obs2u00
    have v1466 : (g (W' (H (H y)))) (R (M (Z x))) = 0 := zeroVec (R (M (Z x))) (g (W' (H (H y)))) v1465
    have v1467 : Edit (S (H (H y))) (W' (H (H y))) d (r₂ (H (H y))) := wstep (H (H y))
    have v1468 : (g d) (J (M (Z x))) = 0 := zeroRow (g d) (J (M (Z x))) v1254
    have v1470 : (g (W' (H (H y)))) (J (M (Z x))) = 0 := Edit.right0 v1467 (atState g (J (M (Z x)))) v1468 obs2uj1
    have v1471 : (g (W' (H (H y)))) u = 0 := Edit.zeroOffset v1347 (g (W' (H (H y)))) v1362 v1466 v1470
    have v1472 : Edit (R (M (W x))) (J (M (W x))) u (v₀ (M (W x))) := jstep (M (W x))
    have v1473 : Edit (R (P (W x))) (R (M (W x))) (R u) (v (W x)) := Edit.map v749 R
    have v1475 : (g d) (Q n) = 0 := zeroRow (g d) (Q n) v1254
    have v1477 : Covers (S (T (T y))) (T (T (T y))) := Edit.eqBack v1476 cttb
    have v1479 : (g (T (T (T y)))) (R (P (Z x))) = 0 := Covers.forward v1477 (atState g (R (P (Z x)))) obs2d01
    have v1480 : ((g (T (T y))).comp R) (P (Z x)) = 0 := zeroRow ((g (T (T y))).comp R) (P (Z x)) v1164
    have v1481 : (g d) (R (P (Z x))) = 0 := RowIncl.forward v1234 (R (P (Z x))) v1480
    have v1482 : (atState g (Q n)) ≠ 0 := rowNonzero (atState g (Q n)) (T d) (fun e => gN (((moveRight t (atState g (Q n)) rt (old ((g (T (T (T y)))).comp Q) qpa1 qpb1)).trans (axisB ((g (T (H (T y)))).comp Q) qma1 qmb1)).mp e))
    have v1483 : RowIncl (atState g (Q n)) (atState g (R (P (Z x)))) := rowLine (T (T (T y))) d (atState k (M x)) (atState g (Q n)) (atState g (R (P (Z x)))) ctttv (quietT (T (T y))) act (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) v1475 v1479 v1481 v1482
    have v1484 : (atState g (R (P (Z x)))) = 0 := RowIncl.only v1483 (T (T y)) v1259 v1480
    have v1485 : (g (W' (H (H y)))) (R (P (Z x))) = 0 := zeroRow (atState g (R (P (Z x)))) (W' (H (H y))) v1484
    have v1486 : (g (W' (H (H y)))) (R u) = 0 := Edit.zeroOffset v1474 (g (W' (H (H y)))) v988 v1485 v1466
    have v1487 : Edit (S (T (T y))) (W' (T (T y))) d (r₂ (T (T y))) := wstep (T (T y))
    have v1488 : ((g (T (T y))).comp R) (P (W x)) = 0 := zeroRow ((g (T (T y))).comp R) (P (W x)) v1164
    have v1489 : (g d) (R (P (W x))) = 0 := RowIncl.forward v1234 (R (P (W x))) v1488
    have v1491 : (g (S (T (T y)))) (R (P (W x))) = 0 := Edit.left0 v1487 (atState g (R (P (W x)))) v1489 obswd01
    have v1492 : (g (T (T (T y)))) (R (P (W x))) = 0 := Covers.forward v1477 (atState g (R (P (W x)))) v1491
    have v1493 : RowIncl (atState g (Q n)) (atState g (R (P (W x)))) := rowLine (T (T (T y))) d (atState k (M x)) (atState g (Q n)) (atState g (R (P (W x)))) ctttv (quietT (T (T y))) act (old ((g (T (T (T y)))).comp Q) qpa1 qpb1) v1475 v1492 v1489 v1482
    have v1494 : (atState g (R (P (W x)))) = 0 := RowIncl.only v1493 (T (T y)) v1259 v1488
    have v1495 : (g (W' (H (H y)))) (R (P (W x))) = 0 := zeroRow (atState g (R (P (W x)))) (W' (H (H y))) v1494
    have v1496 : (g (W' (H (H y)))) (R (M (W x))) = 0 := Edit.right0 v1473 (g (W' (H (H y)))) v1486 v1495
    have v1498 : (g (W' (H (H y)))) u ≠ 0 := Edit.offset0 v1472 (g (W' (H (H y)))) v1496 obswuj1
    exact (v1498 v1471)
  have v265 : Edit (Q (P (R x))) (L' (P (R x))) u₁ (v (P (R x))) := lstep (P (R x))
  have v1500 : Edit (W' (T y)) (W' (S y)) (W' e₀) (β y) := Edit.map v865 W'
  have v1501 : (k (W' (S y))) (M x) ≠ 0 := rankL1 (bil (W' (S y)) (Z (W x))) obsw22
  have v1502 : (k (W' e₀)) (M x) ≠ 0 := Edit.offset0 v1500 (atState k (M x)) v1394 v1501
  have v1503 : (S y) ≠ 0 := vecNonzero (S y) (atState k (Z x)) gp2
  have v1504 : (f (T (S y))) (R u) = 0 := zeroVec (T (S y)) (atState f (R u)) v1193
  have v1505 : RowIncl (f (T (T y))) (f (H (T y))) := rowLine (P (R x)) (Q (J x)) (g (H (T y))) (f (T (T y))) (f (H (T y))) c0dv v1154 qc1 pa0 v1155 v1231 qc0 v24
  have v1506 : (f (T (T y))) (R (M x)) ≠ 0 := RowIncl.back v1505 (R (M x)) rq0
  have v1507 : (f (T (T y))) (R u) ≠ 0 := Edit.offset0 v150 (f (T (T y))) rp0 v1506
  have v1508 : (f (T e₀)) (R u) ≠ 0 := Edit.offset1 v866 (atState f (R u)) v1507 v1504
  have v1509 : (f (T (H y))) (Q x) = 0 := RowIncl.forward v1122 (T (H y)) (quietT (H y))
  have v1510 : (f (T (S y))) (Q x) = 0 := RowIncl.forward v1122 (T (S y)) (quietT (S y))
  have v1511 : RowIncl (f (T (T y))) (f (T (S y))) := rowLine (Q x) n (f (T (H y))) (f (T (T y))) (f (T (S y))) v2 v1509 fN v319 fs v1510 v1131 v24
  have v1512 : (f (T (S y))) (Q (Q x)) = 0 := RowIncl.forward v1511 (Q (Q x)) bb0
  have v1514 : (f (T e₀)) (Q x) = 0 := RowIncl.forward v1122 (T e₀) (quietT e₀)
  have v1515 : RowIncl (f (T (T y))) (f (T e₀)) := rowLine (Q x) n (f (T (H y))) (f (T (T y))) (f (T e₀)) v2 v1509 fN v319 fs v1514 v1264 v24
  have v1516 : (f (T e₀)) (Q (Q x)) = 0 := RowIncl.forward v1515 (Q (Q x)) bb0
  have v1517 : (f (T (H y))) (Q (P (R x))) = 0 := RowIncl.forward v1136 (T (H y)) (quietT (H y))
  have v1519 : ((f (T (H y))).comp L') ≠ 0 := rowNonzero ((f (T (H y))).comp L') (R x) la0
  have v1520 : RowIncl ((f (T (H y))).comp L') (f (T y)) := rowLine (P x) (Q x) (g (T y)) ((f (T (H y))).comp L') (f (T y)) cdv p1 b1 obsdl0 obs1l0 p0 b0 v1519
  have v1521 : RowIncl (atState f (P (R x))) (atState g n) := rowLine (T (T y)) d (atState k (M x)) (atState f (P (R x))) (atState g n) v30 (quietT (T y)) act pa0 v1159 gs v1253 v951
  have v1522 : (f (T y)) (P (R x)) ≠ 0 := RowIncl.back v1521 (T y) v1121
  have v1523 : ((f (T (H y))).comp L') (P (R x)) ≠ 0 := RowIncl.back v1520 (P (R x)) v1522
  have v1524 : (f (T (H y))) u₁ ≠ 0 := Edit.offset0 v265 (f (T (H y))) v1517 v1523
  have v1525 : (f (T (H y))) (Q (Q x)) ≠ 0 := Edit.leftHit v10 (f (T (H y))) (fun e => fN (rowB.mp e)) v1524 obs1l0
  have v1526 : (f (T d)) (Q (Q x)) ≠ 0 := Edit.offset0 v32 (atState f (Q (Q x))) bb0 v1525
  have v1527 : ((atState f (Q (Q x))).comp T) ≠ 0 := rowNonzero ((atState f (Q (Q x))).comp T) d v1526
  have v1528 : RowIncl ((atState f (Q (Q x))).comp T) ((atState f n).comp T) := rowLine (S y) e₀ ((atState f (R u)).comp T) ((atState f (Q (Q x))).comp T) ((atState f n).comp T) v1503 v1504 v1508 v1512 v1516 v1131 v1264 v1527
  have v1530 : (M (Z x)) ≠ 0 := vecNonzero (M (Z x)) (k (S (H y))) obs2u2
  have v1531 : (k (T (T y))) (P (Z x)) = 0 := (bil (T (T y)) (P (Z x))).mpr (Or.inl (quietT (T y)))
  have v1532 : (k e₀) (P (Z x)) = 0 := Edit.zeroOffset v600 (atState k (P (Z x))) ctb v1531 obs2d2
  have v1533 : (k (T (H (T y)))) (P (Z x)) = 0 := (bil (T (H (T y))) (P (Z x))).mpr (Or.inl (quietT (H (T y))))
  have v1534 : (k (S (H (T y)))) (P (Z x)) = 0 := Edit.right0 v1118 (atState k (P (Z x))) v1532 v1533
  have v1537 : (k (S (T (T y)))) (M x) ≠ 0 := Edit.rightHit v1476 (atState k (M x)) cttb v995 (quietT (T (T y)))
  have v1538 : (k (H y)) (R (P (Z x))) = 0 := rankR0 (bil (S (T (T y))) (R (P (Z x)))) obs2d02 v1537
  have v1539 : (k (S (H (T y)))) (R (P (Z x))) = 0 := (bil (S (H (T y))) (R (P (Z x)))).mpr (Or.inr v1538)
  have v1540 : (k (S (H (T y)))) (R u) = 0 := Edit.zeroOffset v1474 (k (S (H (T y)))) v988 v1539 obs2u02
  have v1541 : (k (S (H (T y)))) (R (M x)) = 0 := (bil (S (H (T y))) (R (M x))).mpr (Or.inr v176)
  have v1542 : (k (S (H (T y)))) (R (P x)) = 0 := Edit.left0 v150 (k (S (H (T y)))) v1540 v1541
  have v1543 : (k (T (T y))) (R (Z x)) = 0 := (bil (T (T y)) (R (Z x))).mpr (Or.inl (quietT (T y)))
  have v1544 : (k e₀) (R (Z x)) = 0 := Edit.zeroOffset v600 (atState k (R (Z x))) ctb v1543 obs202
  have v1545 : (k (T (H (T y)))) (R (Z x)) = 0 := (bil (T (H (T y))) (R (Z x))).mpr (Or.inl (quietT (H (T y))))
  have v1546 : (k (S (H (T y)))) (R (Z x)) = 0 := Edit.right0 v1118 (atState k (R (Z x))) v1544 v1545
  have v1547 : (k (S (H (T y)))) (R a₂) = 0 := Edit.zeroOffset v1398 (k (S (H (T y)))) v1433 v1542 v1546
  have v1548 : (k (S (H (T y)))) (R (W x)) = 0 := Edit.right0 v667 (k (S (H (T y)))) v1547 v1541
  have v1549 : RowIncl (g (W' (T y))) (k (S (H (T y)))) := rowLine (P (Z x)) (R (W x)) (f (W' (T y))) (g (W' (T y))) (k (S (H (T y)))) c2dv v1376 obsw00 v1383 obsw01 v1534 v1548 v1391
  have v1550 : Edit (Q (P (Z x))) (Q (M (Z x))) (Q u) (v (Z x)) := Edit.map v793 Q
  have v1552 : (k (H y)) (Q (P (Z x))) = 0 := rankR0 (bil (S (T (T y))) (Q (P (Z x)))) obs2d12 v1537
  have v1553 : (k (S (H (T y)))) (Q (P (Z x))) = 0 := (bil (S (H (T y))) (Q (P (Z x)))).mpr (Or.inr v1552)
  have v1555 : (k (S (H (T y)))) (Q u) = 0 := Edit.zeroOffset v1550 (k (S (H (T y)))) v988 v1553 obs2u12
  have v1556 : (k (S (H (T y)))) (Q (M x)) = 0 := (bil (S (H (T y))) (Q (M x))).mpr (Or.inr v133)
  have v1557 : (k (S (H (T y)))) (Q (P x)) = 0 := Edit.left0 v1442 (k (S (H (T y)))) v1555 v1556
  have v1558 : (k (T (T y))) (Q (Z x)) = 0 := (bil (T (T y)) (Q (Z x))).mpr (Or.inl (quietT (T y)))
  have v1559 : (k e₀) (Q (Z x)) = 0 := Edit.zeroOffset v600 (atState k (Q (Z x))) ctb v1558 obs212
  have v1560 : (k (T (H (T y)))) (Q (Z x)) = 0 := (bil (T (H (T y))) (Q (Z x))).mpr (Or.inl (quietT (H (T y))))
  have v1561 : (k (S (H (T y)))) (Q (Z x)) = 0 := Edit.right0 v1118 (atState k (Q (Z x))) v1559 v1560
  have v1562 : (k (S (H (T y)))) (Q a₂) = 0 := Edit.zeroOffset v1441 (k (S (H (T y)))) v1433 v1557 v1561
  have v1563 : (k (S (H (T y)))) (Q (W x)) = 0 := Edit.right0 v1440 (k (S (H (T y)))) v1562 v1556
  have v1564 : (k (S (H (T y)))) = 0 := RowIncl.only v1549 (Q (W x)) obsw11 v1563
  have v1565 : (k (S (H (T y)))) (M x) = 0 := zeroRow (k (S (H (T y)))) (M x) v1564
  have v1566 : β (H (T y)) = 0 := Edit.scalar00 v1118 (atState k (M x)) (quietT (H (T y))) v1565 v995
  have v1567 : Covers (S (H (T y))) (T (H (T y))) := Edit.eqBack v1118 v1566
  have v1568 : (f (T (H (T y)))) (R (M (Z x))) = 0 := Covers.forward v1567 (atState f (R (M (Z x)))) obs2u00
  have v1570 : (g (T (H (T y)))) (Q (M (Z x))) = 0 := Covers.forward v1567 (atState g (Q (M (Z x)))) obs2u11
  have v1572 : (f (T (H (T y)))) (Q (M (Z x))) = 0 := Covers.forward v1567 (atState f (Q (M (Z x)))) obs2u10
  have v1573 : ((g (T (H (T y)))).comp Q) ≠ 0 := rowNonzero ((g (T (H (T y)))).comp Q) n (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e))
  have v1574 : RowIncl ((g (T (H (T y)))).comp Q) ((f (T (H (T y)))).comp Q) := rowLine (M (Z x)) (M (R x)) ((f (T (H (T y)))).comp R) ((g (T (H (T y)))).comp Q) ((f (T (H (T y)))).comp Q) v1530 v1568 rma0 v1570 qma1 v1572 qma0 v1573
  have v1575 : ((f (T (H (T y)))).comp Q) = 0 := RowIncl.only v1574 n (fun e => gN ((axisB ((g (T (H (T y)))).comp Q) qma1 qmb1).mp e)) (viaMarked ((f (T (H (T y)))).comp Q) qma0 qmb0)
  have v1576 : ((f (T (H (T y)))).comp Q) (Q x) = 0 := zeroRow ((f (T (H (T y)))).comp Q) (Q x) v1575
  have v1577 : ((atState f n).comp T) (H (T y)) = 0 := RowIncl.forward v1528 (H (T y)) v1576
  have v1578 : Covers (H (H (T y))) (W' (H (T y))) := Edit.eqForward v1330 v1566
  have v1579 : (k (W' (H (T y)))) (M x) = 0 := Covers.forward v1578 (atState k (M x)) v1449
  have v1580 : RowIncl ((atState f n).comp T) ((atState k (M x)).comp W') := rowLine (T y) (H (T y)) (atState k (M x)) ((atState f n).comp T) ((atState k (M x)).comp W') v853 (quietT y) v132 fs v1577 v1394 v1579 v572
  have v1581 : ((atState k (M x)).comp W') e₀ = 0 := RowIncl.forward v1580 e₀ v1264
  exact (v1502 v1581)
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
theorem OG.Se28091130f66a85826bf194afcd3a5dd : let I := Fin 3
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
  A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧
  fit A ![2,2,1] ![2,0,0] ∧
  fit B ![0,0,1] ![0,0,1] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (a c : L) (b : Bool), w = [a, (none, b), c]) → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro I V M L fit run
  rintro ⟨A,B,x,y,C,_,_,⟨u,v,lu,lc⟩,⟨d,r,ru,rc⟩,ok⟩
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
  obtain ⟨av,bv,hv,ev⟩ := lc 2
  obtain ⟨ee,g,q,z⟩ := rc 2
  let v0 : V := fun j => v j + (h 0 * b 0 j + h 1 * b 1 j)
  have f0 : ∀ i j, A (G 0) i j = A (F 0) i j + u i * v0 j := by
    intro i j
    simpa [G,F,v0,Fin.sum_univ_succ] using (e i j).2
  let u1 : V := fun i => u i + (h' 0 * a' 0 i + h' 1 * a' 1 i)
  have f1 : ∀ i j, A (G 1) i j = A (F 1) i j + u1 i * v j := by
    intro i j
    simpa [G,F,u1,Fin.sum_univ_succ] using (e' i j).2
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
  let d2 : V := fun i => ee 0 i + q 0 * d i
  let r2 : V := fun j => r j + q 0 * g 0 j
  have sf : ∀ i j, B (F 2) i j = B D i j + ee 0 i * g 0 j := by
    intro i j
    simpa [F,D,Fin.sum_univ_succ] using (z i j).1
  have wf : ∀ i j, B (G 2) i j = B (F 2) i j + d i * r2 j := by
    intro i j
    simpa [G,F,r2,Fin.sum_univ_succ] using (z i j).2
  have wi : ∀ i j, B (G 2) i j = B U i j + d2 i * g 0 j := by
    intro i j
    rw [wf,sf]
    unfold U D d2 r2
    rw [ru]
    ring
  apply noMiddle (fun l => action (A l)) (fun l => action (B l))
    x u y d (output C) (dot v) (dot r)
    (congrArg action hb) (congrArg action hc) (congrArg action hd) (congrArg action he)
    u1 (av 0) u2 (ee 0) d2 (dot v0) (dot (bv 0)) (dot v2) (dot (g 0)) (dot r2)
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
