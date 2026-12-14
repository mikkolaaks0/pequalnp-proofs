import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith

/- With three colours visible only to the width-three reader, the
   three monochromatic pairs separate the whole right space. A
   trailing blank therefore kills the state, and the rank-one flag
   cannot rescue two different colours. -/
namespace BlankThree

private abbrev K := Fin 3
private abbrev I := Fin 2
private abbrev V := I → ℤ
private abbrev M := I → I → ℤ
private abbrev W := Fin 3 → ℤ
private abbrev N := Fin 3 → Fin 3 → ℤ
private abbrev Score := I → Fin 3 → ℤ
private abbrev L := Option (Fin 3) × Bool

private def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x

private def runB (B : L → N) (y : W) (w : List L) :=
  w.foldl (fun t e i => ∑ j, B e i j * t j) y

private abbrev F (c : K) : L := (some c,false)
private abbrev D : L := (none,false)
private abbrev U : L := (none,true)
private def dot (v z : W) := ∑ i, v i * z i

private lemma jump (A : L → N) (l : Option K) (v u : W)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : W) :
    runB A z [(l,true)] = runB A z [(l,false)] + (fun i => dot v z * u i) := by
  funext i
  simp only [runB,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply]
  rw [mul_comm (∑ j, v j*z j)]

private theorem eq_blank {A : L → M} {r p : K → ℕ} (f : fit A r p)
    (c : K) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private def form (q : Score) (x : V) (y : W) := ∑ i, ∑ j, q i j * x i * y j

open Function

variable {Space : Type} [AddCommGroup Space] [IsNoetherian ℤ Space]

/- An injective endomorphism reaches a nonzero multiple of each point.
   Otherwise the missing direction gives an embedding of Space × ℤ into Space. -/
private theorem multiple {T : Module.End ℤ Space} (hT : Injective T) (y : Space) :
    ∃ (d : ℤ) (z : Space), d ≠ 0 ∧ T z = d • y := by
  by_contra fail
  let f : Space × ℤ →ₗ[ℤ] Space :=
    T.comp (LinearMap.fst ℤ Space ℤ) - (LinearMap.snd ℤ Space ℤ).smulRight y
  have inj : Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨z,d⟩ h
    change T z - d • y = 0 at h
    have e := sub_eq_zero.mp h
    have eq : d = 0 := by
      by_contra ne
      exact fail ⟨d,z,ne,e⟩
    subst d
    have ez : z = 0 := hT (by rw [e,zero_smul,map_zero])
    rw [ez]
    rfl
  have : Subsingleton ℤ := IsNoetherian.subsingleton_of_prod_injective f inj
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

private def columns (x : K → W) : Module.End ℤ W where
  toFun := fun z => ∑ i, z i • x i
  map_add' := by
    intro z w
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro r z
    change (∑ i, (r * z i) • x i) = r • ∑ i, z i • x i
    simp only [mul_smul, Finset.smul_sum]

private def read (q : Score) (x : V) : W →ₗ[ℤ] ℤ where
  toFun := form q x
  map_add' := by
    intro y z
    simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r y
    change form q x (r • y) = r * form q x y
    simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem full (g : K → W →ₗ[ℤ] ℤ) (x : K → W)
    (diag : ∀ i j, g i (x j) ≠ 0 ↔ j = i)
    (z : W) (zero : ∀ i, g i z = 0) : z = 0 := by
  have act (i : K) (v : W) : g i (columns x v) = v i * g i (x i) := by
    change g i (∑ j, v j • x j) = _
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
    · intro j _ ne
      have off : g i (x j) = 0 := by
        by_contra hn
        exact ne ((diag i j).mp hn)
      rw [map_smul, off, smul_zero]
    · simp
  have inj : Injective (columns x) := by
    intro a b he
    funext i
    exact mul_right_cancel₀ ((diag i i).mpr rfl) (by rw [← act, ← act, he])
  obtain ⟨d,v,nd,h⟩ := multiple inj z
  have hv : v = 0 := by
    funext i
    have e := act i v
    rw [h, map_smul, zero, smul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right ((diag i i).mpr rfl)
  rw [hv, map_zero] at h
  funext i
  have hi := congrFun h.symm i
  exact (mul_eq_zero.mp (show d * z i = 0 from hi)).resolve_left nd

private theorem separate (A : L → M) (B : L → N) (x : V) (y : W) (q : K → Score)
    (ok : ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : K,
      (form (q c) (run A x w) (runB B y w) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (bl : ∀ c : K, A (F c) = A D)
    (u v : W) (hu : ∀ a b, B U a b = B D a b + u a * v b) : False := by
  let base := run A x [D,D]
  let flag := run A x [D,U]
  let r := fun c => read (q c) base
  let mono := fun c => runB B y [F c,F c]
  have diag (i j : K) : r i (mono j) ≠ 0 ↔ j = i := by
    have e : base = run A x [F j,F j] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bl]
    change form (q i) base (runB B y [F j,F j]) ≠ 0 ↔ j = i
    rw [e,ok _ (by simp [F])]
    simp [F]
  have erased (c : K) : runB B y [F c,D] = 0 := by
    apply full r mono diag
    intro k
    have e : base = run A x [F c,D] := by simp only [base,run,List.foldl_cons,List.foldl_nil,bl]
    change form (q k) base (runB B y [F c,D]) = 0
    rw [e]
    by_contra hn
    have f := (ok _ (by simp [F,D]) k).mp hn D (by simp)
    simp at f
  have hit (c k : K) :
      dot v (runB B y [F c]) * read (q k) flag u ≠ 0 ↔ c = k := by
    have e : flag = run A x [F c,U] := by simp only [flag,run,List.foldl_cons,List.foldl_nil,bl]
    have a : runB B y [F c,U] = dot v (runB B y [F c]) • u := by
      have g := jump B none v u hu (runB B y [F c])
      change runB B y [F c,U] = runB B y [F c,D] + _ at g
      rw [g, erased c, zero_add]
      rfl
    have eq := ok [F c,U] (by simp [F,U]) k
    rw [← e,a] at eq
    change read (q k) flag (_ • u) ≠ 0 ↔ _ at eq
    rw [map_smul, smul_eq_mul] at eq
    simpa [F,U] using eq
  have si := (mul_ne_zero_iff.mp ((hit 0 0).mpr rfl)).1
  have sj := (mul_ne_zero_iff.mp ((hit 1 1).mpr rfl)).2
  exact (by decide : (0 : K) ≠ 1) ((hit 0 1).mp (mul_ne_zero si sj))

end BlankThree

open BlankThree

theorem OG.Sdb0a2d066ba33390e8537f49c3e9dd9f : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 193 + 63) % 220) 0
let d := fun c : Fin 3 => (z / 10^c.val) % 10
let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (A : L → M 2) (B : L → M 3) (x : V 2) (y : V 3) (C : Fin 3 → Fin 2 → Fin 3 → ℤ),
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 3 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 3, C c i j * run 2 A x w i * run 3 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,valid⟩
  obtain ⟨u,v,sw,_⟩ := hB
  apply separate A B x y C valid _ u v sw
  intro c
  apply eq_blank hA c
  revert c
  unfold table digit layout
  decide +kernel
