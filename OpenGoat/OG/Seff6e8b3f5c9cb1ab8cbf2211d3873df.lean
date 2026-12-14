import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Three monochromatic pairs force three independent tests in
   dimension four. Thus all mixed pairs occupy at most one common
   direction. A change of rank at most one in a single letter can
   send the two mixed pairs to their two required colours only if
   that direction has an observable image missing the changed
   colour. Doing this for all three changes is impossible. -/

namespace MixedPairs

abbrev K := Fin 3
abbrev W := Fin 4 → ℤ
abbrev Test := W →ₗ[ℤ] ℤ

def pure (f : K → Test) (i : K) (z : W) := ∀ j, f j z ≠ 0 ↔ i = j
def dead (f : K → Test) (z : W) := ∀ c, f c z = 0

private theorem squeeze (f : K → Test) (p : K → W) (diag : ∀ i, pure f i (p i))
    (h t : W) (dh : dead f h) (dt : dead f t) (l : Test) (lh : l h ≠ 0)
    (lt : l t = 0) : t = 0 := by
  by_contra nt
  let v : Option (Option K) → W
    | none => t
    | some none => h
    | some (some i) => p i
  have li : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have rel (q : Test) :
        g none * q t + (g (some none) * q h + ∑ i : K, g (some (some i)) * q (p i)) = 0 := by
      have e := congrArg q hg
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at e
      simp only [Fintype.sum_option] at e
      exact e
    have gc (i : K) : g (some (some i)) = 0 := by
      have e := rel (f i)
      have single : (∑ j : K, g (some (some j)) * f i (p j)) =
          g (some (some i)) * f i (p i) := by
        apply Finset.sum_eq_single i
        · intro j _ ne
          have a : f i (p j) = 0 := by
            by_contra hn
            exact ne ((diag j i).mp hn)
          rw [a,mul_zero]
        · simp
      rw [single,dt,dh,mul_zero,mul_zero,zero_add,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_right ((diag i i).mpr rfl)
    have gh : g (some none) = 0 := by
      have e := rel l
      simp only [lt,gc,mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right lh
    have gz : g none = 0 := by
      simp only [Fintype.sum_option,v,gc,gh,zero_smul,Finset.sum_const_zero,add_zero] at hg
      by_contra ne
      apply nt
      funext a
      have e := congrFun hg a
      exact (mul_eq_zero.mp (show g none * t a = 0 from e)).resolve_left ne
    intro i
    cases i with
    | none => exact gz
    | some j => cases j with
      | none => exact gh
      | some k => exact gc k
  have bad := li.fintype_card_le_finrank
  simp only [W,K,Module.finrank_pi,Fintype.card_option,Fintype.card_fin] at bad
  exact (by decide : ¬ (5 : ℕ) ≤ 4) bad

private theorem conflict (f g : K → Test) (a b u : W) (i j k : K) (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (da : dead f a) (db : dead f b) (s t : ℤ)
    (ga : pure g i (a + s • u)) (gb : pure g j (b + t • u))
    (kill : ∀ x, dead f x → g k x = 0 → x = 0) : False := by
  have zero : t • (a + s • u) - s • (b + t • u) = 0 := by
    apply kill
    · intro c
      simp only [map_sub,map_add,map_smul,smul_eq_mul,da c,db c]
      ring
    · have h1 : g k (a + s • u) = 0 := by
        by_contra hn
        exact ik ((ga k).mp hn)
      have h2 : g k (b + t • u) = 0 := by
        by_contra hn
        exact jk ((gb k).mp hn)
      simp only [map_sub,map_smul,h1,h2,smul_zero,sub_zero]
  have z : g i (b + t • u) = 0 := by
    by_contra hn
    exact ij ((gb i).mp hn).symm
  have e := congrArg (g i) zero
  simp only [map_sub,map_smul,smul_eq_mul,z,mul_zero,sub_zero,map_zero] at e
  have et := (mul_eq_zero.mp e).resolve_right ((ga i).mpr rfl)
  have last : pure g j b := by simpa [et] using gb
  have off : g k b = 0 := by
    by_contra hn
    exact jk ((last k).mp hn)
  exact (last j).mpr rfl (by rw [kill b db off,map_zero])

theorem impossible (f g : K → Test) (p : K → W) (diag : ∀ i, pure f i (p i))
    (mixed : ∀ i j k : K, i ≠ j → i ≠ k → j ≠ k →
      ∃ (a b u : W) (s t : ℤ), dead f a ∧ dead f b ∧
        pure g i (a + s • u) ∧ pure g j (b + t • u)) : False := by
  have vanish (k : K) (h : W) (dh : dead f h) : g k h = 0 := by
    by_contra hn
    obtain ⟨i,j,ij,ik,jk⟩ : ∃ i j : K, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      fin_cases k
      · exact ⟨1,2,by decide,by decide,by decide⟩
      · exact ⟨0,2,by decide,by decide,by decide⟩
      · exact ⟨0,1,by decide,by decide,by decide⟩
    obtain ⟨a,b,u,s,t,da,db,ga,gb⟩ := mixed i j k ij ik jk
    exact conflict f g a b u i j k ij ik jk da db s t ga gb
      (fun z dz => squeeze f p diag h z dh dz (g k) hn)
  obtain ⟨a,b,u,s,t,da,db,ga,gb⟩ := mixed 0 1 2 (by decide) (by decide) (by decide)
  have nx := (ga 0).mpr rfl
  have ny := (gb 1).mpr rfl
  simp only [map_add,map_smul,smul_eq_mul,vanish 0 a da,vanish 1 b db,zero_add] at nx ny
  apply (by decide : (1 : K) ≠ 0)
  apply (gb 0).mp
  rw [map_add,vanish 0 b db,zero_add,map_smul,smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero_iff.mp ny).1 (mul_ne_zero_iff.mp nx).2

abbrev L := Option K × Bool
abbrev F (i : K) : L := (some i,false)
abbrev G (i : K) : L := (some i,true)
abbrev D : L := (none,false)
abbrev U : L := (none,true)
abbrev V (n : ℕ) := Fin n → ℤ
abbrev M (n : ℕ) := Fin n → Fin n → ℤ
abbrev Form := Fin 2 → Fin 4 → ℤ

def act {n : ℕ} (T : M n) (x : V n) : V n := fun i => ∑ j, T i j * x j
def out (C : Form) (x : V 2) : Test where
  toFun := fun y => ∑ i, ∑ j, C i j * x i * y j
  map_add' := by
    intro y z
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      mul_left_comm _ _ _

def fit {n : ℕ} (A : L → M n) (r p : K → ℕ) :=
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private theorem invisible (A : L → M 2) {r p : K → ℕ} (h : fit A r p)
    (hr : ∀ i, r i = 0) (hp : ∀ i, p i = 0) (i : K) :
    A (F i) = A D ∧ A (G i) = A U := by
  obtain ⟨u,v,sw,hf⟩ := h
  obtain ⟨a,b,t,hb⟩ := hf i
  have eq : A (F i) = A D := by
    funext j k
    simpa [hr] using (hb j k).1
  refine ⟨eq,?_⟩
  funext j k
  change A (some i,true) j k = A (none,true) j k
  rw [sw,(hb j k).2]
  change A (some i,false) = A (none,false) at eq
  simp [eq,hr,hp]

private theorem direction (B : L → M 4) {r p : K → ℕ} (h : fit B r p) (k : K) :
    ∃ (u : W) (s : W → ℤ), ∀ y : W, act (B (G k)) y = act (B (F k)) y + s y • u := by
  obtain ⟨u,v,_,hc⟩ := h
  obtain ⟨a,b,t,eq⟩ := hc k
  let l := fun i => u i + ∑ m : Fin 2, if p k ≤ m.val ∧ m.val < r k then t m * a m i else 0
  let d := fun j => v j + ∑ m : Fin 2, if m.val < p k then t m * b m j else 0
  have jump (i j) : B (G k) i j = B (F k) i j + l i * d j := (eq i j).2
  refine ⟨l,fun y => ∑ j, d j * y j,?_⟩
  intro y
  funext i
  simp only [act,jump,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (∑ j, d j * y j)]

end MixedPairs

open MixedPairs

theorem OG.Seff6e8b3f5c9cb1ab8cbf2211d3873df : let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let z := ((List.range 1000).filter fun i => decide (i % 10 ≤ i / 10 % 10 ∧ i / 10 % 10 ≤ i / 100)).getD ((37 * 22 + 63) % 220) 0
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
¬ ∃ (A : L → M 2) (B : L → M 4) (x : V 2) (y : V 4) (C : Fin 3 → Fin 2 → Fin 4 → ℤ),
  fit 2 A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit 4 B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ i : Fin 2, ∑ j : Fin 4, C c i j * run 2 A x w i * run 4 B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro vec mat letters layout digit table fits reading
  rintro ⟨A,B,x,y,C,hA,hB,ok⟩
  have blind := invisible A hA (by unfold table digit layout; decide +kernel)
    (by unfold table digit layout; decide +kernel)
  let X := act (A D) x
  let Y := fun i => act (B (F i)) y
  let f := fun c => out (C c) (act (A D) X)
  let g := fun c => out (C c) (act (A U) X)
  let z := fun i j => act (B (F j)) (Y i)
  have both (i j k : K) : f k (z i j) ≠ 0 ↔ (i = k ∧ j = k) := by
    have e := ok [F i,F j] (by simp [F]) k
    simp only [reading,List.foldl_cons,List.foldl_nil,(blind i).1,(blind j).1] at e
    change f k (z i j) ≠ 0 ↔ ∀ e ∈ [F i,F j], e.2 = true ∨ e.1 = some k at e
    simpa [F] using e
  have hit (i j : K) : MixedPairs.pure g i (act (B (G j)) (Y i)) := by
    intro k
    have e := ok [F i,G j] (by simp [F,G]) k
    simp only [reading,List.foldl_cons,List.foldl_nil,(blind i).1,(blind j).2] at e
    change g k (act (B (G j)) (Y i)) ≠ 0 ↔ ∀ e ∈ [F i,G j], e.2 = true ∨ e.1 = some k at e
    simpa [F,G] using e
  have miss (i j : K) (ne : i ≠ j) : dead f (z i j) := by
    intro k
    by_contra hn
    obtain ⟨hi,hj⟩ := (both i j k).mp hn
    exact ne (hi.trans hj.symm)
  refine impossible f g (fun i => z i i) (fun i k => (both i i k).trans and_self_iff) ?_
  intro i j k _ ik jk
  obtain ⟨u,s,e⟩ := direction B hB k
  refine ⟨z i k,z j k,u,s (Y i),s (Y j),miss i k ik,miss j k jk,?_,?_⟩
  · unfold z
    rw [← e (Y i)]
    exact hit i k
  · unfold z
    rw [← e (Y j)]
    exact hit j k
