import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pi.Basic

/- In layout 660 a pair of proportional output rows can be excluded
   by words of length at most three. On the other reader the relevant
   rank-one switches use a common input functional. The tests force
   that functional to vanish twice. A blank switch on the first reader
   would then have to implement a diagonal matrix of rank two.
   The remaining dependence is scaled to an equality of three rows. -/
namespace Layout660

private abbrev I := Fin 3
private abbrev V := I → ℤ
private abbrev M := I → I → ℤ
private abbrev L := Option (Fin 3) × Bool

private def fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

private def run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x

private def out := fun (P : M) (x : V) (c : I) => ∑ i, P c i * x i

private def dep (P : M) := ∃ e : V, e ≠ 0 ∧ ∀ i : I, (∑ c : I, e c * P c i) = 0
private def left : I → ℕ := ![2,1,1]
private def right : I → ℕ := ![0,1,1]
private def pre : I → ℕ := ![2,0,0]
private def noneBefore : I → ℕ := fun _ => 0
private def test (A B : L → M) (x y : V) (P Q : M) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)


private abbrev F (c : I) : L := (some c,false)
private abbrev T (c : I) : L := (some c,true)
private abbrev D : L := (none,false)
private abbrev U : L := (none,true)
private def dot (v z : V) := ∑ i, v i * z i
private def delta (A : L → M) (l : Option I) (v : V) :=
  ∃ u : V, ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j

private lemma switched (A : L → M) (r p : I → ℕ) (h : fit A r p) :
    ∃ v, delta A none v ∧ ∀ c, p c = 0 → delta A (some c) v := by
  obtain ⟨u,v,b,f⟩ := h
  refine ⟨v,⟨u,b⟩,?_⟩
  intro c hc
  obtain ⟨a,t,k,e⟩ := f c
  refine ⟨fun i => u i + ∑ m : Fin 2, if p c ≤ m.val ∧ m.val < r c then
      k m * a m i else 0, fun i j => ?_⟩
  simpa [hc] using (e i j).2

private lemma jump (A : L → M) (l : Option I) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (z : V) :
    run A z [(l,true)] = run A z [(l,false)] + dot v z • u := by
  funext i
  simp only [run,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (∑ j, v j*z j)]

private lemma jump_out (A : L → M) (l : Option I) (v u : V)
    (h : ∀ i j, A (l,true) i j = A (l,false) i j + u i*v j) (P : M) (z : V) (i : I) :
    out P (run A z [(l,true)]) i =
    out P (run A z [(l,false)]) i + dot v z * out P u i := by
  rw [jump A l v u h]
  simp only [out,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

private lemma exchange (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q) :
    test B A y x Q P := by
  intro w hw c
  rw [mul_comm]
  exact ok w hw c

private lemma equal_out (Q : M) (z : V) {i j : I} (e : Q i = Q j) :
    out Q z i = out Q z j := by simp only [out,e]

private lemma off (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (i j : I) (ne : i ≠ j) (eq : Q i = Q j)
    (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
    (hi : ∀ e ∈ w, e.2 = true ∨ e.1 = some i) (mem : F i ∈ w) :
    out P (run A x w) j = 0 := by
  have n := (mul_ne_zero_iff.mp ((ok w hw i).mpr hi)).2
  rw [equal_out _ _ eq] at n
  by_contra hn
  have h := (ok w hw j).mp (mul_ne_zero hn n) (F i) mem
  exact ne (Option.some.inj (h.resolve_left (by simp)))

private lemma erased (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (i j : I) (ne : i ≠ j) (eq : Q i = Q j) (v : V) (d : delta A (some i) v) :
    dot v (run A x [F i]) = 0 ∧ dot v (run A x [F i,U]) = 0 := by
  obtain ⟨u,hu⟩ := d
  have hit := (mul_ne_zero_iff.mp ((ok [T i] (by simp [T]) j).mpr (by simp [T]))).1
  have die := off A B x y P Q ok i j ne eq
  have live : out P u j ≠ 0 := by
    intro hz
    have q := jump_out A (some i) v u hu P x j
    rw [hz,mul_zero,add_zero,die [F i] (by simp [F]) (by simp [F]) (by simp)] at q
    exact hit q
  have zero (z : V) (a : out P (run A z [F i]) j = 0)
      (b : out P (run A z [T i]) j = 0) : dot v z = 0 := by
    have q := jump_out A (some i) v u hu P z j
    change out P (run A z [T i]) j = out P (run A z [F i]) j + _ at q
    rw [a,b,zero_add] at q
    exact (mul_eq_zero.mp q.symm).resolve_right live
  exact ⟨zero _ (die [F i,F i] (by simp [F]) (by simp [F]) (by simp))
      (die [F i,T i] (by simp [F,T]) (by simp [F,T]) (by simp)),
    zero _ (die [F i,U,F i] (by simp [F,U]) (by simp [F,U]) (by simp))
      (die [F i,U,T i] (by simp [F,U,T]) (by simp [F,U,T]) (by simp))⟩



private lemma trailing (B : L → M) (Q : M) (z u : V) (k r : I) (a : ℤ) :
    out Q (run B (z + a • u) [F k]) r =
    out Q (run B z [F k]) r + a * out Q (run B u [F k]) r := by
  have help : run B (z + a • u) [F k] = run B z [F k] + a • run B u [F k] := by
    funext l
    simp only [run,List.foldl_cons,List.foldl_nil,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [help]
  simp only [out,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma entry (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (i j k r : I) (ne : i ≠ j) (eq : Q i = Q j) (qr : Q i = Q r)
    (v : V) (dn : delta A none v) (di : delta A (some i) v) (dk : delta A (some k) v)
    (w u : V) (hu : ∀ a b, B U a b = B D a b + u a*w b) :
    dot w (run B y [F i]) * out Q (run B u [F k]) r ≠ 0 ↔ k = i := by
  obtain ⟨e1,e2⟩ := erased A B x y P Q ok i j ne eq v di
  obtain ⟨p,hp⟩ := dn
  obtain ⟨q,hq⟩ := dk
  have ed : run A x [F i,D] = run A x [F i,U] := by
    change run A (run A x [F i]) [(none,false)] = run A (run A x [F i]) [(none,true)]
    rw [jump A none v p hp,e1,zero_smul,add_zero]
  have et : run A x [F i,U,F k] = run A x [F i,U,T k] := by
    change run A (run A x [F i,U]) [(some k,false)] = run A (run A x [F i,U]) [(some k,true)]
    rw [jump A (some k) v q hq,e2,zero_smul,add_zero]
  have n := (mul_ne_zero_iff.mp ((ok [F i,U,T k] (by simp [F,U,T]) i).mpr (by simp [F,U,T]))).1
  rw [← et] at n
  have nd : out P (run A x [F i,D,F k]) i ≠ 0 := by
    change out P (run A (run A x [F i,D]) [F k]) i ≠ 0
    rw [ed]
    exact n
  have dead : out Q (run B y [F i,D,F k]) i = 0 := by
    by_contra b
    have h := (ok [F i,D,F k] (by simp [F,D]) i).mp (mul_ne_zero nd b) D (by simp)
    simp at h
  have live := ok [F i,U,F k] (by simp [F,U]) i
  rw [mul_ne_zero_iff,and_iff_right n] at live
  have val : out Q (run B y [F i,U,F k]) i =
      dot w (run B y [F i]) * out Q (run B u [F k]) r := by
    change out Q (run B (run B (run B y [F i]) [(none,true)]) [F k]) i = _
    rw [jump B none w u hu,trailing,← equal_out _ _ qr]
    exact (congrArg (fun z => z + dot w (run B y [F i]) * out Q (run B u [F k]) i) dead).trans
      (zero_add _)
  rw [← val,live]
  simp [F,U]

private lemma exclude (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (i j : I) (ne : i ≠ j) (eq : Q i = Q j)
    (v : V) (dn : delta A none v) (di : delta A (some i) v) (dj : delta A (some j) v)
    (w : V) (db : delta B none w) : False := by
  obtain ⟨u,hu⟩ := db
  have a := (mul_ne_zero_iff.mp ((entry A B x y P Q ok i j i i ne eq rfl v dn di di w u hu).mpr rfl)).1
  have b := (mul_ne_zero_iff.mp ((entry A B x y P Q ok j i j i ne.symm eq.symm eq.symm v dn dj dj w u hu).mpr rfl)).2
  exact ne.symm ((entry A B x y P Q ok i j j i ne eq rfl v dn di dj w u hu).mp (mul_ne_zero a b))


private theorem eq_blank {A : L → M} {r : I → ℕ} (f : fit A r noneBefore)
    (c : I) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1


private lemma initial (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (j : I) (ne : (0 : I) ≠ j) (eq : Q 0 = Q j) (b : fit B right noneBefore)
    (v : V) (dn : delta A none v) : False := by
  obtain ⟨u,hu⟩ := dn
  have eb (z : V) : run B z [D] = run B z [F 0] := by
    have e : B (F 0) = B D := eq_blank b 0 rfl
    simp only [run,List.foldl_cons,List.foldl_nil,e]
  have first : out Q (run B y [D]) 0 ≠ 0 := by
    rw [eb]
    exact (mul_ne_zero_iff.mp ((ok [F 0] (by simp [F]) 0).mpr (by simp [F]))).2
  have second : out Q (run B y [F 0,D]) 0 ≠ 0 := by
    change out Q (run B (run B y [F 0]) [D]) 0 ≠ 0
    rw [eb]
    exact (mul_ne_zero_iff.mp ((ok [F 0,F 0] (by simp [F]) 0).mpr (by simp [F]))).2
  have kill (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1) (mem : D ∈ w)
      (c : I) (live : out Q (run B y w) c ≠ 0) : out P (run A x w) c = 0 := by
    by_contra n
    have h := (ok w hw c).mp (mul_ne_zero n live) D mem
    simp at h
  have a := kill [D] (by simp [D]) (by simp) j ((equal_out Q _ eq) ▸ first)
  have f := kill [F 0,D] (by simp [F,D]) (by simp) 0 second
  have g := kill [F 0,D] (by simp [F,D]) (by simp) j ((equal_out Q _ eq) ▸ second)
  have h := off A B x y P Q ok 0 j ne eq [F 0,U] (by simp [F,U]) (by simp [F,U]) (by simp)
  have live := (mul_ne_zero_iff.mp ((ok [U] (by simp [U]) j).mpr (by simp [U]))).1
  have live' := (mul_ne_zero_iff.mp ((ok [F 0,U] (by simp [F,U]) 0).mpr (by simp [F,U]))).1
  have t := jump_out A none v u hu P x j
  have r := jump_out A none v u hu P (run A x [F 0]) 0
  have s := jump_out A none v u hu P (run A x [F 0]) j
  change out P (run A x [U]) j = out P (run A x [D]) j + _ at t
  change out P (run A x [F 0,U]) 0 = out P (run A x [F 0,D]) 0 + _ at r
  change out P (run A x [F 0,U]) j = out P (run A x [F 0,D]) j + _ at s
  rw [t,a,zero_add] at live
  rw [r,f,zero_add] at live'
  rw [h,g,zero_add] at s
  exact mul_ne_zero (mul_ne_zero_iff.mp live').1 (mul_ne_zero_iff.mp live).2 s.symm


private def normal (P : M) := P 1 = P 0 ∨ P 1 = P 2 ∨ P 0 = P 2 ∨ P 1 = P 0 + P 2

private theorem relation (P : M) (e z : V) (eq : ∀ i : I, (∑ c : I, e c * P c i) = 0) :
    e 0 * out P z 0 + e 1 * out P z 1 + e 2 * out P z 2 = 0 := by
  have r : (∑ c : I, e c * out P z c) = 0 := by
    simp only [out, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_mul,eq i,zero_mul]
  simpa only [Fin.sum_univ_three] using r

private theorem scale_test (A B : L → M) (x y : V) (P Q : M) (ok : test A B x y P Q)
    (u : V) (nz : ∀ i, u i ≠ 0) :
    test A B x y (fun c i => u c * P c i) Q := by
  intro w hw c
  have sc (z : V) : out (fun c i => u c * P c i) z c = u c * out P z c := by
    simp only [out, Finset.mul_sum,mul_assoc]
  rw [sc, mul_assoc, mul_ne_zero_iff, and_iff_right (nz c)]
  exact ok w hw c

private theorem normalize (A B : L → M) (x y : V) (P Q : M)
    (ok : test A B x y P Q) (depP : dep P) :
    ∃ R : M, normal R ∧ test A B x y R Q := by
  obtain ⟨e,ne,eq⟩ := depP
  have live (c : I) : out P x c ≠ 0 :=
    (mul_ne_zero_iff.mp ((ok [] (by decide) c).mpr (by simp))).1
  by_cases z : e 1 = 0
  · have nz (a : e 0 = 0) (b : e 2 = 0) : False := by
      apply ne
      funext i
      fin_cases i
      · exact a
      · exact z
      · exact b
    have r := relation P e x eq
    rw [z,zero_mul,add_zero] at r
    have n0 : e 0 ≠ 0 := by
      intro a
      rw [a,zero_mul,zero_add] at r
      exact nz a ((mul_eq_zero.mp r).resolve_right (live 2))
    have n2 : e 2 ≠ 0 := by
      intro b
      rw [b,zero_mul,add_zero] at r
      exact mul_ne_zero n0 (live 0) r
    let u : V := ![e 0,1,-e 2]
    have pos : ∀ i, u i ≠ 0 := by
      intro i
      fin_cases i
      · exact n0
      · exact one_ne_zero
      · exact neg_ne_zero.mpr n2
    refine ⟨_,Or.inr (Or.inr (Or.inl ?_)),scale_test A B x y P Q ok u pos⟩
    funext i
    change e 0 * P 0 i = -e 2 * P 2 i
    have h := eq i
    rw [Fin.sum_univ_three,z,zero_mul,add_zero] at h
    rw [neg_mul]
    omega
  have mid : e 1 ≠ 0 := z
  have outer (h0 : e 0 = 0) (h2 : e 2 = 0) : False := by
    have r := relation P e x eq
    rw [h0,h2,zero_mul,zero_mul,zero_add,add_zero] at r
    exact mul_ne_zero mid (live 1) r
  let u : V := ![if e 0 = 0 then 1 else -e 0, e 1, if e 2 = 0 then 1 else -e 2]
  have pos : ∀ i, u i ≠ 0 := by
    intro i
    fin_cases i
    · change (if e 0 = 0 then 1 else -e 0) ≠ 0
      split
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (by assumption)
    · exact mid
    · change (if e 2 = 0 then 1 else -e 2) ≠ 0
      split
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (by assumption)
  let R : M := fun c i => u c * P c i
  refine ⟨R,?_,scale_test A B x y P Q ok u pos⟩
  have r (i : I) : e 1 * P 1 i = -e 0 * P 0 i + -e 2 * P 2 i := by
    have h := eq i
    simp only [Fin.sum_univ_three] at h
    rw [neg_mul, neg_mul]
    omega
  by_cases h0 : e 0 = 0
  · have h2 := outer h0
    right; left
    funext i
    change e 1 * P 1 i = (if e 2 = 0 then 1 else -e 2) * P 2 i
    rw [r,ite_eq_right h2,h0,neg_zero,zero_mul,zero_add]
  by_cases h2 : e 2 = 0
  · left
    funext i
    change e 1 * P 1 i = (if e 0 = 0 then 1 else -e 0) * P 0 i
    rw [r,ite_eq_right h0,h2,neg_zero,zero_mul,add_zero]
  right; right; right
  funext i
  change e 1 * P 1 i = (if e 0 = 0 then 1 else -e 0) * P 0 i +
    (if e 2 = 0 then 1 else -e 2) * P 2 i
  rw [ite_eq_right h0, ite_eq_right h2,r]




/- A scalar output changes by a product of an input-prefix scalar and
   an output-suffix scalar when a letter is changed by a rank-one map. -/
private def Shift (A : L → M) (l r : L) (u v : V) :=
  ∀ i j, A r i j = A l i j + u i*v j

private structure Switches (A : L → M) (d h : L) where
  U : V
  V0 : V
  W : V
  m : V
  n : V
  M1 : V
  M2 : V
  l : V
  r : V
  l1 : V
  r1 : V
  blank : Shift A d h U V0
  zero : Shift A (F 0) (T 0) U W
  one : Shift A (F 1) (T 1) m V0
  two : Shift A (F 2) (T 2) n V0
  low1 : Shift A d (F 1) M1 l
  low2 : Shift A d (F 2) M2 r
  high1 : Shift A h (T 1) M1 l1
  high2 : Shift A h (T 2) M2 r1

private theorem switches (A : L → M) (r p : I → ℕ) (f : fit A r p)
    (mid : r 1 = 1) (last : r 2 = 1) (z : p 0 = r 0) (a : p 1 = 0) (b : p 2 = 0) :
    Nonempty (Switches A D U) := by
  obtain ⟨u,v,bk,H⟩ := f
  obtain ⟨_,w,k0,s0⟩ := H 0
  obtain ⟨m,l,k1,s1⟩ := H 1
  obtain ⟨n,t,k2,s2⟩ := H 2
  have one (i j) : A (T 1) i j = A (F 1) i j + (u i+k1 0*m 0 i)*v j := by
    simpa [mid,a,Fin.sum_univ_two] using (s1 i j).2
  have two (i j) : A (T 2) i j = A (F 2) i j + (u i+k2 0*n 0 i)*v j := by
    simpa [last,b,Fin.sum_univ_two] using (s2 i j).2
  have lo (i j) : A (F 1) i j = A D i j + m 0 i*l 0 j := by
    simpa [mid,Fin.sum_univ_two] using (s1 i j).1
  have hi (i j) : A (F 2) i j = A D i j + n 0 i*t 0 j := by
    simpa [last,Fin.sum_univ_two] using (s2 i j).1
  refine ⟨⟨u,v,(fun j => v j + ∑ k : Fin 2, if k.val < p 0 then k0 k*w k j else 0),
    (fun i => u i+k1 0*m 0 i),(fun i => u i+k2 0*n 0 i),m 0,n 0,l 0,t 0,
    (fun j => l 0 j + k1 0*v j),(fun j => t 0 j + k2 0*v j),
    bk,?_,one,two,lo,hi,?_,?_⟩⟩
  · intro i j
    have no (k : Fin 2) : ¬ (p 0 ≤ k.val ∧ k.val < r 0) := by omega
    simpa only [no,ite_false,Finset.sum_const_zero,add_zero] using (s0 i j).2
  · intro i j
    have e : A U i j = A D i j + u i*v j := bk i j
    rw [one,e,lo]
    ring
  · intro i j
    have e : A U i j = A D i j + u i*v j := bk i j
    rw [two,e,hi]
    ring

private theorem rightBlank {B : L → M} (b : fit B right noneBefore) :
    B D = B (F 0) ∧ B U = B (T 0) := by
  have f : B (F 0) = B D := eq_blank b 0 rfl
  refine ⟨f.symm,?_⟩
  obtain ⟨u,v,h,g⟩ := b
  obtain ⟨m,t,k,s⟩ := g 0
  funext i j
  have e : B U i j = B D i j + u i*v j := h i j
  have hh : B (T 0) i j = B (F 0) i j + u i*v j := by
    simpa [show right 0 = 0 from rfl,noneBefore] using (s i j).2
  rw [e,hh,f]

private theorem bSwitch (B : L → M) (b : fit B right noneBefore) :
    Nonempty (Switches B (F 0) (T 0)) := by
  obtain ⟨s⟩ := switches B right noneBefore b rfl rfl rfl rfl rfl
  obtain ⟨g,h⟩ := rightBlank b
  obtain ⟨u,v,w,m,n,t,r,l1,l2,h1,h2,blank,zero,one,two,lo,hi,up,down⟩ := s
  unfold Shift at blank lo hi up down
  rw [g,h] at blank
  rw [g] at lo hi
  rw [h] at up down
  exact ⟨⟨u,v,w,m,n,t,r,l1,l2,h1,h2,blank,zero,one,two,lo,hi,up,down⟩⟩


private lemma propagate (A : L → M) (z u : V) (post : List L) (a : ℤ) :
    run A (z + a • u) post = run A z post + a • run A u post := by
  induction post generalizing z u with
  | nil => rfl
  | cons e t ih =>
    change run A (run A (z+a • u) [e]) t = run A (run A z [e]) t + a • run A (run A u [e]) t
    rw [← ih]
    congr 1
    funext l
    simp only [run,List.foldl_cons,List.foldl_nil,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def lit (A : L → M) (x : V) (P : M) (w : List L) (i : I) :=
  out P (run A x w) i ≠ 0

private def toggle (x y p q : Prop) : Prop :=
  (¬x → ¬y → p → q → False) ∧ (x → ¬y → ¬p → False) ∧
  (x → ¬y → ¬q → False) ∧ (¬x → y → ¬p → False) ∧ (¬x → y → ¬q → False)

private theorem bits (x y p q : ℤ) (e : y = x + q*p) :
    toggle (x≠0) (y≠0) (p≠0) (q≠0) := by
  simp only [toggle,ne_eq,not_not]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d
    rw [a,b,zero_add] at e
    exact mul_ne_zero d c e.symm
  · intro a b c
    rw [b,c,mul_zero,add_zero] at e
    exact a e.symm
  · intro a b c
    rw [b,c,zero_mul,add_zero] at e
    exact a e.symm
  · intro a b c
    rw [c,mul_zero,add_zero,a] at e
    exact b e
  · intro a b c
    rw [c,zero_mul,add_zero,a] at e
    exact b e

private theorem rel {A : L → M} {l r : L} {u v : V} (h : Shift A l r u v)
    (x : V) (P : M) (s t : List L) (i : I) :
    toggle (lit A x P (s ++ l :: t) i) (lit A x P (s ++ r :: t) i)
      (lit A u P t i) (dot v (run A x s) ≠ 0) := by
  unfold Shift at h
  apply bits
  have move (e : L) : run A x (s ++ e :: t) = run A (run A (run A x s) [e]) t := by
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have jump' (z : V) : run A z [r] = run A z [l] + dot v z • u := by
    funext j
    simp only [run,List.foldl_cons,List.foldl_nil,h,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (∑ i, v i*z i)]
  rw [move,move,jump',propagate]
  simp only [out,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem three (A : L → M) (x : V) (P : M) (d : P 1 = P 0 + P 2)
    (w : List L) :
    (lit A x P w 0 → ¬ lit A x P w 1 → ¬ lit A x P w 2 → False) ∧
    (¬ lit A x P w 0 → lit A x P w 1 → ¬ lit A x P w 2 → False) ∧
    (¬ lit A x P w 0 → ¬ lit A x P w 1 → lit A x P w 2 → False) := by
  have h : out P (run A x w) 1 = out P (run A x w) 0 + out P (run A x w) 2 := by
    simp [out,d,add_mul,Finset.sum_add_distrib]
  simp only [lit,ne_eq,not_not,h]
  omega

private def clean (w : List L) (i : I) := w.all fun e => e.2 || e.1 == some i
private def can (w : List L) := w.map fun e => (some (e.1.getD 0), e.2)
private theorem obs (A B : L → M) (x y : V) (P Q : M) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (w : List L) (i : I)
    (hw : decide ((w.filter fun e => e.1.isNone).length ≤ 1) = true) :
    (lit A x P w i ∧ lit B y Q (can w) i) ↔ clean w i = true := by
  have eq : run B y (can w) = run B y w := by
    obtain ⟨f,t⟩ := rightBlank b
    have e (a : L) : B (some (a.1.getD 0),a.2) = B a := by
      rcases a with ⟨_|c,k⟩
      · cases k
        · exact f.symm
        · exact t.symm
      · rfl
    simp only [can,run,List.foldl_map,e]
  unfold lit
  rw [eq,← mul_ne_zero_iff,ok w (of_decide_eq_true hw)]
  simp [clean]

private theorem noPair {u v : Prop} {z : Bool} (h : (u ∧ v) ↔ z = true)
    (e : z = false) : u → v → False :=
  fun a b => Bool.noConfusion (e.symm.trans (h.mp ⟨a,b⟩))

private theorem revToggle {x y p q : Prop} (h : toggle x y p q) : toggle y x p q :=
  ⟨fun a b => h.1 b a,fun a b => h.2.2.2.1 b a,fun a b => h.2.2.2.2 b a,
    fun a b => h.2.1 b a,fun a b => h.2.2.1 b a⟩

/- The two letters of colour zero look exactly like the two blanks to
   the right reader.  On the left they have a common update column u.
   The following argument uses only words of length at most three. -/
set_option maxHeartbeats 600000 in
private theorem q_side (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left pre) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (depQ : Q 1 = Q 0 + Q 2) : False := by
  obtain ⟨u,v,blank,cols⟩ := a
  obtain ⟨r,s,h,hh⟩ := cols 0
  let w : V := fun j => v j + ∑ k : Fin 2, if k.val < pre 0 then h k * s k j else 0
  have red (i j : I) : A (T 0) i j = A (F 0) i j + u i * w j := by
    have impossible (k : Fin 2) : ¬ (pre 0 ≤ k.val ∧ k.val < left 0) := by
      change ¬ (2 ≤ k.val ∧ k.val < 2)
      omega
    simpa [impossible, w, T, F] using (hh i j).2
  have bf : B D = B (F 0) := (eq_blank b 0 rfl).symm
  have bt : B U = B (T 0) := by
    obtain ⟨u',v',bb,cols'⟩ := b
    obtain ⟨r',s',h',hh'⟩ := cols' 0
    funext i j
    have e : B (T 0) i j = B (F 0) i j + u' i * v' j := by
      simpa [show right 0 = 0 from rfl, noneBefore,T,F] using (hh' i j).2
    rw [e,← bf]
    exact bb i j
  have side (z : V) (q : out Q z 0 ≠ 0) : out Q z 1 ≠ 0 ∨ out Q z 2 ≠ 0 := by
    have e : out Q z 1 = out Q z 0 + out Q z 2 := by
      simp only [out,depQ,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    by_cases hz : out Q z 2 = 0
    · left
      rw [e,hz,add_zero]
      exact q
    · exact Or.inr hz
  have kill (p : List L) (hp : (p.filter fun e => e.1.isNone).length ≤ 1) (i : I)
      (bad : ¬ ∀ e ∈ p, e.2 = true ∨ e.1 = some i) (q : out Q (run B y p) i ≠ 0) :
      out P (run A x p) i = 0 := by
    by_contra n
    exact bad ((ok p hp i).mp (mul_ne_zero n q))
  let pure (p : List L) := (p.filter fun e => e.1.isNone).length = 0 ∧
    F 0 ∈ p ∧ ∀ e ∈ p, e.2 = true ∨ e.1 = some 0
  let seen (t : V) (i : I) :=
    out Q (run B t [F 0]) i ≠ 0 ∨ out Q (run B t [T 0]) i ≠ 0
  have one : pure [F 0] := by simp [pure,F]
  have two : pure [F 0,F 0] := by simp [pure,F]
  have alt : pure [F 0,T 0] := by simp [pure,F,T]
  have vis (p : List L) (hp : pure p) :
      out Q (run B (run B y p) [F 0]) 0 ≠ 0 ∧
      out Q (run B (run B y p) [T 0]) 0 ≠ 0 ∧
      dot v (run A x p) ≠ 0 ∧ out P u 0 ≠ 0 := by
    obtain ⟨hl,_,hc⟩ := hp
    have live (l : L) (q : l.2 = true ∨ l.1 = some 0) :
        out P (run A (run A x p) [l]) 0 ≠ 0 ∧ out Q (run B (run B y p) [l]) 0 ≠ 0 := by
      have lim : ((p ++ [l]).filter fun e => e.1.isNone).length ≤ 1 := by
        simp only [List.filter_append,List.length_append,hl,zero_add]
        cases he : l.1.isNone <;> simp [he]
      have e := mul_ne_zero_iff.mp ((ok (p ++ [l]) lim 0).mpr (by
        intro e he
        rcases List.mem_append.mp he with h₁|h₂
        · exact hc _ h₁
        · exact (List.mem_singleton.mp h₂).symm ▸ q))
      simpa only [run,List.foldl_append] using e
    have q := (live (F 0) (Or.inr rfl)).2
    have z : out P (run A (run A x p) [D]) 0 = 0 := by
      have f := kill (p ++ [D]) (by simp [List.filter_append,hl,D]) 0 (by
        intro hf
        have hhf := hf D (by simp)
        simp at hhf) (by
          simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,bf] using q)
      simpa only [run,List.foldl_append] using f
    have l := (live U (Or.inl rfl)).1
    have e := jump_out A none v u blank P (run A x p) 0
    change out P (run A (run A x p) [U]) 0 = out P (run A (run A x p) [D]) 0 + _ at e
    rw [e,z,zero_add] at l
    exact ⟨q,(live (T 0) (Or.inl rfl)).2,mul_ne_zero_iff.mp l⟩
  have start (i : I) (hi : i ≠ 0) (q : out Q (run B y [F 0]) i ≠ 0) :
      out P u i ≠ 0 := by
    have z := kill [F 0] (by simp [F]) i (by
      intro g
      have g' := g (F 0) (by simp)
      exact hi (Option.some.inj (g'.resolve_left (by simp))).symm) q
    have l := (mul_ne_zero_iff.mp ((ok [T 0] (by simp [T]) i).mpr (by simp [T]))).1
    have e := jump_out A (some 0) w u red P x i
    change out P (run A x [T 0]) i = out P (run A x [F 0]) i + _ at e
    rw [e,z,zero_add] at l
    exact (mul_ne_zero_iff.mp l).2
  have n0 := (vis _ one).2.2.2
  -- If the other side colour j sees the update column, it cannot
  -- account for both branches. Colour i must occur on at least one.
  have force (i j : I) (hi : i ≠ 0) (hj : j ≠ 0)
      (cover : ∀ t : V, out Q t 0 ≠ 0 → out Q t i ≠ 0 ∨ out Q t j ≠ 0)
      (nj : out P u j ≠ 0) :
      out P u i ≠ 0 ∧ out Q (run B y [F 0,T 0,T 0]) i = 0 := by
    have reach (p : List L) (hp : pure p) : seen (run B y p) i := by
      obtain ⟨q,r',nv,_⟩ := vis p hp
      rcases cover _ q with yes|qj
      · exact Or.inl yes
      rcases cover _ r' with yes|rj
      · exact Or.inr yes
      obtain ⟨hl,hm,_⟩ := hp
      have dead (l : L) (q' : out Q (run B (run B y p) [l]) j ≠ 0) :
          out P (run A (run A x p) [l]) j = 0 := by
        have lim : ((p ++ [l]).filter fun e => e.1.isNone).length ≤ 1 := by
          simp only [List.filter_append,List.length_append,hl,zero_add]
          cases he : l.1.isNone <;> simp [he]
        have f := kill (p ++ [l]) lim j (by
          intro h'
          have h'' := h' (F 0) (List.mem_append.mpr (Or.inl hm))
          exact hj (Option.some.inj (h''.resolve_left (by simp))).symm)
          (by simpa only [run,List.foldl_append] using q')
        simpa only [run,List.foldl_append] using f
      have zd := dead D (by simpa only [run,List.foldl_cons,List.foldl_nil,bf] using qj)
      have zu := dead U (by simpa only [run,List.foldl_cons,List.foldl_nil,bt] using rj)
      have e := jump_out A none v u blank P (run A x p) j
      change out P (run A (run A x p) [U]) j =
        out P (run A (run A x p) [D]) j + _ at e
      rw [zd,zu,zero_add] at e
      exact False.elim (mul_ne_zero nv nj e.symm)
    -- After a kept blank the last switch has zero coefficient,
    -- because both tests at colour zero vanish.
    have gone (p : List L) (hp : (p.filter fun e => e.1.isNone).length = 0)
        (hp' : pure (p ++ [F 0])) :
        out P (run A (run A (run A x p) [D]) [T 0]) i = 0 := by
      have vv := vis _ hp'
      have rr := reach _ hp'
      have dead (l : L) (hl : l.1.isNone = false) (k : I)
          (q : out Q (run B (run B y (p ++ [F 0])) [l]) k ≠ 0) :
          out P (run A (run A (run A x p) [D]) [l]) k = 0 := by
        have h' := kill (p ++ [D,l]) (by simp [List.filter_append,hp,D,hl]) k (by
          intro g
          have gg := g D (by simp)
          simp at gg) (by
            simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,bf] using q)
        simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using h'
      have r0 := dead (F 0) rfl 0 vv.1
      have s0 := dead (T 0) rfl 0 vv.2.1
      have e := jump_out A (some 0) w u red P (run A (run A x p) [D]) 0
      change out P (run A (run A (run A x p) [D]) [T 0]) 0 =
        out P (run A (run A (run A x p) [D]) [F 0]) 0 + _ at e
      rw [s0,r0,zero_add] at e
      have hzero := (mul_eq_zero.mp e.symm).resolve_right n0
      rcases rr with rr|rr
      · have d := dead (F 0) rfl i rr
        have e' := jump_out A (some 0) w u red P (run A (run A x p) [D]) i
        change out P (run A (run A (run A x p) [D]) [T 0]) i =
          out P (run A (run A (run A x p) [D]) [F 0]) i + _ at e'
        rw [e',d,hzero,zero_mul,add_zero]
      · exact dead (T 0) rfl i rr
    have after (z : V) :
        out P (run A (run A z [U]) [T 0]) i =
        out P (run A (run A z [D]) [T 0]) i + dot v z * out P (run A u [T 0]) i := by
      have e : run A z [U] = run A z [D] + dot v z • u := jump A none v u blank z
      rw [e]
      exact trailing (fun _ => A (T 0)) P (run A z [D]) u 0 i (dot v z)
    have base := (mul_ne_zero_iff.mp
      ((ok [U,T 0] (by simp [U,T]) i).mpr (by simp [U,T]))).1
    have d0 : out P (run A (run A x [D]) [T 0]) i = 0 :=
      gone [] rfl one
    change out P (run A (run A x [U]) [T 0]) i ≠ 0 at base
    rw [after,d0,zero_add] at base
    have d1 := gone [F 0] (by simp [F]) two
    have nonzero : out P (run A (run A (run A x [F 0]) [U]) [T 0]) i ≠ 0 := by
      rw [after,d1,zero_add]
      exact mul_ne_zero (vis _ one).2.2.1 (mul_ne_zero_iff.mp base).2
    have die (l : L) (hl : l.1.isNone = false)
        (q : out Q (run B (run B y [F 0,T 0]) [l]) i ≠ 0) :
        out P (run A (run A (run A x [F 0]) [U]) [l]) i = 0 := by
      have f := kill [F 0,U,l] (by simp [F,U,hl]) i (by
        intro g
        have gg := g (F 0) (by simp)
        exact hi (Option.some.inj (gg.resolve_left (by simp))).symm)
        (by simpa only [run,List.foldl_cons,List.foldl_nil,bt] using q)
      exact f
    have last : out Q (run B y [F 0,T 0,T 0]) i = 0 := by
      by_contra q
      exact nonzero (die (T 0) rfl q)
    refine ⟨?_,last⟩
    intro hz
    rcases reach _ alt with seenF|seenT
    · have d := die (F 0) rfl seenF
      have e := jump_out A (some 0) w u red P (run A (run A x [F 0]) [U]) i
      change out P (run A (run A (run A x [F 0]) [U]) [T 0]) i =
        out P (run A (run A (run A x [F 0]) [U]) [F 0]) i + _ at e
      rw [d,hz,mul_zero,add_zero] at e
      exact nonzero e
    · exact seenT last
  have f1 := force 1 2 (by decide) (by decide) side
  have f2 := force 2 1 (by decide) (by decide) (fun z hz => (side z hz).symm)
  have both : out P u 1 ≠ 0 ∧ out P u 2 ≠ 0 := by
    have q := (mul_ne_zero_iff.mp ((ok [F 0] (by simp [F]) 0).mpr (by simp [F]))).2
    rcases side _ q with h1|h2
    · have s1 := start 1 (by decide) h1
      exact ⟨s1,(f2 s1).1⟩
    · have s2 := start 2 (by decide) h2
      exact ⟨(f1 s2).1,s2⟩
  rcases side _ (vis _ alt).2.1 with h1|h2
  · exact h1 (f1 both.2).2
  · exact h2 (f2 both.1).2


private theorem unitC {p : Prop} (x : p) : ¬ p → False := fun h => h x

/- The following proof uses an explicit propositional derivation.
   Each h is a clause, written as a function taking the contrary
   literals to False. Each v is a consequence by unit propagation.
   No solver, oracle, or native evaluation is used by Lean. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16000 in
private theorem p_side (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left pre) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (depP : P 1 = P 0 + P 2) : False := by
  obtain ⟨sa⟩ := switches A left pre a rfl rfl rfl rfl rfl
  obtain ⟨sb⟩ := bSwitch B b
  have h0 := (three A x P depP [F 0]).1
  have h3 := unitC ((obs A B x y P Q b ok [F 0] 0 rfl).mpr rfl).1
  have h4 := unitC ((obs A B x y P Q b ok [F 0] 0 rfl).mpr rfl).2
  have h5 := noPair (obs A B x y P Q b ok [F 0] 1 rfl) rfl
  have h6 := noPair (obs A B x y P Q b ok [F 0] 2 rfl) rfl
  have h7 := unitC ((obs A B x y P Q b ok [F 2] 2 rfl).mpr rfl).1
  have h8 := unitC ((obs A B x y P Q b ok [F 2] 2 rfl).mpr rfl).2
  have h10 := unitC ((obs A B x y P Q b ok [T 0] 1 rfl).mpr rfl).2
  have h13 := (three A x P depP [D]).2.2
  have h14 := noPair (obs A B x y P Q b ok [D] 0 rfl) rfl
  have h15 := noPair (obs A B x y P Q b ok [D] 1 rfl) rfl
  have h16 := unitC ((obs A B x y P Q b ok [U] 2 rfl).mpr rfl).1
  have h18 := (three A x P depP [F 0, F 0]).1
  have h21 := unitC ((obs A B x y P Q b ok [F 0, F 0] 0 rfl).mpr rfl).1
  have h22 := unitC ((obs A B x y P Q b ok [F 0, F 0] 0 rfl).mpr rfl).2
  have h23 := noPair (obs A B x y P Q b ok [F 0, F 0] 1 rfl) rfl
  have h24 := noPair (obs A B x y P Q b ok [F 0, F 0] 2 rfl) rfl
  have h25 := noPair (obs A B x y P Q b ok [F 0, F 1] 0 rfl) rfl
  have h26 := noPair (obs A B x y P Q b ok [F 0, F 1] 2 rfl) rfl
  have h27 := noPair (obs A B x y P Q b ok [F 0, F 2] 0 rfl) rfl
  have h28 := (three A x P depP [F 0, T 0]).1
  have h31 := unitC ((obs A B x y P Q b ok [F 0, T 0] 0 rfl).mpr rfl).1
  have h32 := unitC ((obs A B x y P Q b ok [F 0, T 0] 0 rfl).mpr rfl).2
  have h33 := noPair (obs A B x y P Q b ok [F 0, T 0] 1 rfl) rfl
  have h34 := noPair (obs A B x y P Q b ok [F 0, T 0] 2 rfl) rfl
  have h35 := unitC ((obs A B x y P Q b ok [F 0, T 1] 0 rfl).mpr rfl).1
  have h36 := unitC ((obs A B x y P Q b ok [F 0, T 1] 0 rfl).mpr rfl).2
  have h37 := noPair (obs A B x y P Q b ok [F 0, T 1] 2 rfl) rfl
  have h39 := unitC ((obs A B x y P Q b ok [F 0, T 2] 0 rfl).mpr rfl).2
  have h41 := (three A x P depP [F 0, D]).2.1
  have h42 := (three A x P depP [F 0, D]).2.2
  have h43 := noPair (obs A B x y P Q b ok [F 0, D] 0 rfl) rfl
  have h44 := noPair (obs A B x y P Q b ok [F 0, D] 1 rfl) rfl
  have h45 := noPair (obs A B x y P Q b ok [F 0, D] 2 rfl) rfl
  have h46 := unitC ((obs A B x y P Q b ok [F 0, U] 0 rfl).mpr rfl).1
  have h48 := noPair (obs A B x y P Q b ok [F 0, U] 1 rfl) rfl
  have h49 := noPair (obs A B x y P Q b ok [F 0, U] 2 rfl) rfl
  have h50 := (three A x P depP [F 1, F 0]).1
  have h53 := noPair (obs A B x y P Q b ok [F 1, F 0] 1 rfl) rfl
  have h54 := noPair (obs A B x y P Q b ok [F 1, F 0] 2 rfl) rfl
  have h56 := (three A x P depP [F 1, F 1]).2.1
  have h58 := noPair (obs A B x y P Q b ok [F 1, F 1] 0 rfl) rfl
  have h59 := unitC ((obs A B x y P Q b ok [F 1, F 1] 1 rfl).mpr rfl).1
  have h60 := unitC ((obs A B x y P Q b ok [F 1, F 1] 1 rfl).mpr rfl).2
  have h61 := noPair (obs A B x y P Q b ok [F 1, F 1] 2 rfl) rfl
  have h62 := noPair (obs A B x y P Q b ok [F 1, F 2] 1 rfl) rfl
  have h63 := unitC ((obs A B x y P Q b ok [F 1, T 0] 1 rfl).mpr rfl).1
  have h64 := unitC ((obs A B x y P Q b ok [F 1, T 0] 1 rfl).mpr rfl).2
  have h66 := (three A x P depP [F 1, T 1]).2.1
  have h68 := noPair (obs A B x y P Q b ok [F 1, T 1] 0 rfl) rfl
  have h69 := unitC ((obs A B x y P Q b ok [F 1, T 1] 1 rfl).mpr rfl).1
  have h71 := noPair (obs A B x y P Q b ok [F 1, T 1] 2 rfl) rfl
  have h73 := unitC ((obs A B x y P Q b ok [F 1, T 2] 1 rfl).mpr rfl).2
  have h75 := (three A x P depP [F 1, D]).2.1
  have h76 := (three A x P depP [F 1, D]).2.2
  have h77 := noPair (obs A B x y P Q b ok [F 1, D] 1 rfl) rfl
  have h78 := noPair (obs A B x y P Q b ok [F 1, D] 2 rfl) rfl
  have h79 := noPair (obs A B x y P Q b ok [F 1, U] 0 rfl) rfl
  have h80 := unitC ((obs A B x y P Q b ok [F 1, U] 1 rfl).mpr rfl).1
  have h82 := noPair (obs A B x y P Q b ok [F 1, U] 2 rfl) rfl
  have h83 := noPair (obs A B x y P Q b ok [F 2, F 0] 1 rfl) rfl
  have h84 := noPair (obs A B x y P Q b ok [F 2, F 0] 2 rfl) rfl
  have h85 := noPair (obs A B x y P Q b ok [F 2, F 1] 2 rfl) rfl
  have h86 := noPair (obs A B x y P Q b ok [F 2, F 2] 0 rfl) rfl
  have h87 := noPair (obs A B x y P Q b ok [F 2, F 2] 1 rfl) rfl
  have h88 := noPair (obs A B x y P Q b ok [F 2, T 0] 0 rfl) rfl
  have h89 := noPair (obs A B x y P Q b ok [F 2, T 0] 1 rfl) rfl
  have h90 := unitC ((obs A B x y P Q b ok [F 2, T 0] 2 rfl).mpr rfl).1
  have h91 := unitC ((obs A B x y P Q b ok [F 2, T 0] 2 rfl).mpr rfl).2
  have h92 := unitC ((obs A B x y P Q b ok [F 2, T 1] 2 rfl).mpr rfl).1
  have h93 := unitC ((obs A B x y P Q b ok [F 2, T 1] 2 rfl).mpr rfl).2
  have h94 := (three A x P depP [F 2, D]).1
  have h95 := (three A x P depP [F 2, D]).2.1
  have h96 := (three A x P depP [F 2, D]).2.2
  have h97 := noPair (obs A B x y P Q b ok [F 2, D] 1 rfl) rfl
  have h98 := noPair (obs A B x y P Q b ok [F 2, D] 2 rfl) rfl
  have h101 := (three A x P depP [F 2, U]).2.2
  have h102 := noPair (obs A B x y P Q b ok [F 2, U] 0 rfl) rfl
  have h103 := noPair (obs A B x y P Q b ok [F 2, U] 1 rfl) rfl
  have h104 := unitC ((obs A B x y P Q b ok [F 2, U] 2 rfl).mpr rfl).1
  have h106 := noPair (obs A B x y P Q b ok [T 0, F 0] 2 rfl) rfl
  have h108 := (three A x P depP [T 0, F 1]).2.1
  have h110 := unitC ((obs A B x y P Q b ok [T 0, F 1] 1 rfl).mpr rfl).1
  have h112 := noPair (obs A B x y P Q b ok [T 0, F 1] 2 rfl) rfl
  have h114 := unitC ((obs A B x y P Q b ok [T 0, T 0] 2 rfl).mpr rfl).2
  have h116 := unitC ((obs A B x y P Q b ok [T 0, T 1] 2 rfl).mpr rfl).2
  have h118 := (three A x P depP [T 0, D]).2.1
  have h120 := noPair (obs A B x y P Q b ok [T 0, D] 0 rfl) rfl
  have h121 := noPair (obs A B x y P Q b ok [T 0, D] 2 rfl) rfl
  have h123 := unitC ((obs A B x y P Q b ok [T 1, F 0] 0 rfl).mpr rfl).2
  have h126 := (three A x P depP [T 1, F 2]).2.2
  have h127 := unitC ((obs A B x y P Q b ok [T 1, F 2] 2 rfl).mpr rfl).1
  have h130 := unitC ((obs A B x y P Q b ok [T 1, T 1] 0 rfl).mpr rfl).2
  have h131 := noPair (obs A B x y P Q b ok [T 1, D] 0 rfl) rfl
  have h132 := (three A x P depP [T 2, F 0]).1
  have h135 := unitC ((obs A B x y P Q b ok [T 2, F 0] 0 rfl).mpr rfl).1
  have h136 := unitC ((obs A B x y P Q b ok [T 2, F 0] 0 rfl).mpr rfl).2
  have h137 := noPair (obs A B x y P Q b ok [T 2, F 0] 1 rfl) rfl
  have h138 := noPair (obs A B x y P Q b ok [T 2, F 0] 2 rfl) rfl
  have h140 := (three A x P depP [T 2, F 1]).2.1
  have h142 := unitC ((obs A B x y P Q b ok [T 2, F 1] 1 rfl).mpr rfl).1
  have h143 := unitC ((obs A B x y P Q b ok [T 2, F 1] 1 rfl).mpr rfl).2
  have h144 := noPair (obs A B x y P Q b ok [T 2, F 1] 2 rfl) rfl
  have h147 := (three A x P depP [T 2, F 2]).2.2
  have h148 := noPair (obs A B x y P Q b ok [T 2, F 2] 0 rfl) rfl
  have h149 := noPair (obs A B x y P Q b ok [T 2, F 2] 1 rfl) rfl
  have h150 := unitC ((obs A B x y P Q b ok [T 2, F 2] 2 rfl).mpr rfl).1
  have h153 := unitC ((obs A B x y P Q b ok [T 2, T 0] 0 rfl).mpr rfl).2
  have h155 := unitC ((obs A B x y P Q b ok [T 2, T 0] 2 rfl).mpr rfl).2
  have h157 := unitC ((obs A B x y P Q b ok [T 2, T 2] 0 rfl).mpr rfl).2
  have h159 := (three A x P depP [T 2, D]).2.1
  have h161 := noPair (obs A B x y P Q b ok [T 2, D] 0 rfl) rfl
  have h162 := noPair (obs A B x y P Q b ok [T 2, D] 1 rfl) rfl
  have h163 := noPair (obs A B x y P Q b ok [T 2, D] 2 rfl) rfl
  have h164 := unitC ((obs A B x y P Q b ok [T 2, U] 1 rfl).mpr rfl).1
  have h165 := unitC ((obs A B x y P Q b ok [T 2, U] 1 rfl).mpr rfl).2
  have h167 := (three A x P depP [D, F 0]).2.1
  have h169 := noPair (obs A B x y P Q b ok [D, F 0] 0 rfl) rfl
  have h170 := noPair (obs A B x y P Q b ok [D, F 1] 0 rfl) rfl
  have h171 := noPair (obs A B x y P Q b ok [D, F 2] 0 rfl) rfl
  have h172 := noPair (obs A B x y P Q b ok [D, T 0] 0 rfl) rfl
  have h173 := noPair (obs A B x y P Q b ok [D, T 1] 0 rfl) rfl
  have h174 := (three A x P depP [U, F 0]).1
  have h177 := unitC ((obs A B x y P Q b ok [U, F 0] 0 rfl).mpr rfl).1
  have h178 := unitC ((obs A B x y P Q b ok [U, F 0] 0 rfl).mpr rfl).2
  have h179 := noPair (obs A B x y P Q b ok [U, F 0] 2 rfl) rfl
  have h181 := unitC ((obs A B x y P Q b ok [F 0, F 0, F 0] 0 rfl).mpr rfl).2
  have h183 := unitC ((obs A B x y P Q b ok [F 0, F 0, T 1] 0 rfl).mpr rfl).2
  have h184 := noPair (obs A B x y P Q b ok [F 0, F 0, D] 0 rfl) rfl
  have h185 := noPair (obs A B x y P Q b ok [F 0, F 0, D] 1 rfl) rfl
  have h186 := unitC ((obs A B x y P Q b ok [F 0, F 0, U] 0 rfl).mpr rfl).1
  have h188 := noPair (obs A B x y P Q b ok [F 0, F 0, U] 1 rfl) rfl
  have h189 := noPair (obs A B x y P Q b ok [F 0, F 1, T 1] 0 rfl) rfl
  have h190 := noPair (obs A B x y P Q b ok [F 0, F 1, D] 0 rfl) rfl
  have h191 := noPair (obs A B x y P Q b ok [F 0, F 1, U] 0 rfl) rfl
  have h192 := noPair (obs A B x y P Q b ok [F 0, F 2, T 0] 0 rfl) rfl
  have h193 := noPair (obs A B x y P Q b ok [F 0, F 2, T 1] 0 rfl) rfl
  have h194 := noPair (obs A B x y P Q b ok [F 0, F 2, T 2] 0 rfl) rfl
  have h195 := noPair (obs A B x y P Q b ok [F 0, F 2, D] 0 rfl) rfl
  have h198 := (three A x P depP [F 0, F 2, U]).2.2
  have h199 := noPair (obs A B x y P Q b ok [F 0, F 2, U] 0 rfl) rfl
  have h200 := noPair (obs A B x y P Q b ok [F 0, F 2, U] 1 rfl) rfl
  have h201 := (three A x P depP [F 0, T 0, F 0]).1
  have h204 := unitC ((obs A B x y P Q b ok [F 0, T 0, F 0] 0 rfl).mpr rfl).1
  have h205 := unitC ((obs A B x y P Q b ok [F 0, T 0, F 0] 0 rfl).mpr rfl).2
  have h206 := noPair (obs A B x y P Q b ok [F 0, T 0, F 0] 1 rfl) rfl
  have h207 := noPair (obs A B x y P Q b ok [F 0, T 0, F 0] 2 rfl) rfl
  have h209 := unitC ((obs A B x y P Q b ok [F 0, T 0, T 1] 0 rfl).mpr rfl).2
  have h211 := unitC ((obs A B x y P Q b ok [F 0, T 0, T 2] 0 rfl).mpr rfl).2
  have h214 := (three A x P depP [F 0, T 0, D]).2.2
  have h215 := noPair (obs A B x y P Q b ok [F 0, T 0, D] 0 rfl) rfl
  have h216 := noPair (obs A B x y P Q b ok [F 0, T 0, D] 1 rfl) rfl
  have h217 := unitC ((obs A B x y P Q b ok [F 0, T 0, U] 0 rfl).mpr rfl).1
  have h219 := noPair (obs A B x y P Q b ok [F 0, T 0, U] 2 rfl) rfl
  have h221 := unitC ((obs A B x y P Q b ok [F 0, T 1, F 0] 0 rfl).mpr rfl).2
  have h223 := unitC ((obs A B x y P Q b ok [F 0, T 1, T 0] 0 rfl).mpr rfl).2
  have h225 := unitC ((obs A B x y P Q b ok [F 0, T 1, T 1] 0 rfl).mpr rfl).2
  have h226 := noPair (obs A B x y P Q b ok [F 0, T 1, D] 0 rfl) rfl
  have h228 := unitC ((obs A B x y P Q b ok [F 0, T 2, F 0] 0 rfl).mpr rfl).2
  have h229 := (three A x P depP [F 0, T 2, T 0]).1
  have h232 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 0] 0 rfl).mpr rfl).1
  have h233 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 0] 0 rfl).mpr rfl).2
  have h234 := noPair (obs A B x y P Q b ok [F 0, T 2, T 0] 1 rfl) rfl
  have h235 := noPair (obs A B x y P Q b ok [F 0, T 2, T 0] 2 rfl) rfl
  have h236 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 1] 0 rfl).mpr rfl).1
  have h237 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 1] 0 rfl).mpr rfl).2
  have h238 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 2] 0 rfl).mpr rfl).1
  have h239 := unitC ((obs A B x y P Q b ok [F 0, T 2, T 2] 0 rfl).mpr rfl).2
  have h241 := (three A x P depP [F 0, T 2, D]).2.1
  have h242 := (three A x P depP [F 0, T 2, D]).2.2
  have h243 := noPair (obs A B x y P Q b ok [F 0, T 2, D] 0 rfl) rfl
  have h244 := noPair (obs A B x y P Q b ok [F 0, T 2, D] 1 rfl) rfl
  have h245 := noPair (obs A B x y P Q b ok [F 0, T 2, D] 2 rfl) rfl
  have h246 := unitC ((obs A B x y P Q b ok [F 0, T 2, U] 0 rfl).mpr rfl).1
  have h248 := noPair (obs A B x y P Q b ok [F 0, T 2, U] 1 rfl) rfl
  have h249 := noPair (obs A B x y P Q b ok [F 0, D, F 0] 1 rfl) rfl
  have h250 := noPair (obs A B x y P Q b ok [F 0, D, T 1] 0 rfl) rfl
  have h251 := noPair (obs A B x y P Q b ok [F 0, U, F 0] 1 rfl) rfl
  have h252 := noPair (obs A B x y P Q b ok [F 0, U, F 1] 0 rfl) rfl
  have h253 := noPair (obs A B x y P Q b ok [F 0, U, F 2] 0 rfl) rfl
  have h255 := (three A x P depP [F 1, F 1, F 1]).2.1
  have h257 := unitC ((obs A B x y P Q b ok [F 1, F 1, F 1] 1 rfl).mpr rfl).1
  have h259 := noPair (obs A B x y P Q b ok [F 1, F 1, F 1] 2 rfl) rfl
  have h260 := noPair (obs A B x y P Q b ok [F 1, F 1, F 2] 1 rfl) rfl
  have h262 := (three A x P depP [F 1, F 1, T 1]).2.1
  have h264 := noPair (obs A B x y P Q b ok [F 1, F 1, T 1] 0 rfl) rfl
  have h265 := unitC ((obs A B x y P Q b ok [F 1, F 1, T 1] 1 rfl).mpr rfl).1
  have h267 := noPair (obs A B x y P Q b ok [F 1, F 1, T 1] 2 rfl) rfl
  have h268 := unitC ((obs A B x y P Q b ok [F 1, F 1, T 2] 1 rfl).mpr rfl).1
  have h269 := unitC ((obs A B x y P Q b ok [F 1, F 1, T 2] 1 rfl).mpr rfl).2
  have h270 := unitC ((obs A B x y P Q b ok [F 1, F 1, U] 1 rfl).mpr rfl).1
  have h272 := noPair (obs A B x y P Q b ok [F 1, F 2, F 1] 2 rfl) rfl
  have h274 := (three A x P depP [F 1, F 2, D]).2.1
  have h276 := noPair (obs A B x y P Q b ok [F 1, F 2, D] 0 rfl) rfl
  have h277 := noPair (obs A B x y P Q b ok [F 1, F 2, D] 1 rfl) rfl
  have h278 := noPair (obs A B x y P Q b ok [F 1, F 2, D] 2 rfl) rfl
  have h281 := (three A x P depP [F 1, F 2, U]).2.2
  have h282 := noPair (obs A B x y P Q b ok [F 1, F 2, U] 0 rfl) rfl
  have h284 := (three A x P depP [F 1, T 1, F 1]).2.1
  have h286 := unitC ((obs A B x y P Q b ok [F 1, T 1, F 1] 1 rfl).mpr rfl).1
  have h288 := noPair (obs A B x y P Q b ok [F 1, T 1, F 1] 2 rfl) rfl
  have h289 := noPair (obs A B x y P Q b ok [F 1, T 1, F 2] 1 rfl) rfl
  have h291 := (three A x P depP [F 1, T 1, T 1]).2.1
  have h293 := noPair (obs A B x y P Q b ok [F 1, T 1, T 1] 0 rfl) rfl
  have h294 := unitC ((obs A B x y P Q b ok [F 1, T 1, T 1] 1 rfl).mpr rfl).1
  have h296 := noPair (obs A B x y P Q b ok [F 1, T 1, T 1] 2 rfl) rfl
  have h298 := unitC ((obs A B x y P Q b ok [F 1, T 1, T 2] 1 rfl).mpr rfl).2
  have h299 := noPair (obs A B x y P Q b ok [F 1, T 1, D] 1 rfl) rfl
  have h300 := unitC ((obs A B x y P Q b ok [F 1, T 1, U] 1 rfl).mpr rfl).1
  have h301 := unitC ((obs A B x y P Q b ok [F 1, T 1, U] 1 rfl).mpr rfl).2
  have h303 := (three A x P depP [F 1, T 2, F 1]).2.1
  have h305 := noPair (obs A B x y P Q b ok [F 1, T 2, F 1] 0 rfl) rfl
  have h306 := unitC ((obs A B x y P Q b ok [F 1, T 2, F 1] 1 rfl).mpr rfl).1
  have h307 := unitC ((obs A B x y P Q b ok [F 1, T 2, F 1] 1 rfl).mpr rfl).2
  have h308 := noPair (obs A B x y P Q b ok [F 1, T 2, F 1] 2 rfl) rfl
  have h310 := (three A x P depP [F 1, T 2, T 0]).2.1
  have h312 := noPair (obs A B x y P Q b ok [F 1, T 2, T 0] 0 rfl) rfl
  have h313 := unitC ((obs A B x y P Q b ok [F 1, T 2, T 0] 1 rfl).mpr rfl).1
  have h314 := unitC ((obs A B x y P Q b ok [F 1, T 2, T 0] 1 rfl).mpr rfl).2
  have h315 := noPair (obs A B x y P Q b ok [F 1, T 2, T 0] 2 rfl) rfl
  have h316 := noPair (obs A B x y P Q b ok [F 1, T 2, T 1] 0 rfl) rfl
  have h318 := (three A x P depP [F 1, T 2, D]).2.1
  have h320 := noPair (obs A B x y P Q b ok [F 1, T 2, D] 0 rfl) rfl
  have h321 := noPair (obs A B x y P Q b ok [F 1, T 2, D] 1 rfl) rfl
  have h322 := noPair (obs A B x y P Q b ok [F 1, T 2, D] 2 rfl) rfl
  have h323 := unitC ((obs A B x y P Q b ok [F 1, T 2, U] 1 rfl).mpr rfl).1
  have h325 := (three A x P depP [F 1, D, F 1]).1
  have h328 := noPair (obs A B x y P Q b ok [F 1, D, F 1] 1 rfl) rfl
  have h329 := noPair (obs A B x y P Q b ok [F 1, D, F 1] 2 rfl) rfl
  have h330 := noPair (obs A B x y P Q b ok [F 1, D, T 1] 2 rfl) rfl
  have h332 := unitC ((obs A B x y P Q b ok [F 1, U, F 1] 1 rfl).mpr rfl).2
  have h333 := noPair (obs A B x y P Q b ok [F 2, F 0, F 0] 2 rfl) rfl
  have h334 := (three A x P depP [F 2, F 0, F 2]).1
  have h337 := noPair (obs A B x y P Q b ok [F 2, F 0, F 2] 1 rfl) rfl
  have h338 := noPair (obs A B x y P Q b ok [F 2, F 0, F 2] 2 rfl) rfl
  have h339 := noPair (obs A B x y P Q b ok [F 2, F 0, D] 2 rfl) rfl
  have h340 := noPair (obs A B x y P Q b ok [F 2, F 1, T 1] 2 rfl) rfl
  have h341 := noPair (obs A B x y P Q b ok [F 2, F 1, D] 0 rfl) rfl
  have h342 := noPair (obs A B x y P Q b ok [F 2, F 2, F 0] 1 rfl) rfl
  have h343 := noPair (obs A B x y P Q b ok [F 2, F 2, F 0] 2 rfl) rfl
  have h344 := noPair (obs A B x y P Q b ok [F 2, F 2, F 2] 0 rfl) rfl
  have h346 := unitC ((obs A B x y P Q b ok [F 2, F 2, F 2] 2 rfl).mpr rfl).2
  have h347 := noPair (obs A B x y P Q b ok [F 2, F 2, T 0] 0 rfl) rfl
  have h348 := noPair (obs A B x y P Q b ok [F 2, F 2, T 0] 1 rfl) rfl
  have h349 := unitC ((obs A B x y P Q b ok [F 2, F 2, T 1] 2 rfl).mpr rfl).1
  have h351 := noPair (obs A B x y P Q b ok [F 2, F 2, T 2] 0 rfl) rfl
  have h352 := (three A x P depP [F 2, F 2, D]).1
  have h353 := (three A x P depP [F 2, F 2, D]).2.1
  have h354 := (three A x P depP [F 2, F 2, D]).2.2
  have h355 := noPair (obs A B x y P Q b ok [F 2, F 2, D] 0 rfl) rfl
  have h356 := noPair (obs A B x y P Q b ok [F 2, F 2, D] 1 rfl) rfl
  have h357 := noPair (obs A B x y P Q b ok [F 2, F 2, D] 2 rfl) rfl
  have h360 := (three A x P depP [F 2, F 2, U]).2.2
  have h361 := noPair (obs A B x y P Q b ok [F 2, F 2, U] 0 rfl) rfl
  have h362 := noPair (obs A B x y P Q b ok [F 2, F 2, U] 1 rfl) rfl
  have h363 := unitC ((obs A B x y P Q b ok [F 2, F 2, U] 2 rfl).mpr rfl).1
  have h364 := unitC ((obs A B x y P Q b ok [F 2, F 2, U] 2 rfl).mpr rfl).2
  have h365 := noPair (obs A B x y P Q b ok [F 2, T 0, F 0] 2 rfl) rfl
  have h368 := (three A x P depP [F 2, T 0, F 2]).2.2
  have h369 := noPair (obs A B x y P Q b ok [F 2, T 0, F 2] 1 rfl) rfl
  have h370 := unitC ((obs A B x y P Q b ok [F 2, T 0, F 2] 2 rfl).mpr rfl).1
  have h371 := unitC ((obs A B x y P Q b ok [F 2, T 0, F 2] 2 rfl).mpr rfl).2
  have h373 := unitC ((obs A B x y P Q b ok [F 2, T 0, T 0] 2 rfl).mpr rfl).2
  have h375 := unitC ((obs A B x y P Q b ok [F 2, T 0, T 1] 2 rfl).mpr rfl).2
  have h376 := noPair (obs A B x y P Q b ok [F 2, T 0, D] 2 rfl) rfl
  have h377 := unitC ((obs A B x y P Q b ok [F 2, T 1, T 1] 2 rfl).mpr rfl).1
  have h378 := unitC ((obs A B x y P Q b ok [F 2, T 1, T 1] 2 rfl).mpr rfl).2
  have h379 := noPair (obs A B x y P Q b ok [F 2, T 1, D] 0 rfl) rfl
  have h380 := noPair (obs A B x y P Q b ok [F 2, T 2, F 0] 1 rfl) rfl
  have h381 := noPair (obs A B x y P Q b ok [F 2, T 2, F 0] 2 rfl) rfl
  have h382 := noPair (obs A B x y P Q b ok [F 2, T 2, T 0] 0 rfl) rfl
  have h383 := noPair (obs A B x y P Q b ok [F 2, T 2, T 2] 0 rfl) rfl
  have h384 := (three A x P depP [F 2, T 2, D]).1
  have h385 := (three A x P depP [F 2, T 2, D]).2.1
  have h386 := (three A x P depP [F 2, T 2, D]).2.2
  have h387 := noPair (obs A B x y P Q b ok [F 2, T 2, D] 0 rfl) rfl
  have h388 := noPair (obs A B x y P Q b ok [F 2, T 2, D] 1 rfl) rfl
  have h389 := noPair (obs A B x y P Q b ok [F 2, T 2, D] 2 rfl) rfl
  have h392 := (three A x P depP [F 2, T 2, U]).2.2
  have h393 := noPair (obs A B x y P Q b ok [F 2, T 2, U] 0 rfl) rfl
  have h394 := noPair (obs A B x y P Q b ok [F 2, T 2, U] 1 rfl) rfl
  have h395 := unitC ((obs A B x y P Q b ok [F 2, T 2, U] 2 rfl).mpr rfl).1
  have h396 := unitC ((obs A B x y P Q b ok [F 2, T 2, U] 2 rfl).mpr rfl).2
  have h397 := noPair (obs A B x y P Q b ok [F 2, D, F 0] 1 rfl) rfl
  have h398 := noPair (obs A B x y P Q b ok [F 2, D, F 2] 0 rfl) rfl
  have h399 := noPair (obs A B x y P Q b ok [F 2, D, T 0] 1 rfl) rfl
  have h400 := noPair (obs A B x y P Q b ok [F 2, D, T 1] 2 rfl) rfl
  have h402 := unitC ((obs A B x y P Q b ok [T 0, F 0, F 0] 0 rfl).mpr rfl).2
  have h404 := unitC ((obs A B x y P Q b ok [T 0, F 0, T 0] 0 rfl).mpr rfl).2
  have h406 := unitC ((obs A B x y P Q b ok [T 0, F 0, T 1] 0 rfl).mpr rfl).2
  have h407 := noPair (obs A B x y P Q b ok [T 0, F 1, F 0] 1 rfl) rfl
  have h408 := noPair (obs A B x y P Q b ok [T 0, F 1, F 0] 2 rfl) rfl
  have h410 := (three A x P depP [T 0, F 1, T 0]).2.1
  have h412 := unitC ((obs A B x y P Q b ok [T 0, F 1, T 0] 1 rfl).mpr rfl).1
  have h413 := unitC ((obs A B x y P Q b ok [T 0, F 1, T 0] 1 rfl).mpr rfl).2
  have h414 := noPair (obs A B x y P Q b ok [T 0, F 1, T 0] 2 rfl) rfl
  have h415 := noPair (obs A B x y P Q b ok [T 0, F 2, F 1] 2 rfl) rfl
  have h416 := unitC ((obs A B x y P Q b ok [T 0, F 2, T 1] 2 rfl).mpr rfl).1
  have h419 := unitC ((obs A B x y P Q b ok [T 0, T 2, F 0] 0 rfl).mpr rfl).2
  have h421 := (three A x P depP [T 0, T 2, F 1]).2.1
  have h423 := unitC ((obs A B x y P Q b ok [T 0, T 2, F 1] 1 rfl).mpr rfl).1
  have h425 := noPair (obs A B x y P Q b ok [T 0, T 2, F 1] 2 rfl) rfl
  have h426 := noPair (obs A B x y P Q b ok [T 0, T 2, D] 0 rfl) rfl
  have h427 := noPair (obs A B x y P Q b ok [T 0, D, F 0] 0 rfl) rfl
  have h428 := noPair (obs A B x y P Q b ok [T 0, D, T 0] 0 rfl) rfl
  have h429 := noPair (obs A B x y P Q b ok [T 0, D, T 1] 0 rfl) rfl
  have h430 := noPair (obs A B x y P Q b ok [D, F 1, T 0] 0 rfl) rfl
  have h431 := noPair (obs A B x y P Q b ok [D, F 2, T 0] 0 rfl) rfl
  have h435 := (rel sa.blank x P [] [] 2).2.2.2.1
  have h436 := (rel sa.blank x P [] [] 2).2.2.2.2
  have h439 := (revToggle (rel sa.low2 x P [] [] 2)).2.2.1
  have h445 := (rel sa.blank x P [F 0] [] 0).2.2.2.1
  have h446 := (rel sa.blank x P [F 0] [] 0).2.2.2.2
  have h450 := (rel sa.one x P [F 0] [] 0).2.2.2.1
  have h452 := (revToggle (rel sa.low1 x P [F 0] [] 0)).1
  have h453 := (revToggle (rel sa.low1 x P [F 0] [] 0)).2.1
  have h457 := (rel sa.blank x P [F 0] [] 1).1
  have h463 := (rel sa.zero x P [F 0] [] 1).2.1
  have h465 := (rel sa.zero x P [F 0] [] 1).2.2.2.1
  have h467 := (rel sa.blank x P [F 0] [] 2).1
  have h473 := (rel sa.zero x P [F 0] [] 2).2.1
  have h477 := (rel sa.one x P [F 0] [] 2).1
  have h482 := (rel sa.blank x P [F 1] [] 0).1
  have h487 := (rel sa.zero x P [F 1] [] 0).1
  have h492 := (revToggle (rel sa.low1 x P [F 1] [] 0)).1
  have h493 := (revToggle (rel sa.low1 x P [F 1] [] 0)).2.1
  have h500 := (revToggle (rel sa.high1 x P [F 1] [] 0)).2.2.2.1
  have h505 := (rel sa.blank x P [F 1] [] 1).2.2.2.1
  have h506 := (rel sa.blank x P [F 1] [] 1).2.2.2.2
  have h510 := (rel sa.zero x P [F 1] [] 1).2.2.2.1
  have h511 := (rel sa.zero x P [F 1] [] 1).2.2.2.2
  have h512 := (rel sa.blank x P [F 1] [] 2).1
  have h514 := (rel sa.blank x P [F 1] [] 2).2.2.1
  have h520 := (revToggle (rel sa.low1 x P [F 1] [] 2)).2.2.2.1
  have h522 := (rel sa.blank x P [F 2] [] 0).1
  have h524 := (rel sa.blank x P [F 2] [] 0).2.2.1
  have h526 := (rel sa.blank x P [F 2] [] 0).2.2.2.2
  have h528 := (revToggle (rel sa.low1 x P [F 2] [] 0)).2.1
  have h532 := (revToggle (rel sa.low2 x P [F 2] [] 0)).1
  have h537 := (rel sa.blank x P [F 2] [] 1).1
  have h538 := (rel sa.blank x P [F 2] [] 1).2.1
  have h539 := (rel sa.blank x P [F 2] [] 1).2.2.1
  have h541 := (rel sa.blank x P [F 2] [] 1).2.2.2.2
  have h542 := (rel sa.zero x P [F 2] [] 1).1
  have h547 := (revToggle (rel sa.low2 x P [F 2] [] 1)).1
  have h555 := (rel sa.zero x P [F 2] [] 2).2.2.2.1
  have h556 := (rel sa.zero x P [F 2] [] 2).2.2.2.2
  have h560 := (rel sa.one x P [F 2] [] 2).2.2.2.1
  have h561 := (rel sa.one x P [F 2] [] 2).2.2.2.2
  have h562 := (revToggle (rel sa.low1 x P [T 0] [] 0)).1
  have h563 := (revToggle (rel sa.low1 x P [T 0] [] 0)).2.1
  have h567 := (revToggle (rel sa.low2 x P [T 0] [] 0)).1
  have h568 := (revToggle (rel sa.low2 x P [T 0] [] 0)).2.1
  have h574 := (revToggle (rel sa.low1 x P [T 0] [] 1)).2.2.1
  have h578 := (revToggle (rel sa.low2 x P [T 1] [] 0)).2.1
  have h583 := (revToggle (rel sa.low1 x P [T 2] [] 0)).2.1
  have h587 := (revToggle (rel sa.low2 x P [T 2] [] 0)).1
  have h588 := (revToggle (rel sa.low2 x P [T 2] [] 0)).2.1
  have h595 := (rel sa.blank x P [T 2] [] 1).2.2.2.1
  have h598 := (revToggle (rel sa.low2 x P [T 2] [] 1)).2.1
  have h599 := (revToggle (rel sa.low2 x P [T 2] [] 1)).2.2.1
  have h602 := (rel sa.zero x P [D] [] 0).1
  have h611 := (revToggle (rel sa.low1 x P [D] [] 0)).2.2.2.2
  have h615 := (revToggle (rel sa.high1 x P [D] [] 0)).2.2.2.1
  have h621 := (rel sa.zero x P [D] [] 1).2.2.2.2
  have h626 := (rel sa.blank x P [F 0, F 0] [] 0).2.2.2.2
  have h627 := (rel sa.blank x P [F 0, F 0] [] 1).1
  have h632 := (rel sa.blank x P [F 0, F 1] [] 0).1
  have h639 := (rel sa.one x P [F 0, F 1] [] 0).2.2.1
  have h642 := (rel sa.blank x P [F 0, F 2] [] 0).1
  have h649 := (rel sa.two x P [F 0, F 2] [] 0).2.2.1
  have h654 := (rel sa.blank x P [F 0, F 2] [] 2).2.2.1
  have h661 := (rel sa.blank x P [F 0, T 0] [] 0).2.2.2.2
  have h662 := (rel sa.blank x P [F 0, T 0] [] 2).1
  have h671 := (rel sa.blank x P [F 0, T 2] [] 0).2.2.2.2
  have h672 := (rel sa.blank x P [F 0, T 2] [] 1).1
  have h673 := (rel sa.blank x P [F 0, T 2] [] 1).2.1
  have h680 := (revToggle (rel sa.high1 x P [F 0, D] [] 0)).2.2.2.1
  have h682 := (rel sa.one x P [F 1, F 1] [] 0).1
  have h691 := (rel sa.two x P [F 1, F 1] [] 1).2.2.2.2
  have h692 := (rel sa.blank x P [F 1, F 2] [] 0).1
  have h698 := (revToggle (rel sa.low1 x P [F 1, F 2] [] 0)).2.1
  have h704 := (revToggle (rel sa.high1 x P [F 1, F 2] [] 0)).2.2.1
  have h710 := (rel sa.blank x P [F 1, F 2] [] 1).2.2.2.1
  have h716 := (rel sa.one x P [F 1, F 2] [] 2).2.2.2.2
  have h717 := (revToggle (rel sa.high1 x P [F 1, F 2] [] 2)).1
  have h722 := (rel sa.one x P [F 1, T 1] [] 0).1
  have h726 := (rel sa.one x P [F 1, T 1] [] 0).2.2.2.2
  have h731 := (rel sa.blank x P [F 1, T 1] [] 1).2.2.2.2
  have h733 := (revToggle (rel sa.low1 x P [F 1, T 2] [] 0)).2.1
  have h740 := (rel sa.blank x P [F 1, T 2] [] 1).2.2.2.1
  have h742 := (rel sa.blank x P [F 2, F 2] [] 0).1
  have h746 := (rel sa.blank x P [F 2, F 2] [] 0).2.2.2.2
  have h747 := (rel sa.blank x P [F 2, F 2] [] 1).1
  have h750 := (rel sa.blank x P [F 2, F 2] [] 1).2.2.2.1
  have h751 := (rel sa.blank x P [F 2, F 2] [] 1).2.2.2.2
  have h752 := (rel sa.blank x P [F 2, T 2] [] 0).1
  have h756 := (rel sa.blank x P [F 2, T 2] [] 0).2.2.2.2
  have h757 := (rel sa.blank x P [F 2, T 2] [] 1).1
  have h759 := (rel sa.blank x P [F 2, T 2] [] 1).2.2.1
  have h760 := (rel sa.blank x P [F 2, T 2] [] 1).2.2.2.1
  have h761 := (rel sa.blank x P [F 2, T 2] [] 1).2.2.2.2
  have h762 := (rel sa.zero x P [T 0, F 1] [] 0).1
  have h771 := (rel sa.zero x P [T 0, F 1] [] 2).2.2.2.2
  have h772 := (rel sa.blank x P [T 0, F 2] [] 0).1
  have h781 := (rel sa.one x P [T 0, F 2] [] 2).2.2.2.2
  have h783 := (revToggle (rel sa.low1 x P [T 0, T 2] [] 0)).2.1
  have h787 := (rel sa.zero x P [T 0, D] [] 0).1
  have h795 := (revToggle (rel sa.high1 x P [T 0, D] [] 0)).2.2.2.1
  have h801 := (rel sa.zero x P [T 0, D] [] 1).2.2.2.2
  have h805 := (rel sa.blank x P [] [F 0] 1).2.2.2.1
  have h806 := (rel sa.blank x P [] [F 0] 1).2.2.2.2
  have h808 := (rel sa.two x P [] [F 0] 1).2.1
  have h815 := (revToggle (rel sa.low2 x P [] [F 0] 1)).2.2.2.1
  have h818 := (rel sa.blank x P [] [F 0] 2).2.1
  have h819 := (rel sa.blank x P [] [F 0] 2).2.2.1
  have h823 := (rel sa.zero x P [] [F 0] 2).2.1
  have h830 := (rel sa.two x P [] [F 0] 2).2.2.2.1
  have h832 := (rel sa.blank x P [F 0] [F 0] 1).1
  have h837 := (rel sa.two x P [F 2] [F 0] 1).1
  have h842 := (revToggle (rel sa.low2 x P [F 2] [F 0] 1)).1
  have h847 := (rel sa.zero x P [F 2] [F 0] 2).1
  have h852 := (rel sa.two x P [F 2] [F 0] 2).1
  have h859 := (revToggle (rel sa.low1 x P [T 0] [F 0] 0)).2.2.1
  have h866 := (revToggle (rel sa.low1 x P [T 0] [F 0] 1)).2.2.2.2
  have h870 := (rel sa.zero x P [] [F 1] 0).2.2.2.1
  have h871 := (rel sa.zero x P [] [F 1] 0).2.2.2.2
  have h872 := (revToggle (rel sa.low1 x P [] [F 1] 0)).1
  have h877 := (revToggle (rel sa.low2 x P [] [F 1] 0)).1
  have h882 := (rel sa.two x P [] [F 1] 2).1
  have h887 := (rel sa.blank x P [F 0] [F 1] 0).1
  have h896 := (revToggle (rel sa.low1 x P [F 0] [F 1] 0)).2.2.2.2
  have h898 := (revToggle (rel sa.low1 x P [F 1] [F 1] 0)).2.1
  have h903 := (revToggle (rel sa.high1 x P [F 1] [F 1] 0)).2.1
  have h910 := (revToggle (rel sa.low2 x P [F 1] [F 1] 0)).2.2.2.1
  have h915 := (revToggle (rel sa.high2 x P [F 1] [F 1] 0)).2.2.2.1
  have h918 := (rel sa.two x P [F 1] [F 1] 2).2.1
  have h922 := (rel sa.zero x P [] [F 2] 0).1
  have h925 := (rel sa.zero x P [] [F 2] 0).2.2.2.1
  have h928 := (revToggle (rel sa.low2 x P [] [F 2] 0)).2.1
  have h935 := (rel sa.one x P [] [F 2] 1).2.2.2.1
  have h937 := (rel sa.blank x P [F 0] [F 2] 0).1
  have h946 := (revToggle (rel sa.low2 x P [F 0] [F 2] 0)).2.2.2.2
  have h947 := (rel sa.one x P [F 1] [F 2] 1).1
  have h955 := (rel sa.zero x P [F 2] [F 2] 0).2.2.2.1
  have h957 := (revToggle (rel sa.low2 x P [F 2] [F 2] 0)).1
  have h963 := (revToggle (rel sa.low1 x P [] [T 0] 0)).2.1
  have h964 := (revToggle (rel sa.low1 x P [] [T 0] 0)).2.2.1
  have h967 := (revToggle (rel sa.low2 x P [] [T 0] 0)).1
  have h973 := (revToggle (rel sa.low2 x P [] [T 0] 1)).2.1
  have h980 := (rel sa.two x P [F 0] [T 0] 0).2.2.2.1
  have h982 := (rel sa.two x P [F 2] [T 0] 0).1
  have h987 := (revToggle (rel sa.low2 x P [F 2] [T 0] 1)).1
  have h994 := (revToggle (rel sa.low1 x P [T 0] [T 0] 0)).2.2.1
  have h999 := (revToggle (rel sa.low1 x P [T 0] [T 0] 1)).2.2.1
  have h1002 := (revToggle (rel sa.low1 x P [D] [T 0] 0)).1
  have h1010 := (revToggle (rel sa.low2 x P [D] [T 0] 0)).2.2.2.1
  have h1015 := (rel sa.two x P [F 0] [T 1] 0).2.2.2.1
  have h1017 := (rel sa.two x P [F 1] [T 1] 0).1
  have h1022 := (rel sa.one x P [F 1] [T 1] 2).1
  have h1031 := (revToggle (rel sa.low1 x P [F 1] [T 1] 2)).2.2.2.2
  have h1032 := (revToggle (rel sa.low2 x P [F 1] [T 1] 2)).1
  have h1040 := (rel sa.one x P [F 2] [T 1] 2).2.2.2.1
  have h1043 := (revToggle (rel sa.low2 x P [F 2] [T 1] 2)).2.1
  have h1044 := (revToggle (rel sa.low2 x P [F 2] [T 1] 2)).2.2.1
  have h1050 := (rel sa.two x P [F 0] [T 2] 0).2.2.2.1
  have h1052 := (rel sa.two x P [F 2] [T 2] 0).1
  have h1058 := (rel sa.one x P [] [D] 0).2.1
  have h1062 := (revToggle (rel sa.low1 x P [] [D] 0)).1
  have h1067 := (rel sa.two x P [] [D] 0).1
  have h1068 := (rel sa.two x P [] [D] 0).2.1
  have h1072 := (revToggle (rel sa.low2 x P [] [D] 0)).1
  have h1078 := (rel sa.two x P [] [D] 1).2.1
  have h1081 := (rel sa.two x P [] [D] 1).2.2.2.2
  have h1083 := (rel sa.zero x P [] [D] 2).2.1
  have h1087 := (rel sa.two x P [] [D] 2).1
  have h1090 := (rel sa.two x P [] [D] 2).2.2.2.1
  have h1092 := (rel sa.one x P [F 0] [D] 0).1
  have h1097 := (rel sa.two x P [F 0] [D] 0).1
  have h1102 := (rel sa.two x P [F 0] [D] 2).1
  have h1105 := (rel sa.two x P [F 0] [D] 2).2.2.2.1
  have h1107 := (rel sa.two x P [F 1] [D] 0).1
  have h1108 := (rel sa.two x P [F 1] [D] 0).2.1
  have h1110 := (rel sa.two x P [F 1] [D] 0).2.2.2.1
  have h1112 := (rel sa.two x P [F 1] [D] 1).1
  have h1120 := (revToggle (rel sa.low1 x P [F 2] [D] 0)).2.2.2.1
  have h1125 := (revToggle (rel sa.high1 x P [F 2] [D] 0)).2.2.2.1
  have h1127 := (rel sa.two x P [F 2] [D] 0).1
  have h1128 := (rel sa.two x P [F 2] [D] 0).2.1
  have h1129 := (rel sa.two x P [F 2] [D] 0).2.2.1
  have h1130 := (rel sa.two x P [F 2] [D] 0).2.2.2.1
  have h1131 := (rel sa.two x P [F 2] [D] 0).2.2.2.2
  have h1133 := (revToggle (rel sa.low2 x P [F 2] [D] 0)).2.1
  have h1138 := (revToggle (rel sa.high2 x P [F 2] [D] 0)).2.1
  have h1142 := (rel sa.zero x P [F 2] [D] 2).1
  have h1148 := (rel sa.two x P [T 0] [D] 0).2.1
  have h1154 := (revToggle (rel sa.low1 x P [] [U] 0)).2.2.1
  have h1158 := (revToggle (rel sa.low2 x P [] [U] 0)).2.1
  have h1159 := (revToggle (rel sa.low2 x P [] [U] 0)).2.2.1
  have h1162 := (revToggle (rel sa.low2 x P [F 0] [U] 0)).1
  have h1169 := (revToggle (rel sa.low1 x P [F 1] [U] 1)).2.2.1
  have h1176 := (revToggle (rel sa.low2 x P [F 1] [U] 1)).2.2.2.2
  have h1179 := (revToggle (rel sa.low2 x P [T 0] [U] 0)).2.2.1
  have h1185 := (rel sb.blank y Q [] [] 1).2.2.2.1
  have h1189 := (revToggle (rel sb.low2 y Q [] [] 2)).2.2.1
  have h1196 := (rel sb.one y Q [F 0] [] 0).2.2.2.2
  have h1201 := (rel sb.two y Q [F 0] [] 0).2.2.2.2
  have h1202 := (rel sb.blank y Q [F 0] [] 1).1
  have h1203 := (rel sb.blank y Q [F 0] [] 1).2.1
  have h1205 := (rel sb.blank y Q [F 0] [] 1).2.2.2.1
  have h1206 := (rel sb.blank y Q [F 0] [] 1).2.2.2.2
  have h1207 := (rel sb.blank y Q [F 0] [] 2).1
  have h1214 := (rel sb.one y Q [F 0] [] 2).2.2.1
  have h1216 := (rel sb.one y Q [F 0] [] 2).2.2.2.2
  have h1218 := (rel sb.blank y Q [F 1] [] 0).2.1
  have h1222 := (rel sb.one y Q [F 1] [] 0).1
  have h1230 := (rel sb.blank y Q [F 1] [] 1).2.2.2.1
  have h1231 := (rel sb.blank y Q [F 1] [] 1).2.2.2.2
  have h1234 := (revToggle (rel sb.low1 y Q [F 1] [] 1)).2.2.1
  have h1241 := (rel sb.two y Q [F 1] [] 1).2.2.2.2
  have h1242 := (rel sb.blank y Q [F 1] [] 2).1
  have h1247 := (revToggle (rel sb.low1 y Q [F 1] [] 2)).1
  have h1255 := (revToggle (rel sb.high1 y Q [F 1] [] 2)).2.2.2.1
  have h1257 := (rel sb.blank y Q [F 2] [] 0).1
  have h1258 := (rel sb.blank y Q [F 2] [] 0).2.1
  have h1259 := (rel sb.blank y Q [F 2] [] 0).2.2.1
  have h1262 := (revToggle (rel sb.low2 y Q [F 2] [] 0)).1
  have h1267 := (rel sb.blank y Q [F 2] [] 1).1
  have h1268 := (rel sb.blank y Q [F 2] [] 1).2.1
  have h1270 := (rel sb.blank y Q [F 2] [] 1).2.2.2.1
  have h1271 := (rel sb.blank y Q [F 2] [] 1).2.2.2.2
  have h1272 := (revToggle (rel sb.low2 y Q [F 2] [] 1)).1
  have h1280 := (rel sb.blank y Q [F 2] [] 2).2.2.2.1
  have h1281 := (rel sb.blank y Q [F 2] [] 2).2.2.2.2
  have h1286 := (rel sb.one y Q [F 2] [] 2).2.2.2.2
  have h1290 := (rel sb.blank y Q [T 0] [] 2).2.2.2.1
  have h1295 := (rel sb.one y Q [T 0] [] 2).2.2.2.1
  have h1296 := (rel sb.one y Q [T 0] [] 2).2.2.2.2
  have h1300 := (rel sb.two y Q [T 2] [] 0).2.2.2.1
  have h1305 := (revToggle (rel sb.low2 y Q [T 2] [] 0)).2.2.2.1
  have h1310 := (rel sb.blank y Q [T 2] [] 1).2.2.2.1
  have h1314 := (revToggle (rel sb.low1 y Q [T 2] [] 1)).2.2.1
  have h1320 := (revToggle (rel sb.low2 y Q [T 2] [] 1)).2.2.2.1
  have h1325 := (rel sb.blank y Q [T 2] [] 2).2.2.2.1
  have h1327 := (revToggle (rel sb.low1 y Q [T 2] [] 2)).1
  have h1330 := (revToggle (rel sb.low1 y Q [T 2] [] 2)).2.2.2.1
  have h1335 := (rel sb.one y Q [F 0, T 0] [] 0).2.2.2.1
  have h1336 := (rel sb.one y Q [F 0, T 0] [] 0).2.2.2.2
  have h1341 := (rel sb.two y Q [F 0, T 0] [] 0).2.2.2.2
  have h1342 := (rel sb.blank y Q [F 0, T 0] [] 1).1
  have h1343 := (rel sb.blank y Q [F 0, T 0] [] 1).2.1
  have h1347 := (rel sb.blank y Q [F 0, T 0] [] 2).1
  have h1353 := (rel sb.blank y Q [F 0, T 2] [] 1).2.1
  have h1355 := (rel sb.blank y Q [F 0, T 2] [] 1).2.2.2.1
  have h1356 := (rel sb.blank y Q [F 0, T 2] [] 1).2.2.2.2
  have h1357 := (rel sb.blank y Q [F 0, T 2] [] 2).1
  have h1366 := (rel sb.two y Q [F 1, F 1] [] 1).2.2.2.2
  have h1367 := (rel sb.one y Q [F 1, F 1] [] 2).1
  have h1375 := (revToggle (rel sb.low1 y Q [F 1, F 2] [] 2)).2.2.2.1
  have h1381 := (rel sb.blank y Q [F 1, T 1] [] 1).2.2.2.2
  have h1386 := (rel sb.two y Q [F 1, T 1] [] 1).2.2.2.2
  have h1387 := (rel sb.one y Q [F 1, T 1] [] 2).1
  have h1392 := (rel sb.one y Q [F 1, T 2] [] 0).1
  have h1400 := (rel sb.blank y Q [F 1, T 2] [] 1).2.2.2.1
  have h1401 := (rel sb.blank y Q [F 1, T 2] [] 1).2.2.2.2
  have h1404 := (revToggle (rel sb.low1 y Q [F 1, T 2] [] 1)).2.2.1
  have h1407 := (rel sb.blank y Q [F 1, T 2] [] 2).1
  have h1412 := (revToggle (rel sb.low1 y Q [F 1, T 2] [] 2)).1
  have h1420 := (rel sb.blank y Q [F 2, F 0] [] 2).2.2.2.1
  have h1422 := (rel sb.blank y Q [F 2, F 2] [] 0).1
  have h1425 := (rel sb.blank y Q [F 2, F 2] [] 0).2.2.2.1
  have h1426 := (rel sb.blank y Q [F 2, F 2] [] 0).2.2.2.2
  have h1427 := (rel sb.two y Q [F 2, F 2] [] 0).1
  have h1432 := (rel sb.blank y Q [F 2, F 2] [] 1).1
  have h1433 := (rel sb.blank y Q [F 2, F 2] [] 1).2.1
  have h1435 := (rel sb.blank y Q [F 2, F 2] [] 1).2.2.2.1
  have h1436 := (rel sb.blank y Q [F 2, F 2] [] 1).2.2.2.2
  have h1437 := (revToggle (rel sb.low2 y Q [F 2, F 2] [] 1)).1
  have h1445 := (rel sb.blank y Q [F 2, F 2] [] 2).2.2.2.1
  have h1446 := (rel sb.blank y Q [F 2, F 2] [] 2).2.2.2.2
  have h1449 := (revToggle (rel sb.low2 y Q [F 2, F 2] [] 2)).2.2.1
  have h1455 := (rel sb.blank y Q [F 2, T 0] [] 2).2.2.2.1
  have h1457 := (rel sb.blank y Q [F 2, T 2] [] 0).1
  have h1460 := (rel sb.blank y Q [F 2, T 2] [] 0).2.2.2.1
  have h1461 := (rel sb.blank y Q [F 2, T 2] [] 0).2.2.2.2
  have h1462 := (rel sb.blank y Q [F 2, T 2] [] 1).1
  have h1463 := (rel sb.blank y Q [F 2, T 2] [] 1).2.1
  have h1465 := (rel sb.blank y Q [F 2, T 2] [] 1).2.2.2.1
  have h1466 := (rel sb.blank y Q [F 2, T 2] [] 1).2.2.2.2
  have h1470 := (rel sb.blank y Q [F 2, T 2] [] 2).2.2.2.1
  have h1471 := (rel sb.blank y Q [F 2, T 2] [] 2).2.2.2.2
  have h1476 := (rel sb.blank y Q [T 0, F 1] [] 1).2.2.2.2
  have h1477 := (rel sb.blank y Q [T 0, F 1] [] 2).1
  have h1485 := (rel sb.one y Q [] [F 0] 0).2.2.2.1
  have h1490 := (rel sb.two y Q [] [F 0] 0).2.2.2.1
  have h1492 := (rel sb.two y Q [] [F 0] 1).1
  have h1493 := (rel sb.two y Q [] [F 0] 1).2.1
  have h1495 := (rel sb.two y Q [] [F 0] 1).2.2.2.1
  have h1497 := (revToggle (rel sb.low2 y Q [] [F 0] 1)).1
  have h1498 := (revToggle (rel sb.low2 y Q [] [F 0] 1)).2.1
  have h1502 := (rel sb.two y Q [] [F 0] 2).1
  have h1503 := (rel sb.two y Q [] [F 0] 2).2.1
  have h1511 := (rel sb.one y Q [F 0] [F 0] 0).2.2.2.2
  have h1516 := (rel sb.two y Q [F 0] [F 0] 0).2.2.2.2
  have h1521 := (revToggle (rel sb.low2 y Q [F 0] [F 0] 0)).2.2.2.2
  have h1524 := (rel sb.blank y Q [F 0] [F 0] 1).2.2.1
  have h1526 := (rel sb.blank y Q [F 0] [F 0] 1).2.2.2.2
  have h1527 := (rel sb.two y Q [F 0] [F 0] 1).1
  have h1528 := (rel sb.two y Q [F 0] [F 0] 1).2.1
  have h1532 := (revToggle (rel sb.low2 y Q [F 0] [F 0] 1)).1
  have h1533 := (revToggle (rel sb.low2 y Q [F 0] [F 0] 1)).2.1
  have h1537 := (rel sb.two y Q [F 1] [F 0] 0).1
  have h1542 := (rel sb.two y Q [F 1] [F 0] 1).1
  have h1546 := (rel sb.two y Q [F 1] [F 0] 1).2.2.2.2
  have h1547 := (rel sb.two y Q [F 1] [F 0] 2).1
  have h1552 := (rel sb.one y Q [F 2] [F 0] 0).1
  have h1557 := (rel sb.two y Q [F 2] [F 0] 1).1
  have h1558 := (rel sb.two y Q [F 2] [F 0] 1).2.1
  have h1559 := (rel sb.two y Q [F 2] [F 0] 1).2.2.1
  have h1560 := (rel sb.two y Q [F 2] [F 0] 1).2.2.2.1
  have h1561 := (rel sb.two y Q [F 2] [F 0] 1).2.2.2.2
  have h1563 := (revToggle (rel sb.low2 y Q [F 2] [F 0] 1)).2.1
  have h1568 := (rel sb.two y Q [F 2] [F 0] 2).2.1
  have h1569 := (rel sb.two y Q [F 2] [F 0] 2).2.2.1
  have h1570 := (rel sb.two y Q [F 2] [F 0] 2).2.2.2.1
  have h1572 := (revToggle (rel sb.low1 y Q [] [F 1] 2)).1
  have h1578 := (rel sb.two y Q [] [F 1] 2).2.1
  have h1586 := (rel sb.blank y Q [F 1] [F 1] 1).2.2.2.2
  have h1589 := (rel sb.one y Q [F 1] [F 1] 2).2.2.1
  have h1591 := (rel sb.one y Q [F 1] [F 1] 2).2.2.2.2
  have h1593 := (revToggle (rel sb.low1 y Q [F 1] [F 1] 2)).2.1
  have h1597 := (rel sb.two y Q [T 0] [F 1] 2).1
  have h1604 := (rel sb.one y Q [F 1] [F 2] 1).2.2.1
  have h1606 := (rel sb.one y Q [F 1] [F 2] 1).2.2.2.2
  have h1609 := (revToggle (rel sb.low2 y Q [F 2] [F 2] 0)).2.2.1
  have h1614 := (rel sb.blank y Q [F 2] [F 2] 1).2.2.1
  have h1619 := (revToggle (rel sb.low2 y Q [F 2] [F 2] 1)).2.2.1
  have h1626 := (rel sb.blank y Q [F 2] [F 2] 2).2.2.2.2
  have h1630 := (rel sb.two y Q [] [T 0] 0).2.2.2.1
  have h1631 := (rel sb.two y Q [] [T 0] 0).2.2.2.2
  have h1636 := (revToggle (rel sb.low2 y Q [] [T 0] 0)).2.2.2.2
  have h1640 := (rel sb.two y Q [] [T 0] 1).2.2.2.1
  have h1642 := (revToggle (rel sb.low2 y Q [] [T 0] 1)).1
  have h1643 := (revToggle (rel sb.low2 y Q [] [T 0] 1)).2.1
  have h1651 := (rel sb.one y Q [F 0] [T 0] 0).2.2.2.2
  have h1656 := (rel sb.two y Q [F 0] [T 0] 0).2.2.2.2
  have h1657 := (rel sb.two y Q [F 0] [T 0] 1).1
  have h1658 := (rel sb.two y Q [F 0] [T 0] 1).2.1
  have h1661 := (rel sb.two y Q [F 0] [T 0] 1).2.2.2.2
  have h1662 := (revToggle (rel sb.low2 y Q [F 0] [T 0] 1)).1
  have h1663 := (revToggle (rel sb.low2 y Q [F 0] [T 0] 1)).2.1
  have h1670 := (revToggle (rel sb.high2 y Q [F 0] [T 0] 1)).2.2.2.1
  have h1672 := (rel sb.two y Q [F 1] [T 0] 0).1
  have h1677 := (rel sb.two y Q [F 2] [T 0] 0).1
  have h1682 := (rel sb.two y Q [F 2] [T 0] 1).1
  have h1683 := (rel sb.two y Q [F 2] [T 0] 1).2.1
  have h1685 := (rel sb.two y Q [F 2] [T 0] 1).2.2.2.1
  have h1686 := (rel sb.two y Q [F 2] [T 0] 1).2.2.2.2
  have h1688 := (revToggle (rel sb.low2 y Q [F 2] [T 0] 1)).2.1
  have h1696 := (rel sb.blank y Q [F 2] [T 0] 2).2.2.2.2
  have h1700 := (rel sb.one y Q [] [T 1] 0).2.2.2.1
  have h1703 := (revToggle (rel sb.low1 y Q [] [T 1] 2)).2.1
  have h1711 := (rel sb.one y Q [F 0] [T 1] 0).2.2.2.2
  have h1716 := (rel sb.two y Q [F 0] [T 1] 0).2.2.2.2
  have h1717 := (rel sb.one y Q [F 1] [T 1] 0).1
  have h1722 := (revToggle (rel sb.low1 y Q [F 1] [T 1] 2)).1
  have h1731 := (rel sb.blank y Q [F 2] [T 1] 2).2.2.2.2
  have h1736 := (rel sb.one y Q [F 2] [T 1] 2).2.2.2.2
  have h1741 := (rel sb.two y Q [F 0] [T 2] 0).2.2.2.2
  have h1744 := (rel sb.two y Q [F 2] [T 2] 0).2.2.1
  have h1749 := (revToggle (rel sb.low1 y Q [] [T 2, T 0] 1)).2.2.1
  have h1774 (z0 : ¬ lit A x P [F 0, F 1] 0) (z1 : ¬ lit A sa.m P [] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h35 t)
    exact h450 z0 v0 z1
  have h1781 (z0 : ¬ lit A x P [F 1, D] 0) (z1 : ¬ lit A x P [F 1, U] 0) (z2 : (dot sa.V0 (run A x [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h482 z0 z1 v3 z2
  have h1787 (z0 : ¬ lit A x P [F 2, D] 0) (z1 : ¬ lit A x P [F 2, U] 0) (z2 : (dot sa.V0 (run A x [F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h522 z0 z1 v3 z2
  have h1792 (z0 : ¬ lit A x P [T 0, F 1] 0) (z1 : lit A sa.M1 P [] 0) (z2 : (dot sa.l (run A x [T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h562 z0 t z1 z2)
    have v1 := Classical.byContradiction (fun t => h178 t)
    exact h120 v0 v1
  have h1793 (z0 : lit A x P [T 0, F 1] 0) (z1 : ¬ lit A sa.M1 P [] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h563 z0 t z1)
    have v1 := Classical.byContradiction (fun t => h178 t)
    exact h120 v0 v1
  have h1795 (z0 : lit A sa.M2 P [] 0) (z1 : ¬ lit A x P [T 0, F 2] 0) (z2 : (dot sa.r (run A x [T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h567 z1 t z0 z2)
    have v1 := Classical.byContradiction (fun t => h178 t)
    exact h120 v0 v1
  have h1801 (z0 : lit A x P [T 1, F 2] 0) (z1 : ¬ lit A sa.M2 P [] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h123 t)
    have v1 := Not.intro (fun t => h131 t v0)
    exact h578 z0 v1 z1
  have h1816 (z0 : ¬ lit A x P [D, F 0] 1) (z1 : lit A x P [D, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h169 t v0)
    have v2 := Classical.byContradiction (fun t => h32 t)
    have v3 := Not.intro (fun t => h172 t v2)
    have v4 := Not.intro (fun t => h43 t v0)
    have v5 := Classical.byContradiction (fun t => h46 t)
    have v6 := Classical.byContradiction (fun t => h445 v4 v5 t)
    have v7 := Not.intro (fun t => h602 v1 v3 v6 t)
    exact h621 z0 z1 v7
  have h1835 (z0 : ¬ lit A x P [F 2, F 2, D] 0) (z1 : ¬ lit A x P [F 2, F 2, U] 0) (z2 : (dot sa.V0 (run A x [F 2, F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h742 z0 z1 v3 z2
  have h1836 (z0 : ¬ lit A x P [F 2, T 2, D] 0) (z1 : ¬ lit A x P [F 2, T 2, U] 0) (z2 : (dot sa.V0 (run A x [F 2, T 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h752 z0 z1 v3 z2
  have h1837 (z0 : ¬ lit A x P [T 0, F 1, T 0] 0) (z1 : ¬ lit A x P [T 0, F 1, F 0] 0) (z2 : (dot sa.W (run A x [T 0, F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h762 z1 z0 v3 z2
  have h1838 (z0 : ¬ lit A x P [T 0, F 2, D] 0) (z1 : ¬ lit A x P [T 0, F 2, U] 0) (z2 : (dot sa.V0 (run A x [T 0, F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    exact h772 z0 z1 v3 z2
  have h1849 (z0 : ¬ lit A x P [T 0, D, F 0] 1) (z1 : lit A x P [T 0, D, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h402 t)
    have v1 := Not.intro (fun t => h427 t v0)
    have v2 := Classical.byContradiction (fun t => h404 t)
    have v3 := Not.intro (fun t => h428 t v2)
    have v4 := Classical.byContradiction (fun t => h22 t)
    have v5 := Not.intro (fun t => h43 t v4)
    have v6 := Classical.byContradiction (fun t => h46 t)
    have v7 := Classical.byContradiction (fun t => h445 v5 v6 t)
    have v8 := Not.intro (fun t => h787 v1 v3 v7 t)
    exact h801 z0 z1 v8
  have h1854 (z0 : ¬ lit A x P [F 0, U, F 1] 0) (z1 : lit A sa.U P [F 1] 0) (z2 : ¬ lit A x P [F 0, D, F 1] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h446 v1 v2 t)
    exact h887 z2 z0 z1 v3
  have h1855 (z0 : ¬ lit A x P [F 0, U, F 2] 0) (z1 : lit A sa.U P [F 2] 0) (z2 : ¬ lit A x P [F 0, D, F 2] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h446 v1 v2 t)
    exact h937 z2 z0 z1 v3
  have h1875 (z0 : lit A x P [F 1, D] 0) (z1 : ¬ lit A sa.m P [D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h123 t)
    have v1 := Not.intro (fun t => h131 t v0)
    exact h1058 z0 v1 z1
  have h1878 (z0 : lit A x P [F 2, D] 0) (z1 : ¬ lit A sa.n P [D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h136 t)
    have v1 := Not.intro (fun t => h161 t v0)
    exact h1068 z0 v1 z1
  have h1895 (z0 : ¬ lit B y Q [F 0, F 1] 0) (z1 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h36 t)
    exact h1196 z0 v0 z1
  have h1897 (z0 : ¬ lit B y Q [F 0, F 2] 0) (z1 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h39 t)
    exact h1201 z0 v0 z1
  have h1904 (z0 : ¬ lit B y Q [F 2, F 0] 2) (z1 : ¬ lit B sb.U Q [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h91 t)
    exact h1280 z0 v0 z1
  have h1908 (z0 : ¬ lit B y Q [T 0, F 0] 2) (z1 : ¬ lit B sb.U Q [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h114 t)
    exact h1290 z0 v0 z1
  have h1920 (z0 : ¬ lit B y Q [T 2, F 0] 2) (z1 : ¬ lit B sb.U Q [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h155 t)
    exact h1325 z0 v0 z1
  have h1923 (z0 : ¬ lit B y Q [F 0, T 0, F 1] 0) (z1 : ¬ (dot sb.V0 (run B y [F 0, T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h209 t)
    exact h1336 z0 v0 z1
  have h1931 (z0 : ¬ lit B y Q [F 1, T 1, F 2] 1) (z1 : ¬ (dot sb.V0 (run B y [F 1, T 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h298 t)
    exact h1386 z0 v0 z1
  have h1951 (z0 : ¬ lit B y Q [F 0, F 1, F 0] 0) (z1 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h221 t)
    exact h1511 z0 v0 z1
  have h1953 (z0 : ¬ lit B y Q [F 0, F 2, F 0] 0) (z1 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    exact h1516 z0 v0 z1
  have h1960 (z0 : ¬ lit B y Q [F 2, T 0] 0) (z1 : ¬ lit B sb.n Q [T 0] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h153 t)
    exact h1630 z0 v0 z1
  have h1964 (z0 : ¬ lit B y Q [F 2, T 0] 1) (z1 : ¬ lit B sb.n Q [T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h165 t)
    exact h1640 z0 v0 z1
  have h1990 (z0 : lit A sa.U P [] 1) (z1 : ¬ lit A x P [F 0, U] 1) (z2 : lit B y Q [F 0, T 2, T 0] 1) (z3 : lit B y Q [F 2, F 0, T 0] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Not.intro (fun t => h243 t v0)
    have v2 := Not.intro (fun t => h248 t z2)
    have v3 := Classical.byContradiction (fun t => h246 t)
    have v4 := Classical.byContradiction (fun t => h671 v1 v3 t)
    have v5 := Classical.byContradiction (fun t => h672 t v2 z0 v4)
    have v6 := Classical.byContradiction (fun t => h241 v1 v5 t)
    have v7 := Not.intro (fun t => h245 v6 t)
    have v8 := Classical.byContradiction (fun t => h232 t)
    have v9 := Not.intro (fun t => h234 t z2)
    have v10 := Classical.byContradiction (fun t => h229 v8 v9 t)
    have v11 := Not.intro (fun t => h235 v10 t)
    have v12 := Not.intro (fun t => h244 v5 t)
    have v13 := Classical.byContradiction (fun t => h1356 v12 z2 t)
    have v14 := Not.intro (fun t => h1357 v7 v11 t v13)
    have v15 := Classical.byContradiction (fun t => h1420 t z3 v14)
    have v16 := Not.intro (fun t => h339 t v15)
    have v17 := Classical.byContradiction (fun t => h373 t)
    have v18 := Classical.byContradiction (fun t => h1455 t v17 v14)
    have v19 := Not.intro (fun t => h376 t v18)
    have v20 := Classical.byContradiction (fun t => h22 t)
    have v21 := Not.intro (fun t => h43 t v20)
    have v22 := Classical.byContradiction (fun t => h46 t)
    have v23 := Classical.byContradiction (fun t => h446 v21 v22 t)
    have v24 := Classical.byContradiction (fun t => h457 t z1 z0 v23)
    have v25 := Classical.byContradiction (fun t => h41 v21 v24 t)
    have v26 := Classical.byContradiction (fun t => h1908 t v14)
    have v27 := Not.intro (fun t => h121 t v26)
    have v28 := Classical.byContradiction (fun t => h1083 v25 v27 t)
    have v29 := Classical.byContradiction (fun t => h1904 t v14)
    have v30 := Not.intro (fun t => h84 t v29)
    have v31 := Classical.byContradiction (fun t => h90 t)
    have v32 := Classical.byContradiction (fun t => h556 v30 v31 t)
    exact h1142 v16 v19 v28 v32
  have h1992 (z0 : ¬ lit A x P [F 0, T 0] 1) (z1 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z2 : ¬ lit A sa.U P [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h136 t)
    have v1 := Not.intro (fun t => h161 t v0)
    have v2 := Classical.byContradiction (fun t => h164 t)
    have v3 := Classical.byContradiction (fun t => h595 t v2 z2)
    have v4 := Classical.byContradiction (fun t => h159 v1 v3 t)
    have v5 := Not.intro (fun t => h163 v4 t)
    have v6 := Classical.byContradiction (fun t => h155 t)
    have v7 := Classical.byContradiction (fun t => h21 t)
    have v8 := Not.intro (fun t => h463 t z0 z2)
    have v9 := Classical.byContradiction (fun t => h18 v7 v8 t)
    have v10 := Not.intro (fun t => h24 v9 t)
    have v11 := Classical.byContradiction (fun t => h31 t)
    have v12 := Classical.byContradiction (fun t => h28 v11 z0 t)
    have v13 := Not.intro (fun t => h34 v12 t)
    have v14 := Not.intro (fun t => h1207 v10 v13 t z1)
    exact h1325 v5 v6 v14
  have h1993 (z0 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z1 : ¬ lit A sa.U P [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h1992 t z0 z1)
    have v1 := Classical.byContradiction (fun t => h465 t v0 z1)
    have v2 := Not.intro (fun t => h23 v1 t)
    have v3 := Not.intro (fun t => h33 v0 t)
    have v4 := Classical.byContradiction (fun t => h63 t)
    have v5 := Classical.byContradiction (fun t => h510 t v4 z1)
    have v6 := Not.intro (fun t => h53 v5 t)
    have v7 := Classical.byContradiction (fun t => h64 t)
    have v8 := Classical.byContradiction (fun t => h1230 v6 v7 t)
    exact h1202 v2 v3 v8 z0
  have h1994 (z0 : ¬ lit A sa.U P [] 1) (z1 : lit B y Q [F 0, T 2, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Not.intro (fun t => h1993 t z0)
    have v2 := Classical.byContradiction (fun t => h1516 t v0 v1)
    have v3 := Not.intro (fun t => h195 t v2)
    have v4 := Not.intro (fun t => h243 t v0)
    have v5 := Classical.byContradiction (fun t => h22 t)
    have v6 := Not.intro (fun t => h43 t v5)
    have v7 := Classical.byContradiction (fun t => h46 t)
    have v8 := Classical.byContradiction (fun t => h446 v6 v7 t)
    have v9 := Not.intro (fun t => h1097 v3 v4 t v8)
    have v10 := Not.intro (fun t => h1878 t v9)
    have v11 := Classical.byContradiction (fun t => h136 t)
    have v12 := Not.intro (fun t => h161 t v11)
    have v13 := Classical.byContradiction (fun t => h164 t)
    have v14 := Classical.byContradiction (fun t => h595 t v13 z0)
    have v15 := Classical.byContradiction (fun t => h159 v12 v14 t)
    have v16 := Classical.byContradiction (fun t => h233 t)
    have v17 := Classical.byContradiction (fun t => h1656 t v16 v1)
    have v18 := Not.intro (fun t => h199 t v17)
    have v19 := Classical.byContradiction (fun t => h1661 t z1 v1)
    have v20 := Not.intro (fun t => h200 t v19)
    have v21 := Not.intro (fun t => h198 v18 v20 t)
    have v22 := Classical.byContradiction (fun t => h445 v6 v7 t)
    have v23 := Not.intro (fun t => h642 v3 v18 v22 t)
    have v24 := Not.intro (fun t => h654 t v21 v23)
    have v25 := Not.intro (fun t => h248 t z1)
    have v26 := Not.intro (fun t => h673 t v25 z0)
    have v27 := Not.intro (fun t => h242 v4 v26 t)
    have v28 := Not.intro (fun t => h1102 v24 v27 t v8)
    have v29 := Classical.byContradiction (fun t => h1090 t v15 v28)
    have v30 := Classical.byContradiction (fun t => h96 v10 t v29)
    have v31 := Not.intro (fun t => h97 v30 t)
    have v32 := Classical.byContradiction (fun t => h538 v30 t z0)
    have v33 := Not.intro (fun t => h103 v32 t)
    have v34 := Classical.byContradiction (fun t => h63 t)
    have v35 := Classical.byContradiction (fun t => h510 t v34 z0)
    have v36 := Not.intro (fun t => h53 v35 t)
    have v37 := Classical.byContradiction (fun t => h64 t)
    have v38 := Classical.byContradiction (fun t => h1230 v36 v37 t)
    have v39 := Not.intro (fun t => h98 v29 t)
    have v40 := Classical.byContradiction (fun t => h91 t)
    have v41 := Classical.byContradiction (fun t => h1281 v39 v40 t)
    exact h1267 v31 v33 v38 v41
  have h1995 (z0 : ¬ (dot sa.V0 (run A x []) ≠ 0)) (z1 : ¬ lit A x P [U, F 0] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h169 t v0)
    have v2 := Not.intro (fun t => h819 t z1 z0)
    have v3 := Not.intro (fun t => h167 v1 t v2)
    have v4 := Classical.byContradiction (fun t => h177 t)
    have v5 := Classical.byContradiction (fun t => h174 v4 t z1)
    exact h806 v3 v5 z0
  have h1996 (z0 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) (z1 : lit B y Q [F 0, T 2, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Not.intro (fun t => h243 t v0)
    have v2 := Not.intro (fun t => h248 t z1)
    have v3 := Classical.byContradiction (fun t => h1994 t z1)
    have v4 := Classical.byContradiction (fun t => h246 t)
    have v5 := Classical.byContradiction (fun t => h671 v1 v4 t)
    have v6 := Classical.byContradiction (fun t => h672 t v2 v3 v5)
    have v7 := Classical.byContradiction (fun t => h241 v1 v6 t)
    have v8 := Not.intro (fun t => h245 v7 t)
    have v9 := Classical.byContradiction (fun t => h232 t)
    have v10 := Not.intro (fun t => h234 t z1)
    have v11 := Classical.byContradiction (fun t => h229 v9 v10 t)
    have v12 := Not.intro (fun t => h235 v11 t)
    have v13 := Not.intro (fun t => h244 v6 t)
    have v14 := Classical.byContradiction (fun t => h1356 v13 z1 t)
    have v15 := Not.intro (fun t => h1357 v8 v12 t v14)
    have v16 := Classical.byContradiction (fun t => h1904 t v15)
    have v17 := Not.intro (fun t => h98 t v16)
    have v18 := Classical.byContradiction (fun t => h1920 t v15)
    have v19 := Not.intro (fun t => h163 t v18)
    have v20 := Classical.byContradiction (fun t => h233 t)
    have v21 := Classical.byContradiction (fun t => h1656 t v20 z0)
    have v22 := Not.intro (fun t => h199 t v21)
    have v23 := Classical.byContradiction (fun t => h1661 t z1 z0)
    have v24 := Not.intro (fun t => h200 t v23)
    have v25 := Not.intro (fun t => h198 v22 v24 t)
    have v26 := Classical.byContradiction (fun t => h1516 t v0 z0)
    have v27 := Not.intro (fun t => h195 t v26)
    have v28 := Classical.byContradiction (fun t => h22 t)
    have v29 := Not.intro (fun t => h43 t v28)
    have v30 := Classical.byContradiction (fun t => h46 t)
    have v31 := Classical.byContradiction (fun t => h445 v29 v30 t)
    have v32 := Not.intro (fun t => h642 v27 v22 v31 t)
    have v33 := Not.intro (fun t => h654 t v25 v32)
    have v34 := Classical.byContradiction (fun t => h1105 v33 v7 t)
    have v35 := Not.intro (fun t => h1087 v17 v19 v34 t)
    have v36 := Classical.byContradiction (fun t => h1908 t v15)
    have v37 := Not.intro (fun t => h179 t v36)
    exact h1995 v35 v37
  have h1998 (z0 : ¬ (dot sa.V0 (run A x [F 2, T 2]) ≠ 0)) (z1 : ¬ lit A x P [F 2, T 2, D] 1) (z2 : ¬ lit A x P [F 2, T 2, D] 0) : False := by
    have v0 := Not.intro (fun t => h756 z2 t z0)
    have v1 := Not.intro (fun t => h761 z1 t z0)
    have v2 := Classical.byContradiction (fun t => h395 t)
    exact h392 v0 v1 v2
  have h1999 (z0 : ¬ lit A x P [F 2, T 2, D] 0) (z1 : lit B sb.n Q [T 0] 1) (z2 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z3 : lit B sb.n Q [T 0] 0) (z4 : lit A sa.U P [] 1) (z5 : ¬ lit A x P [F 2, T 2, D] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    have v4 := Not.intro (fun t => h385 z0 t z5)
    have v5 := Classical.byContradiction (fun t => h1998 t v4 z0)
    have v6 := Classical.byContradiction (fun t => h752 z0 t v3 v5)
    have v7 := Not.intro (fun t => h393 v6 t)
    have v8 := Classical.byContradiction (fun t => h1677 t v7 z3 z2)
    have v9 := Not.intro (fun t => h361 t v8)
    have v10 := Classical.byContradiction (fun t => h757 v4 t z4 v5)
    have v11 := Not.intro (fun t => h394 v10 t)
    have v12 := Classical.byContradiction (fun t => h1682 t v11 z1 z2)
    have v13 := Not.intro (fun t => h362 t v12)
    have v14 := Classical.byContradiction (fun t => h363 t)
    exact h360 v9 v13 v14
  have h2001 (z0 : ¬ lit A x P [F 2, U] 1) (z1 : ¬ lit A x P [F 2, D] 0) (z2 : lit A sa.U P [] 1) (z3 : ¬ lit A x P [F 2, D] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h104 t)
    have v1 := Classical.byContradiction (fun t => h101 t z0 v0)
    have v2 := Not.intro (fun t => h537 z3 z0 z2 t)
    exact h526 z1 v1 v2
  have h2002 (z0 : lit B y Q [F 2, F 0, T 0] 2) (z1 : lit B y Q [F 0, T 2, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h21 t)
    have v1 := Classical.byContradiction (fun t => h1994 t z1)
    have v2 := Classical.byContradiction (fun t => h1990 v1 t z1 z0)
    have v3 := Not.intro (fun t => h48 v2 t)
    have v4 := Not.intro (fun t => h248 t z1)
    have v5 := Classical.byContradiction (fun t => h228 t)
    have v6 := Not.intro (fun t => h243 t v5)
    have v7 := Classical.byContradiction (fun t => h246 t)
    have v8 := Classical.byContradiction (fun t => h671 v6 v7 t)
    have v9 := Classical.byContradiction (fun t => h672 t v4 v1 v8)
    have v10 := Not.intro (fun t => h244 v9 t)
    have v11 := Classical.byContradiction (fun t => h1355 v10 z1 t)
    have v12 := Classical.byContradiction (fun t => h1996 t z1)
    have v13 := Classical.byContradiction (fun t => h1202 t v3 v11 v12)
    have v14 := Not.intro (fun t => h23 t v13)
    have v15 := Classical.byContradiction (fun t => h241 v6 v9 t)
    have v16 := Not.intro (fun t => h245 v15 t)
    have v17 := Classical.byContradiction (fun t => h232 t)
    have v18 := Not.intro (fun t => h234 t z1)
    have v19 := Classical.byContradiction (fun t => h229 v17 v18 t)
    have v20 := Not.intro (fun t => h235 v19 t)
    have v21 := Classical.byContradiction (fun t => h1356 v10 z1 t)
    have v22 := Not.intro (fun t => h1357 v16 v20 t v21)
    have v23 := Classical.byContradiction (fun t => h1908 t v22)
    have v24 := Not.intro (fun t => h106 t v23)
    have v25 := Classical.byContradiction (fun t => h1420 t z0 v22)
    have v26 := Not.intro (fun t => h333 t v25)
    have v27 := Classical.byContradiction (fun t => h373 t)
    have v28 := Classical.byContradiction (fun t => h1455 t v27 v22)
    have v29 := Not.intro (fun t => h365 t v28)
    have v30 := Classical.byContradiction (fun t => h1904 t v22)
    have v31 := Not.intro (fun t => h84 t v30)
    have v32 := Classical.byContradiction (fun t => h90 t)
    have v33 := Classical.byContradiction (fun t => h556 v31 v32 t)
    have v34 := Not.intro (fun t => h847 v26 v29 t v33)
    have v35 := Not.intro (fun t => h823 t v24 v34)
    exact h18 v0 v14 v35
  have h2003 (z0 : lit B y Q [F 2, F 0] 1) (z1 : lit A x P [F 2, T 2, D] 0) (z2 : ¬ lit A x P [F 2, F 2, D] 2) (z3 : (dot sa.V0 (run A x []) ≠ 0)) (z4 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z5 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z6 : ¬ lit A x P [F 2, D] 2) (z7 : ¬ lit B y Q [T 2, F 0] 1) : False := by
    have v0 := Not.intro (fun t => h97 t z0)
    have v1 := Not.intro (fun t => h94 t v0 z6)
    have v2 := Classical.byContradiction (fun t => h136 t)
    have v3 := Not.intro (fun t => h161 t v2)
    have v4 := Not.intro (fun t => h1067 v1 v3 t z3)
    have v5 := Classical.byContradiction (fun t => h1130 t z1 v4)
    have v6 := Classical.byContradiction (fun t => h1493 z0 z7 t)
    have v7 := Classical.byContradiction (fun t => h1557 t z4 v6 z5)
    have v8 := Not.intro (fun t => h356 t v7)
    exact h352 v5 v8 z2
  have h2004 (z0 : ¬ lit A x P [F 2, D] 0) (z1 : ¬ lit A x P [F 2, U] 1) (z2 : lit A sa.U P [] 1) (z3 : ¬ lit A x P [F 2, D] 2) : False := by
    have v0 := Not.intro (fun t => h95 z0 t z3)
    exact h2001 z1 z0 z2 v0
  have h2007 (z0 : lit B y Q [F 2, T 2, T 0] 0) (z1 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z2 : lit B sb.U Q [] 1) (z3 : ¬ lit B y Q [F 2, T 2, F 0] 0) : False := by
    have v0 := Not.intro (fun t => h393 t z0)
    have v1 := Classical.byContradiction (fun t => h395 t)
    have v2 := Classical.byContradiction (fun t => h392 v0 t v1)
    have v3 := Classical.byContradiction (fun t => h1461 z3 z0 t)
    have v4 := Classical.byContradiction (fun t => h1462 z1 t z2 v3)
    exact h394 v2 v4
  have h2008 (z0 : lit A x P [F 2, T 2, D] 1) (z1 : ¬ lit A x P [F 2, F 2, D] 2) (z2 : lit B sb.U Q [] 1) (z3 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z4 : ¬ lit B y Q [T 2, F 0] 1) (z5 : (dot sa.V0 (run A x []) ≠ 0)) (z6 : ¬ lit A x P [F 2, D] 2) (z7 : ¬ lit A x P [F 2, T 2, D] 2) : False := by
    have v0 := Not.intro (fun t => h388 z0 t)
    have v1 := Classical.byContradiction (fun t => h385 t z0 z7)
    have v2 := Not.intro (fun t => h387 v1 t)
    have v3 := Not.intro (fun t => h2007 t v0 z2 v2)
    have v4 := Not.intro (fun t => h2003 t v1 z1 z5 v0 z3 z6 z4)
    have v5 := Classical.byContradiction (fun t => h1267 v4 t z2 z3)
    have v6 := Not.intro (fun t => h103 t v5)
    have v7 := Classical.byContradiction (fun t => h104 t)
    have v8 := Classical.byContradiction (fun t => h101 t v6 v7)
    have v9 := Not.intro (fun t => h102 v8 t)
    have v10 := Classical.byContradiction (fun t => h153 t)
    have v11 := Classical.byContradiction (fun t => h1630 v9 v10 t)
    have v12 := Classical.byContradiction (fun t => h1677 t v3 v11 z3)
    have v13 := Classical.byContradiction (fun t => h1631 v9 v10 t)
    have v14 := Not.intro (fun t => h1492 v4 z4 t v13)
    have v15 := Not.intro (fun t => h1558 t v0 v14)
    have v16 := Not.intro (fun t => h361 t v12)
    have v17 := Classical.byContradiction (fun t => h363 t)
    have v18 := Classical.byContradiction (fun t => h360 v16 t v17)
    have v19 := Not.intro (fun t => h362 v18 t)
    have v20 := Not.intro (fun t => h1432 v15 v19 z2 t)
    have v21 := Classical.byContradiction (fun t => h1426 t v12 v20)
    have v22 := Not.intro (fun t => h355 t v21)
    have v23 := Classical.byContradiction (fun t => h22 t)
    have v24 := Not.intro (fun t => h43 t v23)
    have v25 := Classical.byContradiction (fun t => h46 t)
    have v26 := Classical.byContradiction (fun t => h445 v24 v25 t)
    have v27 := Not.intro (fun t => h742 v22 v16 v26 t)
    have v28 := Classical.byContradiction (fun t => h751 t v18 v27)
    exact h353 v22 v28 z1
  have h2009 (z0 : ¬ lit B y Q [F 2, F 2, T 0] 1) (z1 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z2 : lit B sb.U Q [] 1) (z3 : ¬ lit A x P [F 2, T 2, D] 0) (z4 : ¬ lit B y Q [T 2, F 0] 1) (z5 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z6 : ¬ lit B y Q [F 2, T 2, T 0] 0) (z7 : ¬ lit A x P [F 2, D] 2) (z8 : lit A sa.U P [] 1) (z9 : (dot sa.W (run A x [F 2]) ≠ 0)) (z10 : ¬ lit B y Q [F 2, T 2, T 0] 1) : False := by
    have v0 := Not.intro (fun t => h1682 z0 z10 t z5)
    have v1 := Classical.byContradiction (fun t => h1964 t v0)
    have v2 := Not.intro (fun t => h103 t v1)
    have v3 := Classical.byContradiction (fun t => h2004 t v2 z8 z7)
    have v4 := Classical.byContradiction (fun t => h136 t)
    have v5 := Not.intro (fun t => h161 t v4)
    have v6 := Classical.byContradiction (fun t => h1068 v3 v5 t)
    have v7 := Classical.byContradiction (fun t => h94 v3 t z7)
    have v8 := Classical.byContradiction (fun t => h539 v7 v2 t)
    have v9 := Classical.byContradiction (fun t => h1127 t z3 v6 v8)
    have v10 := Not.intro (fun t => h355 v9 t)
    have v11 := Classical.byContradiction (fun t => h104 t)
    have v12 := Classical.byContradiction (fun t => h101 t v2 v11)
    have v13 := Not.intro (fun t => h102 v12 t)
    have v14 := Classical.byContradiction (fun t => h153 t)
    have v15 := Classical.byContradiction (fun t => h1630 v13 v14 t)
    have v16 := Classical.byContradiction (fun t => h1677 t z6 v15 z5)
    have v17 := Classical.byContradiction (fun t => h1426 v10 v16 t)
    have v18 := Classical.byContradiction (fun t => h1432 t z0 z2 v17)
    have v19 := Not.intro (fun t => h89 t v1)
    have v20 := Classical.byContradiction (fun t => h542 t v19 z8 z9)
    have v21 := Not.intro (fun t => h83 v20 t)
    have v22 := Classical.byContradiction (fun t => h1631 v13 v14 t)
    have v23 := Not.intro (fun t => h1492 v21 z4 t v22)
    exact h1558 v18 z1 v23
  have h2010 (z0 : ¬ lit A x P [F 2, U] 0) (z1 : ¬ lit A x P [F 2, D] 2) (z2 : lit B sb.U Q [] 1) (z3 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h104 t)
    have v1 := Classical.byContradiction (fun t => h101 z0 t v0)
    have v2 := Not.intro (fun t => h103 v1 t)
    have v3 := Classical.byContradiction (fun t => h1267 t v2 z2 z3)
    have v4 := Not.intro (fun t => h97 t v3)
    have v5 := Classical.byContradiction (fun t => h541 v4 v1 t)
    have v6 := Classical.byContradiction (fun t => h1787 t z0 v5)
    exact h94 v6 v4 z1
  have h2011 (z0 : lit B y Q [F 0, T 2, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h364 t)
    have v1 := Classical.byContradiction (fun t => h228 t)
    have v2 := Not.intro (fun t => h243 t v1)
    have v3 := Not.intro (fun t => h248 t z0)
    have v4 := Classical.byContradiction (fun t => h1994 t z0)
    have v5 := Classical.byContradiction (fun t => h246 t)
    have v6 := Classical.byContradiction (fun t => h671 v2 v5 t)
    have v7 := Classical.byContradiction (fun t => h672 t v3 v4 v6)
    have v8 := Classical.byContradiction (fun t => h241 v2 v7 t)
    have v9 := Not.intro (fun t => h245 v8 t)
    have v10 := Classical.byContradiction (fun t => h232 t)
    have v11 := Not.intro (fun t => h234 t z0)
    have v12 := Classical.byContradiction (fun t => h229 v10 v11 t)
    have v13 := Not.intro (fun t => h235 v12 t)
    have v14 := Not.intro (fun t => h244 v7 t)
    have v15 := Classical.byContradiction (fun t => h1356 v14 z0 t)
    have v16 := Not.intro (fun t => h1357 v9 v13 t v15)
    have v17 := Classical.byContradiction (fun t => h1445 t v0 v16)
    have v18 := Not.intro (fun t => h357 t v17)
    have v19 := Classical.byContradiction (fun t => h1355 v14 z0 t)
    have v20 := Not.intro (fun t => h2002 t z0)
    have v21 := Classical.byContradiction (fun t => h373 t)
    have v22 := Classical.byContradiction (fun t => h1696 v20 v21 t)
    have v23 := Classical.byContradiction (fun t => h135 t)
    have v24 := Classical.byContradiction (fun t => h1920 t v16)
    have v25 := Not.intro (fun t => h138 t v24)
    have v26 := Classical.byContradiction (fun t => h132 v23 t v25)
    have v27 := Not.intro (fun t => h137 v26 t)
    have v28 := Classical.byContradiction (fun t => h1908 t v16)
    have v29 := Not.intro (fun t => h179 t v28)
    have v30 := Classical.byContradiction (fun t => h1995 t v29)
    have v31 := Classical.byContradiction (fun t => h1904 t v16)
    have v32 := Not.intro (fun t => h98 t v31)
    have v33 := Classical.byContradiction (fun t => h396 t)
    have v34 := Classical.byContradiction (fun t => h1470 t v33 v16)
    have v35 := Not.intro (fun t => h389 t v34)
    have v36 := Not.intro (fun t => h2008 t v18 v19 v22 v27 v30 v32 v35)
    have v37 := Not.intro (fun t => h384 t v36 v35)
    have v38 := Classical.byContradiction (fun t => h165 t)
    have v39 := Classical.byContradiction (fun t => h2010 t v32 v19 v22)
    have v40 := Not.intro (fun t => h102 v39 t)
    have v41 := Classical.byContradiction (fun t => h153 t)
    have v42 := Classical.byContradiction (fun t => h1630 v40 v41 t)
    have v43 := Not.intro (fun t => h1999 v37 t v22 v42 v4 v35)
    have v44 := Classical.byContradiction (fun t => h1640 t v38 v43)
    have v45 := Not.intro (fun t => h103 t v44)
    have v46 := Classical.byContradiction (fun t => h2004 t v45 v4 v32)
    have v47 := Classical.byContradiction (fun t => h136 t)
    have v48 := Not.intro (fun t => h161 t v47)
    have v49 := Classical.byContradiction (fun t => h1068 v46 v48 t)
    have v50 := Classical.byContradiction (fun t => h94 v46 t v32)
    have v51 := Classical.byContradiction (fun t => h539 v50 v45 t)
    have v52 := Classical.byContradiction (fun t => h1127 t v37 v49 v51)
    have v53 := Classical.byContradiction (fun t => h352 v52 t v18)
    have v54 := Classical.byContradiction (fun t => h1998 t v36 v37)
    have v55 := Classical.byContradiction (fun t => h757 v36 t v4 v54)
    have v56 := Not.intro (fun t => h394 v55 t)
    have v57 := Not.intro (fun t => h1683 t v56 v43)
    have v58 := Classical.byContradiction (fun t => h22 t)
    have v59 := Not.intro (fun t => h43 t v58)
    have v60 := Classical.byContradiction (fun t => h46 t)
    have v61 := Classical.byContradiction (fun t => h445 v59 v60 t)
    have v62 := Classical.byContradiction (fun t => h752 v37 t v61 v54)
    have v63 := Not.intro (fun t => h393 v62 t)
    have v64 := Not.intro (fun t => h84 t v31)
    have v65 := Classical.byContradiction (fun t => h90 t)
    have v66 := Classical.byContradiction (fun t => h556 v64 v65 t)
    have v67 := Classical.byContradiction (fun t => h2009 v57 t v19 v37 v27 v22 v63 v32 v4 v66 v56)
    have v68 := Not.intro (fun t => h89 t v44)
    have v69 := Classical.byContradiction (fun t => h542 t v68 v4 v66)
    have v70 := Not.intro (fun t => h83 v69 t)
    have v71 := Classical.byContradiction (fun t => h1631 v40 v41 t)
    have v72 := Not.intro (fun t => h1492 v70 v27 t v71)
    have v73 := Classical.byContradiction (fun t => h1560 t v67 v72)
    exact h356 v53 v73
  have h2012 (z0 : lit B y Q [F 0, T 0] 2) (z1 : lit A sa.U P [] 2) (z2 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z3 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Not.intro (fun t => h49 t z0)
    have v3 := Classical.byContradiction (fun t => h46 t)
    have v4 := Classical.byContradiction (fun t => h446 v1 v3 t)
    have v5 := Classical.byContradiction (fun t => h467 t v2 z1 v4)
    have v6 := Classical.byContradiction (fun t => h42 v1 t v5)
    have v7 := Not.intro (fun t => h44 v6 t)
    have v8 := Classical.byContradiction (fun t => h31 t)
    have v9 := Not.intro (fun t => h34 t z0)
    have v10 := Classical.byContradiction (fun t => h28 v8 t v9)
    have v11 := Not.intro (fun t => h33 v10 t)
    exact h1202 v7 v11 z3 z2
  have h2013 (z0 : lit B y Q [F 0, F 0] 2) (z1 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z2 : lit B sb.U Q [] 1) (z3 : lit A sa.U P [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Not.intro (fun t => h45 t z0)
    have v3 := Not.intro (fun t => h41 v1 t v2)
    have v4 := Classical.byContradiction (fun t => h46 t)
    have v5 := Classical.byContradiction (fun t => h446 v1 v4 t)
    have v6 := Classical.byContradiction (fun t => h457 v3 t z3 v5)
    have v7 := Classical.byContradiction (fun t => h21 t)
    have v8 := Not.intro (fun t => h24 t z0)
    have v9 := Classical.byContradiction (fun t => h18 v7 t v8)
    have v10 := Not.intro (fun t => h23 v9 t)
    have v11 := Classical.byContradiction (fun t => h1202 v10 t z2 z1)
    exact h48 v6 v11
  have h2017 (z0 : lit B y Q [F 2, T 2, T 0] 0) (z1 : ¬ lit A sa.U P [] 1) (z2 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z3 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h2007 z0 z2 z3 t)
    have v1 := Not.intro (fun t => h387 t v0)
    have v2 := Not.intro (fun t => h393 t z0)
    have v3 := Classical.byContradiction (fun t => h395 t)
    have v4 := Classical.byContradiction (fun t => h392 v2 t v3)
    have v5 := Classical.byContradiction (fun t => h760 t v4 z1)
    have v6 := Classical.byContradiction (fun t => h385 v1 v5 t)
    have v7 := Classical.byContradiction (fun t => h396 t)
    have v8 := Not.intro (fun t => h394 v4 t)
    have v9 := Not.intro (fun t => h1462 z2 v8 z3 t)
    have v10 := Classical.byContradiction (fun t => h1471 t v7 v9)
    exact h389 v6 v10
  have h2019 (z0 : ¬ (dot sb.V0 (run B y [F 2, F 2]) ≠ 0)) (z1 : lit B y Q [F 2, F 2, T 0] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h1426 t z1 z0)
    have v1 := Not.intro (fun t => h355 t v0)
    have v2 := Not.intro (fun t => h361 t z1)
    have v3 := Classical.byContradiction (fun t => h363 t)
    have v4 := Classical.byContradiction (fun t => h360 v2 t v3)
    have v5 := Classical.byContradiction (fun t => h22 t)
    have v6 := Not.intro (fun t => h43 t v5)
    have v7 := Classical.byContradiction (fun t => h46 t)
    have v8 := Classical.byContradiction (fun t => h445 v6 v7 t)
    have v9 := Not.intro (fun t => h742 v1 v2 v8 t)
    have v10 := Classical.byContradiction (fun t => h751 t v4 v9)
    have v11 := Classical.byContradiction (fun t => h364 t)
    have v12 := Classical.byContradiction (fun t => h1446 t v11 z0)
    have v13 := Not.intro (fun t => h357 t v12)
    exact h353 v1 v10 v13
  have h2020 (z0 : lit B y Q [F 0, T 0] 2) (z1 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h21 t)
    have v1 := Not.intro (fun t => h34 t z0)
    have v2 := Not.intro (fun t => h2012 z0 t z1 z2)
    have v3 := Not.intro (fun t => h473 t v1 v2)
    have v4 := Classical.byContradiction (fun t => h18 v0 t v3)
    have v5 := Classical.byContradiction (fun t => h31 t)
    have v6 := Classical.byContradiction (fun t => h28 v5 t v1)
    have v7 := Not.intro (fun t => h33 v6 t)
    have v8 := Classical.byContradiction (fun t => h1202 t v7 z2 z1)
    exact h23 v4 v8
  have h2022 (z0 : lit B y Q [F 2, F 2, T 0] 0) (z1 : ¬ lit A sa.U P [] 1) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Not.intro (fun t => h361 t z0)
    have v1 := Classical.byContradiction (fun t => h363 t)
    have v2 := Classical.byContradiction (fun t => h360 v0 t v1)
    have v3 := Classical.byContradiction (fun t => h750 t v2 z1)
    have v4 := Not.intro (fun t => h362 v2 t)
    have v5 := Classical.byContradiction (fun t => h2019 t z0)
    have v6 := Classical.byContradiction (fun t => h1432 t v4 z2 v5)
    exact h356 v3 v6
  have h2023 (z0 : ¬ lit A sa.U P [] 1) (z1 : lit B sb.n Q [T 0] 0) (z2 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z3 : lit B sb.U Q [] 1) : False := by
    have v0 := Not.intro (fun t => h2022 t z0 z3)
    have v1 := Classical.byContradiction (fun t => h1677 v0 t z1 z2)
    have v2 := Not.intro (fun t => h393 t v1)
    have v3 := Classical.byContradiction (fun t => h2017 v1 z0 t z3)
    have v4 := Not.intro (fun t => h388 t v3)
    have v5 := Not.intro (fun t => h760 v4 t z0)
    have v6 := Classical.byContradiction (fun t => h395 t)
    exact h392 v2 v5 v6
  have h2024 (z0 : (dot sb.V0 (run B y [F 0]) ≠ 0)) (z1 : lit B sb.U Q [] 2) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h1993 z0 t)
    have v1 := Not.intro (fun t => h2013 t z0 z2 v0)
    have v2 := Not.intro (fun t => h2020 t z0 z2)
    exact h1207 v1 v2 z1 z0
  have h2025 (z0 : ¬ lit B y Q [F 2, F 2, T 0] 0) (z1 : ¬ lit A x P [F 2, T 2, D] 1) (z2 : ¬ lit A x P [F 2, D] 2) (z3 : lit B sb.U Q [] 1) (z4 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h2010 t z2 z3 z4)
    have v1 := Not.intro (fun t => h102 v0 t)
    have v2 := Classical.byContradiction (fun t => h153 t)
    have v3 := Classical.byContradiction (fun t => h1630 v1 v2 t)
    have v4 := Classical.byContradiction (fun t => h1677 z0 t v3 z4)
    have v5 := Not.intro (fun t => h393 t v4)
    have v6 := Classical.byContradiction (fun t => h395 t)
    have v7 := Classical.byContradiction (fun t => h392 v5 t v6)
    have v8 := Classical.byContradiction (fun t => h761 z1 v7 t)
    have v9 := Classical.byContradiction (fun t => h1836 t v5 v8)
    have v10 := Classical.byContradiction (fun t => h228 t)
    have v11 := Classical.byContradiction (fun t => h384 v9 z1 t)
    have v12 := Not.intro (fun t => h389 v11 t)
    have v13 := Classical.byContradiction (fun t => h396 t)
    have v14 := Classical.byContradiction (fun t => h1470 v12 v13 t)
    have v15 := Not.intro (fun t => h2024 t v14 z3)
    have v16 := Classical.byContradiction (fun t => h1516 t v10 v15)
    have v17 := Not.intro (fun t => h195 t v16)
    have v18 := Not.intro (fun t => h243 t v10)
    have v19 := Classical.byContradiction (fun t => h22 t)
    have v20 := Not.intro (fun t => h43 t v19)
    have v21 := Classical.byContradiction (fun t => h46 t)
    have v22 := Classical.byContradiction (fun t => h446 v20 v21 t)
    have v23 := Not.intro (fun t => h1097 v17 v18 t v22)
    have v24 := Classical.byContradiction (fun t => h1130 t v9 v23)
    have v25 := Classical.byContradiction (fun t => h364 t)
    have v26 := Not.intro (fun t => h355 v24 t)
    have v27 := Not.intro (fun t => h387 v9 t)
    have v28 := Classical.byContradiction (fun t => h1460 v27 v4 t)
    have v29 := Not.intro (fun t => h1422 v26 z0 v28 t)
    have v30 := Classical.byContradiction (fun t => h1446 t v25 v29)
    have v31 := Not.intro (fun t => h357 t v30)
    have v32 := Classical.byContradiction (fun t => h352 v24 t v31)
    have v33 := Not.intro (fun t => h394 v7 t)
    have v34 := Not.intro (fun t => h1878 t v23)
    have v35 := Classical.byContradiction (fun t => h2023 t v3 z4 z3)
    have v36 := Classical.byContradiction (fun t => h2004 v34 t v35 z2)
    have v37 := Not.intro (fun t => h103 v36 t)
    have v38 := Classical.byContradiction (fun t => h165 t)
    have v39 := Classical.byContradiction (fun t => h1640 v37 v38 t)
    have v40 := Classical.byContradiction (fun t => h1682 t v33 v39 z4)
    have v41 := Classical.byContradiction (fun t => h1436 t v40 v29)
    exact h356 v32 v41
  have h2026 (z0 : ¬ lit A x P [F 2, T 2, D] 1) (z1 : ¬ lit A x P [F 2, D] 2) (z2 : lit B sb.U Q [] 1) (z3 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h2025 t z0 z1 z2 z3)
    have v1 := Not.intro (fun t => h361 t v0)
    have v2 := Classical.byContradiction (fun t => h363 t)
    have v3 := Classical.byContradiction (fun t => h360 v1 t v2)
    have v4 := Not.intro (fun t => h362 v3 t)
    have v5 := Classical.byContradiction (fun t => h2019 t v0)
    have v6 := Classical.byContradiction (fun t => h1432 t v4 z2 v5)
    have v7 := Not.intro (fun t => h356 t v6)
    have v8 := Classical.byContradiction (fun t => h751 v7 v3 t)
    have v9 := Classical.byContradiction (fun t => h1835 t v1 v8)
    have v10 := Classical.byContradiction (fun t => h228 t)
    have v11 := Classical.byContradiction (fun t => h352 v9 v7 t)
    have v12 := Not.intro (fun t => h357 v11 t)
    have v13 := Classical.byContradiction (fun t => h364 t)
    have v14 := Classical.byContradiction (fun t => h1445 v12 v13 t)
    have v15 := Not.intro (fun t => h2024 t v14 z2)
    have v16 := Classical.byContradiction (fun t => h1516 t v10 v15)
    have v17 := Not.intro (fun t => h195 t v16)
    have v18 := Not.intro (fun t => h243 t v10)
    have v19 := Classical.byContradiction (fun t => h22 t)
    have v20 := Not.intro (fun t => h43 t v19)
    have v21 := Classical.byContradiction (fun t => h46 t)
    have v22 := Classical.byContradiction (fun t => h446 v20 v21 t)
    have v23 := Not.intro (fun t => h1097 v17 v18 t v22)
    have v24 := Classical.byContradiction (fun t => h1128 v9 t v23)
    have v25 := Not.intro (fun t => h387 v24 t)
    have v26 := Not.intro (fun t => h347 t v0)
    have v27 := Classical.byContradiction (fun t => h233 t)
    have v28 := Classical.byContradiction (fun t => h1656 t v27 v15)
    have v29 := Not.intro (fun t => h192 t v28)
    have v30 := Classical.byContradiction (fun t => h232 t)
    have v31 := Classical.byContradiction (fun t => h980 v29 v30 t)
    have v32 := Not.intro (fun t => h1878 t v23)
    have v33 := Classical.byContradiction (fun t => h2010 t z1 z2 z3)
    have v34 := Classical.byContradiction (fun t => h526 v32 v33 t)
    have v35 := Classical.byContradiction (fun t => h982 v26 t v31 v34)
    have v36 := Not.intro (fun t => h382 v35 t)
    have v37 := Not.intro (fun t => h355 v9 t)
    have v38 := Classical.byContradiction (fun t => h1425 v37 v0 t)
    have v39 := Classical.byContradiction (fun t => h384 v24 z0 t)
    have v40 := Not.intro (fun t => h389 v39 t)
    have v41 := Classical.byContradiction (fun t => h396 t)
    have v42 := Classical.byContradiction (fun t => h1471 v40 v41 t)
    exact h1457 v25 v36 v38 v42
  have h2027 (z0 : lit B y Q [F 2, F 2, T 0] 0) (z1 : ¬ lit A sa.n P [D] 0) (z2 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z3 : lit B sb.n Q [T 0] 1) (z4 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z5 : lit B sb.U Q [] 1) (z6 : lit A sa.n P [T 0] 0) (z7 : (dot sa.V0 (run A x [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h361 t z0)
    have v1 := Classical.byContradiction (fun t => h363 t)
    have v2 := Classical.byContradiction (fun t => h360 v0 t v1)
    have v3 := Not.intro (fun t => h362 v2 t)
    have v4 := Classical.byContradiction (fun t => h2019 t z0)
    have v5 := Classical.byContradiction (fun t => h1432 t v3 z5 v4)
    have v6 := Not.intro (fun t => h356 t v5)
    have v7 := Classical.byContradiction (fun t => h751 v6 v2 t)
    have v8 := Classical.byContradiction (fun t => h1835 t v0 v7)
    have v9 := Classical.byContradiction (fun t => h1128 v8 t z1)
    have v10 := Not.intro (fun t => h347 t z0)
    have v11 := Classical.byContradiction (fun t => h982 v10 t z6 z7)
    have v12 := Not.intro (fun t => h382 v11 t)
    have v13 := Not.intro (fun t => h355 v8 t)
    have v14 := Classical.byContradiction (fun t => h1425 v13 z0 t)
    have v15 := Classical.byContradiction (fun t => h1682 v3 t z3 z4)
    have v16 := Classical.byContradiction (fun t => h1466 z2 v15 t)
    have v17 := Classical.byContradiction (fun t => h1457 t v12 v14 v16)
    exact h387 v9 v17
  have h2028 (z0 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) (z1 : ¬ lit A x P [F 2, D] 2) (z2 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z3 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Classical.byContradiction (fun t => h1516 t v0 z0)
    have v2 := Not.intro (fun t => h195 t v1)
    have v3 := Not.intro (fun t => h243 t v0)
    have v4 := Classical.byContradiction (fun t => h22 t)
    have v5 := Not.intro (fun t => h43 t v4)
    have v6 := Classical.byContradiction (fun t => h46 t)
    have v7 := Classical.byContradiction (fun t => h446 v5 v6 t)
    have v8 := Not.intro (fun t => h1097 v2 v3 t v7)
    have v9 := Classical.byContradiction (fun t => h2026 t z1 z3 z2)
    have v10 := Not.intro (fun t => h388 v9 t)
    have v11 := Not.intro (fun t => h1878 t v8)
    have v12 := Not.intro (fun t => h95 v11 t z1)
    have v13 := Classical.byContradiction (fun t => h2010 t z1 z3 z2)
    have v14 := Not.intro (fun t => h102 v13 t)
    have v15 := Classical.byContradiction (fun t => h153 t)
    have v16 := Classical.byContradiction (fun t => h1630 v14 v15 t)
    have v17 := Classical.byContradiction (fun t => h2023 t v16 z2 z3)
    have v18 := Classical.byContradiction (fun t => h526 v11 v13 t)
    have v19 := Classical.byContradiction (fun t => h537 v12 t v17 v18)
    have v20 := Not.intro (fun t => h103 v19 t)
    have v21 := Classical.byContradiction (fun t => h165 t)
    have v22 := Classical.byContradiction (fun t => h1640 v20 v21 t)
    have v23 := Classical.byContradiction (fun t => h233 t)
    have v24 := Classical.byContradiction (fun t => h1656 t v23 z0)
    have v25 := Not.intro (fun t => h192 t v24)
    have v26 := Classical.byContradiction (fun t => h232 t)
    have v27 := Classical.byContradiction (fun t => h980 v25 v26 t)
    have v28 := Not.intro (fun t => h2027 t v8 v10 v22 z2 z3 v27 v18)
    have v29 := Classical.byContradiction (fun t => h1677 v28 t v16 z2)
    have v30 := Classical.byContradiction (fun t => h2007 v29 v10 z3 t)
    have v31 := Not.intro (fun t => h387 t v30)
    have v32 := Classical.byContradiction (fun t => h1999 v31 v22 z2 v16 v17 t)
    have v33 := Not.intro (fun t => h389 v32 t)
    have v34 := Classical.byContradiction (fun t => h396 t)
    have v35 := Not.intro (fun t => h393 t v29)
    have v36 := Classical.byContradiction (fun t => h445 v5 v6 t)
    have v37 := Not.intro (fun t => h752 v31 v35 v36 t)
    have v38 := Classical.byContradiction (fun t => h759 v9 t v37)
    have v39 := Not.intro (fun t => h394 v38 t)
    have v40 := Not.intro (fun t => h1462 v10 v39 z3 t)
    exact h1471 v33 v34 v40
  have h2029 (z0 : ¬ lit A x P [F 2, D] 2) (z1 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h135 t)
    have v1 := Classical.byContradiction (fun t => h155 t)
    have v2 := Classical.byContradiction (fun t => h2028 t z0 z1 z2)
    have v3 := Not.intro (fun t => h2024 v2 t z2)
    have v4 := Classical.byContradiction (fun t => h1325 t v1 v3)
    have v5 := Not.intro (fun t => h138 t v4)
    have v6 := Classical.byContradiction (fun t => h132 v0 t v5)
    have v7 := Classical.byContradiction (fun t => h2026 t z0 z2 z1)
    have v8 := Classical.byContradiction (fun t => h364 t)
    have v9 := Classical.byContradiction (fun t => h1445 t v8 v3)
    have v10 := Not.intro (fun t => h357 t v9)
    have v11 := Classical.byContradiction (fun t => h114 t)
    have v12 := Classical.byContradiction (fun t => h1290 t v11 v3)
    have v13 := Not.intro (fun t => h179 t v12)
    have v14 := Classical.byContradiction (fun t => h1995 t v13)
    have v15 := Classical.byContradiction (fun t => h396 t)
    have v16 := Classical.byContradiction (fun t => h1470 t v15 v3)
    have v17 := Not.intro (fun t => h389 t v16)
    have v18 := Classical.byContradiction (fun t => h2008 v7 v10 z2 z1 t v14 z0 v17)
    exact h137 v6 v18
  have h2030 (z0 : ¬ lit A x P [F 2, T 2, D] 0) (z1 : ¬ lit A x P [F 2, T 2, U] 0) (z2 : ¬ lit A x P [F 2, T 2, D] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Classical.byContradiction (fun t => h46 t)
    have v3 := Classical.byContradiction (fun t => h445 v1 v2 t)
    have v4 := Not.intro (fun t => h752 z0 z1 v3 t)
    have v5 := Not.intro (fun t => h385 z0 t z2)
    exact h1998 v4 v5 z0
  have h2031 (z0 : lit B y Q [F 2, T 2, T 0] 0) (z1 : ¬ lit A x P [F 2, T 2, D] 2) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Not.intro (fun t => h393 t z0)
    have v1 := Classical.byContradiction (fun t => h2030 t v0 z1)
    have v2 := Classical.byContradiction (fun t => h384 v1 t z1)
    have v3 := Not.intro (fun t => h388 v2 t)
    have v4 := Classical.byContradiction (fun t => h395 t)
    have v5 := Classical.byContradiction (fun t => h392 v0 t v4)
    have v6 := Not.intro (fun t => h394 v5 t)
    have v7 := Not.intro (fun t => h387 v1 t)
    have v8 := Classical.byContradiction (fun t => h1461 v7 z0 t)
    exact h1462 v3 v6 z2 v8
  have h2032 (z0 : ¬ lit A x P [F 2, T 2, D] 2) (z1 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h135 t)
    have v1 := Classical.byContradiction (fun t => h228 t)
    have v2 := Classical.byContradiction (fun t => h2029 t z1 z2)
    have v3 := Not.intro (fun t => h98 v2 t)
    have v4 := Classical.byContradiction (fun t => h91 t)
    have v5 := Classical.byContradiction (fun t => h1280 v3 v4 t)
    have v6 := Not.intro (fun t => h2024 t v5 z2)
    have v7 := Classical.byContradiction (fun t => h1516 t v1 v6)
    have v8 := Not.intro (fun t => h195 t v7)
    have v9 := Not.intro (fun t => h243 t v1)
    have v10 := Classical.byContradiction (fun t => h22 t)
    have v11 := Not.intro (fun t => h43 t v10)
    have v12 := Classical.byContradiction (fun t => h46 t)
    have v13 := Classical.byContradiction (fun t => h446 v11 v12 t)
    have v14 := Not.intro (fun t => h1097 v8 v9 t v13)
    have v15 := Not.intro (fun t => h1878 t v14)
    have v16 := Classical.byContradiction (fun t => h96 v15 t v2)
    have v17 := Not.intro (fun t => h97 v16 t)
    have v18 := Not.intro (fun t => h2031 t z0 z2)
    have v19 := Classical.byContradiction (fun t => h1267 v17 t z2 z1)
    have v20 := Not.intro (fun t => h103 t v19)
    have v21 := Classical.byContradiction (fun t => h539 v16 v20 t)
    have v22 := Classical.byContradiction (fun t => h1787 v15 t v21)
    have v23 := Not.intro (fun t => h102 v22 t)
    have v24 := Classical.byContradiction (fun t => h153 t)
    have v25 := Classical.byContradiction (fun t => h1630 v23 v24 t)
    have v26 := Classical.byContradiction (fun t => h1677 t v18 v25 z1)
    have v27 := Not.intro (fun t => h361 t v26)
    have v28 := Classical.byContradiction (fun t => h363 t)
    have v29 := Classical.byContradiction (fun t => h360 v27 t v28)
    have v30 := Not.intro (fun t => h362 v29 t)
    have v31 := Classical.byContradiction (fun t => h2019 t v26)
    have v32 := Classical.byContradiction (fun t => h1432 t v30 z2 v31)
    have v33 := Not.intro (fun t => h356 t v32)
    have v34 := Classical.byContradiction (fun t => h751 v33 v29 t)
    have v35 := Classical.byContradiction (fun t => h1835 t v27 v34)
    have v36 := Classical.byContradiction (fun t => h1128 v35 t v14)
    have v37 := Classical.byContradiction (fun t => h384 v36 t z0)
    have v38 := Not.intro (fun t => h388 v37 t)
    have v39 := Classical.byContradiction (fun t => h1558 v32 v38 t)
    have v40 := Classical.byContradiction (fun t => h1631 v23 v24 t)
    have v41 := Classical.byContradiction (fun t => h1492 v17 t v39 v40)
    have v42 := Not.intro (fun t => h137 t v41)
    have v43 := Classical.byContradiction (fun t => h352 v35 v33 t)
    have v44 := Not.intro (fun t => h357 v43 t)
    have v45 := Classical.byContradiction (fun t => h396 t)
    have v46 := Not.intro (fun t => h387 v36 t)
    have v47 := Not.intro (fun t => h355 v35 t)
    have v48 := Classical.byContradiction (fun t => h1425 v47 v26 t)
    have v49 := Not.intro (fun t => h1457 v46 v18 v48 t)
    have v50 := Classical.byContradiction (fun t => h1471 t v45 v49)
    have v51 := Classical.byContradiction (fun t => h1570 v44 v50 t)
    have v52 := Classical.byContradiction (fun t => h1502 v3 t v51 v40)
    have v53 := Not.intro (fun t => h138 t v52)
    exact h132 v0 v42 v53
  have h2033 (z0 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z1 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h2032 t z1 z2)
    have v1 := Not.intro (fun t => h389 v0 t)
    have v2 := Classical.byContradiction (fun t => h396 t)
    have v3 := Classical.byContradiction (fun t => h1471 v1 v2 t)
    have v4 := Classical.byContradiction (fun t => h1462 z0 t z2 v3)
    have v5 := Not.intro (fun t => h394 t v4)
    have v6 := Classical.byContradiction (fun t => h395 t)
    have v7 := Classical.byContradiction (fun t => h392 t v5 v6)
    have v8 := Not.intro (fun t => h393 v7 t)
    have v9 := Classical.byContradiction (fun t => h228 t)
    have v10 := Classical.byContradiction (fun t => h2029 t z1 z2)
    have v11 := Not.intro (fun t => h98 v10 t)
    have v12 := Classical.byContradiction (fun t => h91 t)
    have v13 := Classical.byContradiction (fun t => h1280 v11 v12 t)
    have v14 := Not.intro (fun t => h2024 t v13 z2)
    have v15 := Classical.byContradiction (fun t => h1516 t v9 v14)
    have v16 := Not.intro (fun t => h195 t v15)
    have v17 := Not.intro (fun t => h243 t v9)
    have v18 := Classical.byContradiction (fun t => h22 t)
    have v19 := Not.intro (fun t => h43 t v18)
    have v20 := Classical.byContradiction (fun t => h46 t)
    have v21 := Classical.byContradiction (fun t => h446 v19 v20 t)
    have v22 := Not.intro (fun t => h1097 v16 v17 t v21)
    have v23 := Not.intro (fun t => h1878 t v22)
    have v24 := Classical.byContradiction (fun t => h96 v23 t v10)
    have v25 := Not.intro (fun t => h97 v24 t)
    have v26 := Classical.byContradiction (fun t => h1267 v25 t z2 z1)
    have v27 := Not.intro (fun t => h103 t v26)
    have v28 := Classical.byContradiction (fun t => h539 v24 v27 t)
    have v29 := Classical.byContradiction (fun t => h1787 v23 t v28)
    have v30 := Not.intro (fun t => h102 v29 t)
    have v31 := Classical.byContradiction (fun t => h153 t)
    have v32 := Classical.byContradiction (fun t => h1630 v30 v31 t)
    have v33 := Classical.byContradiction (fun t => h1677 t v8 v32 z1)
    have v34 := Not.intro (fun t => h361 t v33)
    have v35 := Classical.byContradiction (fun t => h363 t)
    have v36 := Classical.byContradiction (fun t => h360 v34 t v35)
    have v37 := Classical.byContradiction (fun t => h233 t)
    have v38 := Classical.byContradiction (fun t => h1656 t v37 v14)
    have v39 := Not.intro (fun t => h192 t v38)
    have v40 := Classical.byContradiction (fun t => h232 t)
    have v41 := Classical.byContradiction (fun t => h980 v39 v40 t)
    have v42 := Not.intro (fun t => h2027 v33 v22 z0 t z1 z2 v41 v28)
    have v43 := Classical.byContradiction (fun t => h1685 t v4 v42)
    exact h362 v36 v43
  have h2034 (z0 : ¬ lit B y Q [F 2, T 2, T 0] 0) (z1 : ¬ lit B y Q [F 2, F 2, F 0] 0) (z2 : (dot sb.V0 (run B y [F 2, T 2]) ≠ 0)) (z3 : ¬ lit B y Q [F 2, T 2, F 0] 0) (z4 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z5 : lit B sb.n Q [T 0] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h1677 t z0 z5 z4)
    have v1 := Not.intro (fun t => h1457 z3 z0 t z2)
    exact h1425 z1 v0 v1
  have h2035 (z0 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z1 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Classical.byContradiction (fun t => h2029 t z0 z1)
    have v2 := Not.intro (fun t => h98 v1 t)
    have v3 := Classical.byContradiction (fun t => h91 t)
    have v4 := Classical.byContradiction (fun t => h1280 v2 v3 t)
    have v5 := Not.intro (fun t => h2024 t v4 z1)
    have v6 := Classical.byContradiction (fun t => h1516 t v0 v5)
    have v7 := Not.intro (fun t => h195 t v6)
    have v8 := Not.intro (fun t => h243 t v0)
    have v9 := Classical.byContradiction (fun t => h22 t)
    have v10 := Not.intro (fun t => h43 t v9)
    have v11 := Classical.byContradiction (fun t => h46 t)
    have v12 := Classical.byContradiction (fun t => h446 v10 v11 t)
    have v13 := Not.intro (fun t => h1097 v7 v8 t v12)
    have v14 := Not.intro (fun t => h1878 t v13)
    have v15 := Classical.byContradiction (fun t => h96 v14 t v1)
    have v16 := Not.intro (fun t => h97 v15 t)
    have v17 := Classical.byContradiction (fun t => h135 t)
    have v18 := Classical.byContradiction (fun t => h364 t)
    have v19 := Classical.byContradiction (fun t => h2033 t z0 z1)
    have v20 := Not.intro (fun t => h388 t v19)
    have v21 := Classical.byContradiction (fun t => h2032 t z0 z1)
    have v22 := Classical.byContradiction (fun t => h386 t v20 v21)
    have v23 := Classical.byContradiction (fun t => h1130 t v22 v13)
    have v24 := Not.intro (fun t => h355 v23 t)
    have v25 := Not.intro (fun t => h389 v21 t)
    have v26 := Classical.byContradiction (fun t => h396 t)
    have v27 := Classical.byContradiction (fun t => h1471 v25 v26 t)
    have v28 := Not.intro (fun t => h387 v22 t)
    have v29 := Classical.byContradiction (fun t => h1267 v16 t z1 z0)
    have v30 := Not.intro (fun t => h103 t v29)
    have v31 := Classical.byContradiction (fun t => h539 v15 v30 t)
    have v32 := Classical.byContradiction (fun t => h1787 v14 t v31)
    have v33 := Not.intro (fun t => h102 v32 t)
    have v34 := Classical.byContradiction (fun t => h153 t)
    have v35 := Classical.byContradiction (fun t => h1630 v33 v34 t)
    have v36 := Classical.byContradiction (fun t => h2034 t v24 v27 v28 z0 v35)
    have v37 := Not.intro (fun t => h382 t v36)
    have v38 := Classical.byContradiction (fun t => h233 t)
    have v39 := Classical.byContradiction (fun t => h1656 t v38 v5)
    have v40 := Not.intro (fun t => h192 t v39)
    have v41 := Classical.byContradiction (fun t => h232 t)
    have v42 := Classical.byContradiction (fun t => h980 v40 v41 t)
    have v43 := Classical.byContradiction (fun t => h982 t v37 v42 v31)
    have v44 := Not.intro (fun t => h347 v43 t)
    have v45 := Classical.byContradiction (fun t => h1460 v28 v36 t)
    have v46 := Not.intro (fun t => h1422 v24 v44 v45 t)
    have v47 := Classical.byContradiction (fun t => h1446 t v18 v46)
    have v48 := Classical.byContradiction (fun t => h1568 v47 v25 t)
    have v49 := Classical.byContradiction (fun t => h1631 v33 v34 t)
    have v50 := Classical.byContradiction (fun t => h1502 v2 t v48 v49)
    have v51 := Not.intro (fun t => h138 t v50)
    have v52 := Classical.byContradiction (fun t => h132 v17 t v51)
    have v53 := Not.intro (fun t => h137 v52 t)
    have v54 := Not.intro (fun t => h357 t v47)
    have v55 := Classical.byContradiction (fun t => h352 v23 t v54)
    have v56 := Not.intro (fun t => h356 v55 t)
    have v57 := Classical.byContradiction (fun t => h1560 v56 v19 t)
    exact h1492 v16 v53 v57 v49
  have h2037 (z0 : ¬ (dot sa.V0 (run A x [F 1, T 1]) ≠ 0)) (z1 : ¬ lit A x P [F 1, T 1, F 1] 0) (z2 : lit B sb.m Q [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h286 t)
    have v1 := Classical.byContradiction (fun t => h284 z1 v0 t)
    have v2 := Not.intro (fun t => h288 v1 t)
    have v3 := Not.intro (fun t => h726 z1 t z0)
    have v4 := Classical.byContradiction (fun t => h294 t)
    have v5 := Classical.byContradiction (fun t => h291 v3 v4 t)
    have v6 := Not.intro (fun t => h296 v5 t)
    have v7 := Classical.byContradiction (fun t => h300 t)
    have v8 := Classical.byContradiction (fun t => h731 t v7 z0)
    have v9 := Not.intro (fun t => h299 v8 t)
    have v10 := Classical.byContradiction (fun t => h301 t)
    have v11 := Classical.byContradiction (fun t => h1381 v9 v10 t)
    exact h1387 v2 v6 z2 v11
  have h2039 (z0 : lit A x P [F 1, T 2, D] 0) (z1 : (dot sb.V0 (run B y [F 1]) ≠ 0)) (z2 : lit B sb.n Q [F 0] 0) (z3 : ¬ lit A sa.n P [D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h1110 t z0 z3)
    have v1 := Not.intro (fun t => h320 z0 t)
    have v2 := Classical.byContradiction (fun t => h1537 t v1 z2 z1)
    exact h276 v0 v2
  have h2040 (z0 : ¬ lit A sa.M1 P [] 0) (z1 : lit A x P [F 1, T 1, F 1] 0) (z2 : ¬ lit A x P [D, F 1] 0) (z3 : (dot sa.r (run A x []) ≠ 0)) (z4 : lit A x P [F 1, U] 0) (z5 : ¬ lit A x P [F 1, T 2, D] 0) (z6 : ¬ lit A x P [F 1, D] 0) (z7 : ¬ lit A x P [F 2, D] 0) : False := by
    have v0 := Not.intro (fun t => h733 t z5 z0)
    have v1 := Not.intro (fun t => h528 t z7 z0)
    have v2 := Not.intro (fun t => h877 v1 z2 t z3)
    have v3 := Not.intro (fun t => h915 v0 t v2)
    have v4 := Not.intro (fun t => h493 t z6 z0)
    have v5 := Classical.byContradiction (fun t => h36 t)
    have v6 := Not.intro (fun t => h173 t v5)
    have v7 := Not.intro (fun t => h615 v6 t z0)
    have v8 := Classical.byContradiction (fun t => h1154 z4 v7 t)
    have v9 := Not.intro (fun t => h872 v4 z2 t v8)
    exact h903 z1 v3 v9
  have h2041 (z0 : lit A sa.M1 P [] 0) (z1 : ¬ lit A x P [F 0, U, F 1] 0) (z2 : ¬ lit A x P [F 0, F 1] 0) (z3 : ¬ lit A x P [F 0, F 1, F 1] 0) (z4 : (dot sa.l (run A x [T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h1792 t z0 z4)
    have v1 := Classical.byContradiction (fun t => h22 t)
    have v2 := Not.intro (fun t => h43 t v1)
    have v3 := Not.intro (fun t => h452 z2 v2 z0 t)
    have v4 := Not.intro (fun t => h896 z3 t v3)
    have v5 := Not.intro (fun t => h1854 z1 t v4)
    exact h870 z2 v0 v5
  have h2042 (z0 : ¬ (dot sa.V0 (run A x [F 1]) ≠ 0)) (z1 : lit B sb.U Q [] 2) (z2 : ¬ lit A x P [F 1, D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h80 t)
    have v1 := Classical.byContradiction (fun t => h506 t v0 z0)
    have v2 := Classical.byContradiction (fun t => h75 z2 v1 t)
    have v3 := Classical.byContradiction (fun t => h514 v2 t z0)
    have v4 := Not.intro (fun t => h78 v2 t)
    have v5 := Not.intro (fun t => h77 v1 t)
    have v6 := Classical.byContradiction (fun t => h64 t)
    have v7 := Classical.byContradiction (fun t => h1231 v5 v6 t)
    have v8 := Classical.byContradiction (fun t => h1242 v4 t z1 v7)
    exact h82 v3 v8
  have h2043 (z0 : ¬ lit A sa.M1 P [] 0) (z1 : (dot sb.V0 (run B y [F 1]) ≠ 0)) (z2 : lit A sa.m P [] 0) (z3 : ¬ lit A x P [D, F 1] 0) (z4 : lit A x P [F 1, U] 0) (z5 : ¬ lit A x P [F 1, T 2, D] 0) (z6 : ¬ lit A x P [F 1, D] 0) (z7 : ¬ lit A x P [F 2, D] 0) (z8 : lit A x P [F 2, U] 0) (z9 : ¬ lit A x P [F 1, F 2, D] 0) : False := by
    have v0 := Not.intro (fun t => h698 t z9 z0)
    have v1 := Not.intro (fun t => h528 t z7 z0)
    have v2 := Classical.byContradiction (fun t => h36 t)
    have v3 := Not.intro (fun t => h173 t v2)
    have v4 := Not.intro (fun t => h615 v3 t z0)
    have v5 := Classical.byContradiction (fun t => h1159 z8 v4 t)
    have v6 := Not.intro (fun t => h877 v1 z3 t v5)
    have v7 := Not.intro (fun t => h910 v0 t v6)
    have v8 := Not.intro (fun t => h493 t z6 z0)
    have v9 := Classical.byContradiction (fun t => h1154 z4 v4 t)
    have v10 := Not.intro (fun t => h872 v8 z3 t v9)
    have v11 := Not.intro (fun t => h898 t v7 v10)
    have v12 := Classical.byContradiction (fun t => h257 t)
    have v13 := Classical.byContradiction (fun t => h255 v11 v12 t)
    have v14 := Not.intro (fun t => h259 v13 t)
    have v15 := Not.intro (fun t => h2040 z0 t z3 v5 z4 z5 z6 z7)
    have v16 := Not.intro (fun t => h1793 t z0)
    have v17 := Classical.byContradiction (fun t => h110 t)
    have v18 := Classical.byContradiction (fun t => h108 v16 v17 t)
    have v19 := Not.intro (fun t => h112 v18 t)
    have v20 := Classical.byContradiction (fun t => h116 t)
    have v21 := Classical.byContradiction (fun t => h1295 v19 v20 t)
    have v22 := Classical.byContradiction (fun t => h2037 t v15 v21)
    have v23 := Classical.byContradiction (fun t => h722 v15 t z2 v22)
    have v24 := Not.intro (fun t => h293 v23 t)
    have v25 := Classical.byContradiction (fun t => h500 t z4 z0)
    have v26 := Not.intro (fun t => h68 v25 t)
    have v27 := Classical.byContradiction (fun t => h130 t)
    have v28 := Classical.byContradiction (fun t => h1700 v26 v27 t)
    have v29 := Classical.byContradiction (fun t => h1717 t v24 v28 z1)
    have v30 := Not.intro (fun t => h264 t v29)
    have v31 := Classical.byContradiction (fun t => h265 t)
    have v32 := Classical.byContradiction (fun t => h262 v30 v31 t)
    have v33 := Not.intro (fun t => h267 v32 t)
    have v34 := Classical.byContradiction (fun t => h268 t)
    have v35 := Not.intro (fun t => h682 v11 v30 z2 t)
    have v36 := Classical.byContradiction (fun t => h691 t v34 v35)
    have v37 := Not.intro (fun t => h260 v36 t)
    have v38 := Classical.byContradiction (fun t => h269 t)
    have v39 := Classical.byContradiction (fun t => h1366 v37 v38 t)
    exact h1367 v14 v33 v21 v39
  have h2044 (z0 : lit B y Q [F 0, T 1] 2) (z1 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) (z2 : lit A sa.m P [] 2) : False := by
    have v0 := Not.intro (fun t => h37 t z0)
    have v1 := Classical.byContradiction (fun t => h22 t)
    have v2 := Not.intro (fun t => h43 t v1)
    have v3 := Classical.byContradiction (fun t => h46 t)
    have v4 := Classical.byContradiction (fun t => h446 v2 v3 t)
    have v5 := Classical.byContradiction (fun t => h477 t v0 z2 v4)
    have v6 := Classical.byContradiction (fun t => h1216 t z0 z1)
    exact h26 v5 v6
  have h2046 (z0 : ¬ (dot sa.l (run A x [T 0]) ≠ 0)) (z1 : lit B sb.U Q [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h404 t)
    have v1 := Not.intro (fun t => h428 t v0)
    have v2 := Not.intro (fun t => h994 t v1 z0)
    have v3 := Classical.byContradiction (fun t => h412 t)
    have v4 := Classical.byContradiction (fun t => h410 v2 v3 t)
    have v5 := Classical.byContradiction (fun t => h402 t)
    have v6 := Not.intro (fun t => h427 t v5)
    have v7 := Not.intro (fun t => h859 t v6 z0)
    have v8 := Not.intro (fun t => h1837 v2 v7 t)
    have v9 := Classical.byContradiction (fun t => h771 t v4 v8)
    have v10 := Not.intro (fun t => h408 v9 t)
    have v11 := Not.intro (fun t => h414 v4 t)
    have v12 := Classical.byContradiction (fun t => h999 v3 t z0)
    have v13 := Classical.byContradiction (fun t => h1849 t v12)
    have v14 := Classical.byContradiction (fun t => h866 t v13 z0)
    have v15 := Not.intro (fun t => h407 v14 t)
    have v16 := Classical.byContradiction (fun t => h413 t)
    have v17 := Classical.byContradiction (fun t => h1476 v15 v16 t)
    exact h1477 v10 v11 z1 v17
  have h2048 (z0 : lit B y Q [F 0, T 0] 1) (z1 : lit A sa.U P [] 1) (z2 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h48 t z0)
    have v1 := Classical.byContradiction (fun t => h22 t)
    have v2 := Not.intro (fun t => h43 t v1)
    have v3 := Classical.byContradiction (fun t => h46 t)
    have v4 := Classical.byContradiction (fun t => h446 v2 v3 t)
    have v5 := Classical.byContradiction (fun t => h457 t v0 z1 v4)
    have v6 := Classical.byContradiction (fun t => h1206 t z0 z2)
    exact h44 v5 v6
  have h2049 (z0 : lit B y Q [F 0, T 0, F 0] 1) (z1 : (dot sb.V0 (run B y [F 0, T 0]) ≠ 0)) (z2 : lit B sb.U Q [] 2) (z3 : lit A sa.U P [] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h205 t)
    have v1 := Not.intro (fun t => h215 t v0)
    have v2 := Not.intro (fun t => h216 t z0)
    have v3 := Not.intro (fun t => h214 v1 v2 t)
    have v4 := Classical.byContradiction (fun t => h217 t)
    have v5 := Classical.byContradiction (fun t => h661 v1 v4 t)
    have v6 := Classical.byContradiction (fun t => h662 v3 t z3 v5)
    have v7 := Classical.byContradiction (fun t => h204 t)
    have v8 := Not.intro (fun t => h206 t z0)
    have v9 := Classical.byContradiction (fun t => h201 v7 v8 t)
    have v10 := Not.intro (fun t => h207 v9 t)
    have v11 := Classical.byContradiction (fun t => h1347 v10 t z2 z1)
    exact h219 v6 v11
  have h2050 (z0 : lit B sb.M1 Q [] 2) (z1 : ¬ lit A x P [F 1, F 2, U] 0) (z2 : lit A sa.n P [T 1] 0) (z3 : (dot sa.V0 (run A x [F 1]) ≠ 0)) (z4 : ¬ lit A x P [F 1, F 2, U] 2) (z5 : lit B sb.m Q [] 0) (z6 : (dot sb.V0 (run B y [F 1, T 2]) ≠ 0)) (z7 : ¬ (dot sa.V0 (run A x [F 1, F 2]) ≠ 0)) (z8 : (dot sa.V0 (run A x []) ≠ 0)) (z9 : ¬ lit A x P [F 2, F 1] 2) (z10 : lit A x P [F 1, D] 2) (z11 : (dot sb.l (run B y [F 1, T 2]) ≠ 0)) (z12 : ¬ lit B y Q [F 1, T 2, F 0] 2) (z13 : (dot sb.l (run B y [T 2]) ≠ 0)) (z14 : ¬ lit B y Q [T 2, F 0] 2) (z15 : (dot sb.l (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h1412 t z12 z0 z11)
    have v1 := Not.intro (fun t => h308 t v0)
    have v2 := Classical.byContradiction (fun t => h1327 t z14 z0 z13)
    have v3 := Not.intro (fun t => h144 t v2)
    have v4 := Not.intro (fun t => h882 z9 v3 t z8)
    have v5 := Not.intro (fun t => h918 t v1 v4)
    have v6 := Not.intro (fun t => h716 v5 t z7)
    have v7 := Not.intro (fun t => h78 z10 t)
    have v8 := Classical.byContradiction (fun t => h1247 t v7 z0 z15)
    have v9 := Not.intro (fun t => h61 t v8)
    have v10 := Classical.byContradiction (fun t => h520 v9 z10 t)
    have v11 := Not.intro (fun t => h717 v6 z4 v10 t)
    have v12 := Not.intro (fun t => h704 t z1 v11)
    have v13 := Classical.byContradiction (fun t => h306 t)
    have v14 := Classical.byContradiction (fun t => h303 t v13 v1)
    have v15 := Not.intro (fun t => h305 v14 t)
    have v16 := Classical.byContradiction (fun t => h1392 v15 t z5 z6)
    have v17 := Not.intro (fun t => h316 t v16)
    exact h1017 v12 v17 z2 z3
  have h2051 (z0 : lit B y Q [F 2, T 0] 1) (z1 : lit A sa.M1 P [] 0) (z2 : ¬ lit A x P [F 1, D] 0) (z3 : lit B sb.m Q [] 0) (z4 : (dot sb.V0 (run B y [F 1]) ≠ 0)) (z5 : ¬ lit B y Q [F 0, T 1] 2) (z6 : lit A sa.n P [T 1] 0) (z7 : ¬ lit A x P [F 1, F 2, D] 0) (z8 : lit B sb.n Q [T 0] 0) (z9 : lit B sb.U Q [] 2) (z10 : ¬ lit A x P [F 1, T 2, D] 0) (z11 : ¬ lit A x P [F 2, D] 1) (z12 : ¬ (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h323 t)
    have v1 := Not.intro (fun t => h103 t z0)
    have v2 := Classical.byContradiction (fun t => h2042 t z9 z2)
    have v3 := Not.intro (fun t => h1107 z7 z10 t v2)
    have v4 := Not.intro (fun t => h1878 t v3)
    have v5 := Not.intro (fun t => h2001 v1 v4 t z11)
    have v6 := Classical.byContradiction (fun t => h740 t v0 v5)
    have v7 := Classical.byContradiction (fun t => h318 z10 v6 t)
    have v8 := Not.intro (fun t => h322 v7 t)
    have v9 := Classical.byContradiction (fun t => h91 t)
    have v10 := Classical.byContradiction (fun t => h1281 t v9 z12)
    have v11 := Classical.byContradiction (fun t => h136 t)
    have v12 := Not.intro (fun t => h161 t v11)
    have v13 := Classical.byContradiction (fun t => h164 t)
    have v14 := Classical.byContradiction (fun t => h595 t v13 v5)
    have v15 := Classical.byContradiction (fun t => h159 v12 v14 t)
    have v16 := Not.intro (fun t => h163 v15 t)
    have v17 := Classical.byContradiction (fun t => h1503 v10 v16 t)
    have v18 := Classical.byContradiction (fun t => h1547 t v8 v17 z4)
    have v19 := Classical.byContradiction (fun t => h313 t)
    have v20 := Not.intro (fun t => h321 v6 t)
    have v21 := Classical.byContradiction (fun t => h314 t)
    have v22 := Classical.byContradiction (fun t => h1401 v20 v21 t)
    have v23 := Classical.byContradiction (fun t => h1407 v8 t z9 v22)
    have v24 := Not.intro (fun t => h315 t v23)
    have v25 := Classical.byContradiction (fun t => h310 t v19 v24)
    have v26 := Not.intro (fun t => h312 v25 t)
    have v27 := Classical.byContradiction (fun t => h1672 t v26 z8 z4)
    have v28 := Not.intro (fun t => h282 t v27)
    have v29 := Classical.byContradiction (fun t => h1271 t z0 z12)
    have v30 := Not.intro (fun t => h162 v14 t)
    have v31 := Classical.byContradiction (fun t => h1493 v29 v30 t)
    have v32 := Classical.byContradiction (fun t => h1542 t v20 v31 z4)
    have v33 := Not.intro (fun t => h277 t v32)
    have v34 := Not.intro (fun t => h710 v33 t v5)
    have v35 := Not.intro (fun t => h281 v28 v34 t)
    have v36 := Classical.byContradiction (fun t => h22 t)
    have v37 := Not.intro (fun t => h43 t v36)
    have v38 := Classical.byContradiction (fun t => h46 t)
    have v39 := Classical.byContradiction (fun t => h445 v37 v38 t)
    have v40 := Not.intro (fun t => h692 z7 v28 v39 t)
    have v41 := Classical.byContradiction (fun t => h1081 z11 v14 t)
    have v42 := Classical.byContradiction (fun t => h93 t)
    have v43 := Classical.byContradiction (fun t => h1286 t v42 z12)
    have v44 := Not.intro (fun t => h85 t v43)
    have v45 := Classical.byContradiction (fun t => h80 t)
    have v46 := Classical.byContradiction (fun t => h505 t v45 v5)
    have v47 := Classical.byContradiction (fun t => h75 z2 v46 t)
    have v48 := Classical.byContradiction (fun t => h307 t)
    have v49 := Classical.byContradiction (fun t => h1404 v48 v20 t)
    have v50 := Classical.byContradiction (fun t => h143 t)
    have v51 := Classical.byContradiction (fun t => h1314 v50 v30 t)
    have v52 := Classical.byContradiction (fun t => h60 t)
    have v53 := Classical.byContradiction (fun t => h63 t)
    have v54 := Classical.byContradiction (fun t => h510 t v53 v5)
    have v55 := Not.intro (fun t => h53 v54 t)
    have v56 := Classical.byContradiction (fun t => h1234 v52 v55 t)
    have v57 := Not.intro (fun t => h2050 t v28 z6 v2 v35 z3 v22 v40 v41 v44 v47 v49 v8 v51 v16 v56)
    have v58 := Classical.byContradiction (fun t => h1375 t v18 v57)
    have v59 := Not.intro (fun t => h272 t v58)
    have v60 := Not.intro (fun t => h716 v59 t v40)
    have v61 := Classical.byContradiction (fun t => h349 t)
    have v62 := Classical.byContradiction (fun t => h375 t)
    have v63 := Classical.byContradiction (fun t => h1731 t v62 z12)
    have v64 := Not.intro (fun t => h400 t v63)
    have v65 := Classical.byContradiction (fun t => h1043 v61 v64 t)
    have v66 := Classical.byContradiction (fun t => h270 t)
    have v67 := Classical.byContradiction (fun t => h69 t)
    have v68 := Not.intro (fun t => h78 v47 t)
    have v69 := Classical.byContradiction (fun t => h1242 v68 t z9 z4)
    have v70 := Classical.byContradiction (fun t => h1255 t v69 v57)
    have v71 := Not.intro (fun t => h71 t v70)
    have v72 := Classical.byContradiction (fun t => h66 t v67 v71)
    have v73 := Not.intro (fun t => h68 v72 t)
    have v74 := Classical.byContradiction (fun t => h1222 t v73 z3 z4)
    have v75 := Not.intro (fun t => h58 t v74)
    have v76 := Not.intro (fun t => h492 v75 z2 z1 t)
    have v77 := Classical.byContradiction (fun t => h1169 v66 t v76)
    have v78 := Classical.byContradiction (fun t => h1176 v34 v77 t)
    have v79 := Classical.byContradiction (fun t => h1032 v60 t v65 v78)
    have v80 := Classical.byContradiction (fun t => h1031 t v79 v76)
    have v81 := Not.intro (fun t => h330 v79 t)
    have v82 := Classical.byContradiction (fun t => h1703 v70 z5 t)
    have v83 := Classical.byContradiction (fun t => h1722 t v81 v82 v56)
    exact h267 v80 v83
  have h2052 (z0 : (dot sb.V0 (run B y [F 1]) ≠ 0)) (z1 : lit B sb.U Q [] 2) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Not.intro (fun t => h2024 t z1 z2)
    have v2 := Classical.byContradiction (fun t => h1516 t v0 v1)
    have v3 := Not.intro (fun t => h195 t v2)
    have v4 := Not.intro (fun t => h243 t v0)
    have v5 := Classical.byContradiction (fun t => h22 t)
    have v6 := Not.intro (fun t => h43 t v5)
    have v7 := Classical.byContradiction (fun t => h46 t)
    have v8 := Classical.byContradiction (fun t => h446 v6 v7 t)
    have v9 := Not.intro (fun t => h1097 v3 v4 t v8)
    have v10 := Not.intro (fun t => h1878 t v9)
    have v11 := Classical.byContradiction (fun t => h445 v6 v7 t)
    have v12 := Classical.byContradiction (fun t => h93 t)
    have v13 := Not.intro (fun t => h2035 t z2)
    have v14 := Classical.byContradiction (fun t => h1286 t v12 v13)
    have v15 := Not.intro (fun t => h85 t v14)
    have v16 := Classical.byContradiction (fun t => h92 t)
    have v17 := Classical.byContradiction (fun t => h561 v15 v16 t)
    have v18 := Classical.byContradiction (fun t => h522 v10 t v11 v17)
    have v19 := Not.intro (fun t => h102 v18 t)
    have v20 := Not.intro (fun t => h1259 t v19 v13)
    have v21 := Classical.byContradiction (fun t => h136 t)
    have v22 := Classical.byContradiction (fun t => h1490 v20 v21 t)
    have v23 := Not.intro (fun t => h2039 t z0 v22 v9)
    have v24 := Classical.byContradiction (fun t => h323 t)
    have v25 := Classical.byContradiction (fun t => h36 t)
    have v26 := Classical.byContradiction (fun t => h1196 t v25 v1)
    have v27 := Not.intro (fun t => h25 t v26)
    have v28 := Classical.byContradiction (fun t => h35 t)
    have v29 := Classical.byContradiction (fun t => h450 v27 v28 t)
    have v30 := Not.intro (fun t => h170 t v26)
    have v31 := Classical.byContradiction (fun t => h221 t)
    have v32 := Classical.byContradiction (fun t => h1511 t v31 v1)
    have v33 := Not.intro (fun t => h190 t v32)
    have v34 := Not.intro (fun t => h226 t v31)
    have v35 := Not.intro (fun t => h1092 v33 v34 t v8)
    have v36 := Not.intro (fun t => h1875 t v35)
    have v37 := Classical.byContradiction (fun t => h2042 t z1 v36)
    have v38 := Classical.byContradiction (fun t => h482 v36 t v11 v37)
    have v39 := Not.intro (fun t => h1108 t v23 v9)
    have v40 := Classical.byContradiction (fun t => h2043 t z0 v29 v30 v38 v23 v36 v10 v18 v39)
    have v41 := Classical.byContradiction (fun t => h178 t)
    have v42 := Not.intro (fun t => h120 t v41)
    have v43 := Classical.byContradiction (fun t => h2046 t z1)
    have v44 := Classical.byContradiction (fun t => h562 t v42 v40 v43)
    have v45 := Classical.byContradiction (fun t => h870 v27 v44 t)
    have v46 := Classical.byContradiction (fun t => h225 t)
    have v47 := Classical.byContradiction (fun t => h1711 t v46 v1)
    have v48 := Not.intro (fun t => h189 t v47)
    have v49 := Classical.byContradiction (fun t => h223 t)
    have v50 := Classical.byContradiction (fun t => h1651 t v49 v1)
    have v51 := Not.intro (fun t => h191 t v50)
    have v52 := Not.intro (fun t => h632 v33 v51 v11 t)
    have v53 := Not.intro (fun t => h639 t v48 v52)
    have v54 := Not.intro (fun t => h452 v27 v6 v40 t)
    have v55 := Not.intro (fun t => h896 v53 t v54)
    have v56 := Classical.byContradiction (fun t => h1854 t v45 v55)
    have v57 := Not.intro (fun t => h252 v56 t)
    have v58 := Classical.byContradiction (fun t => h209 t)
    have v59 := Classical.byContradiction (fun t => h1335 v57 v58 t)
    have v60 := Classical.byContradiction (fun t => h560 v15 v16 t)
    have v61 := Not.intro (fun t => h2044 t v1 v60)
    have v62 := Classical.byContradiction (fun t => h237 t)
    have v63 := Classical.byContradiction (fun t => h1716 t v62 v1)
    have v64 := Not.intro (fun t => h193 t v63)
    have v65 := Classical.byContradiction (fun t => h236 t)
    have v66 := Classical.byContradiction (fun t => h1015 v64 v65 t)
    have v67 := Classical.byContradiction (fun t => h153 t)
    have v68 := Classical.byContradiction (fun t => h1630 v19 v67 t)
    have v69 := Classical.byContradiction (fun t => h91 t)
    have v70 := Classical.byContradiction (fun t => h1281 t v69 v13)
    have v71 := Not.intro (fun t => h98 t v70)
    have v72 := Not.intro (fun t => h95 v10 t v71)
    have v73 := Not.intro (fun t => h2051 t v40 v36 v59 z0 v61 v66 v39 v68 z1 v23 v72 v13)
    have v74 := Not.intro (fun t => h2011 t)
    have v75 := Classical.byContradiction (fun t => h1336 v57 v58 t)
    have v76 := Not.intro (fun t => h84 t v70)
    have v77 := Classical.byContradiction (fun t => h90 t)
    have v78 := Classical.byContradiction (fun t => h555 v76 v77 t)
    have v79 := Not.intro (fun t => h2049 t v75 z1 v78)
    have v80 := Classical.byContradiction (fun t => h1342 v79 t z2 v75)
    have v81 := Classical.byContradiction (fun t => h1670 v74 v80 t)
    have v82 := Classical.byContradiction (fun t => h32 t)
    have v83 := Classical.byContradiction (fun t => h1636 v19 v82 t)
    have v84 := Classical.byContradiction (fun t => h1642 v73 t v81 v83)
    have v85 := Not.intro (fun t => h2048 v84 t v1)
    have v86 := Classical.byContradiction (fun t => h740 t v24 v85)
    have v87 := Classical.byContradiction (fun t => h318 v23 v86 t)
    have v88 := Not.intro (fun t => h322 v87 t)
    have v89 := Not.intro (fun t => h161 t v21)
    have v90 := Classical.byContradiction (fun t => h164 t)
    have v91 := Classical.byContradiction (fun t => h595 t v90 v85)
    have v92 := Classical.byContradiction (fun t => h159 v89 v91 t)
    have v93 := Not.intro (fun t => h163 v92 t)
    have v94 := Classical.byContradiction (fun t => h1503 v70 v93 t)
    have v95 := Classical.byContradiction (fun t => h1547 t v88 v94 z0)
    have v96 := Classical.byContradiction (fun t => h313 t)
    have v97 := Not.intro (fun t => h321 v86 t)
    have v98 := Classical.byContradiction (fun t => h314 t)
    have v99 := Classical.byContradiction (fun t => h1401 v97 v98 t)
    have v100 := Classical.byContradiction (fun t => h1407 v88 t z1 v99)
    have v101 := Not.intro (fun t => h315 t v100)
    have v102 := Classical.byContradiction (fun t => h310 t v96 v101)
    have v103 := Not.intro (fun t => h312 v102 t)
    have v104 := Classical.byContradiction (fun t => h1672 t v103 v68 z0)
    have v105 := Not.intro (fun t => h282 t v104)
    have v106 := Not.intro (fun t => h278 t v95)
    have v107 := Not.intro (fun t => h274 v39 t v106)
    have v108 := Not.intro (fun t => h710 v107 t v85)
    have v109 := Not.intro (fun t => h281 v105 v108 t)
    have v110 := Not.intro (fun t => h692 v39 v105 v11 t)
    have v111 := Classical.byContradiction (fun t => h1081 v72 v91 t)
    have v112 := Classical.byContradiction (fun t => h80 t)
    have v113 := Classical.byContradiction (fun t => h505 t v112 v85)
    have v114 := Classical.byContradiction (fun t => h75 v36 v113 t)
    have v115 := Classical.byContradiction (fun t => h307 t)
    have v116 := Classical.byContradiction (fun t => h1404 v115 v97 t)
    have v117 := Classical.byContradiction (fun t => h143 t)
    have v118 := Not.intro (fun t => h162 v91 t)
    have v119 := Classical.byContradiction (fun t => h1314 v117 v118 t)
    have v120 := Classical.byContradiction (fun t => h60 t)
    have v121 := Classical.byContradiction (fun t => h63 t)
    have v122 := Classical.byContradiction (fun t => h510 t v121 v85)
    have v123 := Not.intro (fun t => h53 v122 t)
    have v124 := Classical.byContradiction (fun t => h1234 v120 v123 t)
    have v125 := Not.intro (fun t => h2050 t v105 v66 v37 v109 v59 v99 v110 v111 v15 v114 v116 v88 v119 v93 v124)
    have v126 := Classical.byContradiction (fun t => h1375 t v95 v125)
    have v127 := Not.intro (fun t => h272 t v126)
    have v128 := Not.intro (fun t => h716 v127 t v110)
    have v129 := Classical.byContradiction (fun t => h349 t)
    have v130 := Classical.byContradiction (fun t => h375 t)
    have v131 := Classical.byContradiction (fun t => h1731 t v130 v13)
    have v132 := Not.intro (fun t => h400 t v131)
    have v133 := Classical.byContradiction (fun t => h1043 v129 v132 t)
    have v134 := Classical.byContradiction (fun t => h270 t)
    have v135 := Classical.byContradiction (fun t => h69 t)
    have v136 := Not.intro (fun t => h78 v114 t)
    have v137 := Classical.byContradiction (fun t => h1242 v136 t z1 z0)
    have v138 := Classical.byContradiction (fun t => h1255 t v137 v125)
    have v139 := Not.intro (fun t => h71 t v138)
    have v140 := Classical.byContradiction (fun t => h66 t v135 v139)
    have v141 := Not.intro (fun t => h68 v140 t)
    have v142 := Classical.byContradiction (fun t => h1222 t v141 v59 z0)
    have v143 := Not.intro (fun t => h58 t v142)
    have v144 := Not.intro (fun t => h492 v143 v36 v40 t)
    have v145 := Classical.byContradiction (fun t => h1169 v134 t v144)
    have v146 := Classical.byContradiction (fun t => h1176 v108 v145 t)
    have v147 := Classical.byContradiction (fun t => h1032 v128 t v133 v146)
    have v148 := Classical.byContradiction (fun t => h1031 t v147 v144)
    have v149 := Not.intro (fun t => h330 v147 t)
    have v150 := Classical.byContradiction (fun t => h1703 v138 v61 t)
    have v151 := Classical.byContradiction (fun t => h1722 t v149 v150 v124)
    exact h267 v148 v151
  have h2053 (z0 : (dot sb.V0 (run B y [F 0, T 0]) ≠ 0)) (z1 : lit B sb.U Q [] 2) (z2 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h228 t)
    have v1 := Not.intro (fun t => h2024 t z1 z2)
    have v2 := Classical.byContradiction (fun t => h1516 t v0 v1)
    have v3 := Not.intro (fun t => h195 t v2)
    have v4 := Not.intro (fun t => h243 t v0)
    have v5 := Classical.byContradiction (fun t => h22 t)
    have v6 := Not.intro (fun t => h43 t v5)
    have v7 := Classical.byContradiction (fun t => h46 t)
    have v8 := Classical.byContradiction (fun t => h446 v6 v7 t)
    have v9 := Not.intro (fun t => h1097 v3 v4 t v8)
    have v10 := Not.intro (fun t => h1878 t v9)
    have v11 := Classical.byContradiction (fun t => h64 t)
    have v12 := Not.intro (fun t => h2052 t z1 z2)
    have v13 := Classical.byContradiction (fun t => h1231 t v11 v12)
    have v14 := Not.intro (fun t => h77 t v13)
    have v15 := Classical.byContradiction (fun t => h80 t)
    have v16 := Classical.byContradiction (fun t => h505 v14 v15 t)
    have v17 := Classical.byContradiction (fun t => h91 t)
    have v18 := Not.intro (fun t => h2035 t z2)
    have v19 := Classical.byContradiction (fun t => h1281 t v17 v18)
    have v20 := Not.intro (fun t => h98 t v19)
    have v21 := Classical.byContradiction (fun t => h2004 v10 t v16 v20)
    have v22 := Not.intro (fun t => h103 v21 t)
    have v23 := Not.intro (fun t => h2048 t v16 v1)
    have v24 := Not.intro (fun t => h2011 t)
    have v25 := Not.intro (fun t => h84 t v19)
    have v26 := Classical.byContradiction (fun t => h90 t)
    have v27 := Classical.byContradiction (fun t => h555 v25 v26 t)
    have v28 := Not.intro (fun t => h2049 t z0 z1 v27)
    have v29 := Classical.byContradiction (fun t => h1342 v28 t z2 z0)
    have v30 := Classical.byContradiction (fun t => h1670 v24 v29 t)
    have v31 := Classical.byContradiction (fun t => h445 v6 v7 t)
    have v32 := Classical.byContradiction (fun t => h93 t)
    have v33 := Classical.byContradiction (fun t => h1286 t v32 v18)
    have v34 := Not.intro (fun t => h85 t v33)
    have v35 := Classical.byContradiction (fun t => h92 t)
    have v36 := Classical.byContradiction (fun t => h561 v34 v35 t)
    have v37 := Classical.byContradiction (fun t => h522 v10 t v31 v36)
    have v38 := Not.intro (fun t => h102 v37 t)
    have v39 := Classical.byContradiction (fun t => h32 t)
    have v40 := Classical.byContradiction (fun t => h1636 v38 v39 t)
    exact h1642 v22 v23 v30 v40
  have h2054 (z0 : lit B y Q [F 1, F 1, F 2] 1) (z1 : (dot sa.V0 (run A x [F 1]) ≠ 0)) (z2 : lit A sa.m P [F 2] 1) (z3 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h260 t z0)
    have v1 := Classical.byContradiction (fun t => h947 v0 t z2 z1)
    have v2 := Classical.byContradiction (fun t => h1604 z0 t z3)
    exact h289 v1 v2
  have h2055 (z0 : ¬ lit B y Q [F 1, T 1, F 1] 2) (z1 : (dot sa.V0 (run A x [F 1]) ≠ 0)) (z2 : lit A sa.m P [T 1] 2) (z3 : (dot sb.V0 (run B y [F 1, F 1]) ≠ 0)) (z4 : lit B sb.m Q [] 2) (z5 : (dot sb.V0 (run B y [F 1, T 1]) ≠ 0)) (z6 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h1387 z0 t z4 z5)
    have v1 := Not.intro (fun t => h296 t v0)
    have v2 := Classical.byContradiction (fun t => h1022 t v1 z2 z1)
    have v3 := Not.intro (fun t => h1589 t z0 z6)
    have v4 := Classical.byContradiction (fun t => h1367 v3 t z4 z3)
    exact h267 v2 v4
  have h2056 (z0 : lit B sb.U Q [] 2) (z1 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h257 t)
    have v1 := Classical.byContradiction (fun t => h64 t)
    have v2 := Not.intro (fun t => h2052 t z0 z1)
    have v3 := Classical.byContradiction (fun t => h1231 t v1 v2)
    have v4 := Not.intro (fun t => h77 t v3)
    have v5 := Classical.byContradiction (fun t => h80 t)
    have v6 := Classical.byContradiction (fun t => h506 v4 v5 t)
    have v7 := Classical.byContradiction (fun t => h378 t)
    have v8 := Not.intro (fun t => h2035 t z1)
    have v9 := Classical.byContradiction (fun t => h1736 t v7 v8)
    have v10 := Not.intro (fun t => h340 t v9)
    have v11 := Classical.byContradiction (fun t => h377 t)
    have v12 := Classical.byContradiction (fun t => h1040 v10 v11 t)
    have v13 := Classical.byContradiction (fun t => h73 t)
    have v14 := Classical.byContradiction (fun t => h1241 t v13 v2)
    have v15 := Not.intro (fun t => h62 t v14)
    have v16 := Classical.byContradiction (fun t => h39 t)
    have v17 := Not.intro (fun t => h2024 t z0 z1)
    have v18 := Classical.byContradiction (fun t => h1201 t v16 v17)
    have v19 := Not.intro (fun t => h27 t v18)
    have v20 := Classical.byContradiction (fun t => h211 t)
    have v21 := Not.intro (fun t => h2053 t z0 z1)
    have v22 := Classical.byContradiction (fun t => h1341 t v20 v21)
    have v23 := Not.intro (fun t => h253 t v22)
    have v24 := Classical.byContradiction (fun t => h239 t)
    have v25 := Classical.byContradiction (fun t => h1741 t v24 v17)
    have v26 := Not.intro (fun t => h194 t v25)
    have v27 := Classical.byContradiction (fun t => h228 t)
    have v28 := Classical.byContradiction (fun t => h1516 t v27 v17)
    have v29 := Not.intro (fun t => h195 t v28)
    have v30 := Classical.byContradiction (fun t => h233 t)
    have v31 := Classical.byContradiction (fun t => h1656 t v30 v17)
    have v32 := Not.intro (fun t => h199 t v31)
    have v33 := Classical.byContradiction (fun t => h22 t)
    have v34 := Not.intro (fun t => h43 t v33)
    have v35 := Classical.byContradiction (fun t => h46 t)
    have v36 := Classical.byContradiction (fun t => h445 v34 v35 t)
    have v37 := Not.intro (fun t => h642 v29 v32 v36 t)
    have v38 := Not.intro (fun t => h649 t v26 v37)
    have v39 := Classical.byContradiction (fun t => h183 t)
    have v40 := Not.intro (fun t => h250 t v39)
    have v41 := Classical.byContradiction (fun t => h209 t)
    have v42 := Classical.byContradiction (fun t => h1336 t v41 v21)
    have v43 := Not.intro (fun t => h252 t v42)
    have v44 := Classical.byContradiction (fun t => h36 t)
    have v45 := Classical.byContradiction (fun t => h1196 t v44 v17)
    have v46 := Not.intro (fun t => h25 t v45)
    have v47 := Classical.byContradiction (fun t => h225 t)
    have v48 := Classical.byContradiction (fun t => h1711 t v47 v17)
    have v49 := Not.intro (fun t => h189 t v48)
    have v50 := Classical.byContradiction (fun t => h221 t)
    have v51 := Classical.byContradiction (fun t => h1511 t v50 v17)
    have v52 := Not.intro (fun t => h190 t v51)
    have v53 := Classical.byContradiction (fun t => h223 t)
    have v54 := Classical.byContradiction (fun t => h1651 t v53 v17)
    have v55 := Not.intro (fun t => h191 t v54)
    have v56 := Not.intro (fun t => h632 v52 v55 v36 t)
    have v57 := Not.intro (fun t => h639 t v49 v56)
    have v58 := Classical.byContradiction (fun t => h2046 t z0)
    have v59 := Not.intro (fun t => h2041 t v43 v46 v57 v58)
    have v60 := Not.intro (fun t => h680 v40 t v59)
    have v61 := Not.intro (fun t => h243 t v27)
    have v62 := Classical.byContradiction (fun t => h446 v34 v35 t)
    have v63 := Not.intro (fun t => h1097 v29 v61 t v62)
    have v64 := Not.intro (fun t => h1878 t v63)
    have v65 := Classical.byContradiction (fun t => h93 t)
    have v66 := Classical.byContradiction (fun t => h1286 t v65 v8)
    have v67 := Not.intro (fun t => h85 t v66)
    have v68 := Classical.byContradiction (fun t => h92 t)
    have v69 := Classical.byContradiction (fun t => h561 v67 v68 t)
    have v70 := Classical.byContradiction (fun t => h522 v64 t v36 v69)
    have v71 := Not.intro (fun t => h173 t v44)
    have v72 := Not.intro (fun t => h615 v71 t v59)
    have v73 := Classical.byContradiction (fun t => h1158 v70 v72 t)
    have v74 := Not.intro (fun t => h1162 v32 v60 v73 t)
    have v75 := Not.intro (fun t => h946 v38 t v74)
    have v76 := Not.intro (fun t => h1855 v23 t v75)
    have v77 := Not.intro (fun t => h925 v19 t v76)
    have v78 := Classical.byContradiction (fun t => h419 t)
    have v79 := Not.intro (fun t => h426 t v78)
    have v80 := Not.intro (fun t => h1148 t v79 v63)
    have v81 := Not.intro (fun t => h783 t v79 v59)
    have v82 := Classical.byContradiction (fun t => h423 t)
    have v83 := Classical.byContradiction (fun t => h421 v81 v82 t)
    have v84 := Not.intro (fun t => h425 v83 t)
    have v85 := Classical.byContradiction (fun t => h136 t)
    have v86 := Not.intro (fun t => h161 t v85)
    have v87 := Not.intro (fun t => h583 t v86 v59)
    have v88 := Classical.byContradiction (fun t => h142 t)
    have v89 := Classical.byContradiction (fun t => h140 v87 v88 t)
    have v90 := Not.intro (fun t => h144 v89 t)
    have v91 := Classical.byContradiction (fun t => h1578 v66 v90 t)
    have v92 := Classical.byContradiction (fun t => h178 t)
    have v93 := Not.intro (fun t => h120 t v92)
    have v94 := Not.intro (fun t => h563 t v93 v59)
    have v95 := Classical.byContradiction (fun t => h110 t)
    have v96 := Classical.byContradiction (fun t => h108 v94 v95 t)
    have v97 := Not.intro (fun t => h112 v96 t)
    have v98 := Classical.byContradiction (fun t => h116 t)
    have v99 := Classical.byContradiction (fun t => h1296 v97 v98 t)
    have v100 := Classical.byContradiction (fun t => h1597 t v84 v91 v99)
    have v101 := Not.intro (fun t => h415 t v100)
    have v102 := Classical.byContradiction (fun t => h416 t)
    have v103 := Classical.byContradiction (fun t => h781 v101 v102 t)
    have v104 := Classical.byContradiction (fun t => h1838 v80 t v103)
    have v105 := Classical.byContradiction (fun t => h406 t)
    have v106 := Not.intro (fun t => h429 t v105)
    have v107 := Not.intro (fun t => h795 v106 t v59)
    have v108 := Classical.byContradiction (fun t => h1179 v104 v107 t)
    have v109 := Not.intro (fun t => h1795 t v77 v108)
    have v110 := Not.intro (fun t => h1801 t v109)
    have v111 := Classical.byContradiction (fun t => h127 t)
    have v112 := Classical.byContradiction (fun t => h126 v110 t v111)
    have v113 := Classical.byContradiction (fun t => h935 v15 v112 t)
    have v114 := Not.intro (fun t => h2054 t v6 v113 v2)
    have v115 := Classical.byContradiction (fun t => h269 t)
    have v116 := Classical.byContradiction (fun t => h1366 v114 v115 t)
    have v117 := Classical.byContradiction (fun t => h1295 v97 v98 t)
    have v118 := Not.intro (fun t => h1606 v114 t v2)
    have v119 := Classical.byContradiction (fun t => h1931 v118 t)
    have v120 := Classical.byContradiction (fun t => h2055 t v6 v12 v116 v117 v119 v2)
    have v121 := Classical.byContradiction (fun t => h1591 t v120 v2)
    have v122 := Not.intro (fun t => h259 t v121)
    have v123 := Classical.byContradiction (fun t => h255 t v0 v122)
    have v124 := Classical.byContradiction (fun t => h332 t)
    have v125 := Classical.byContradiction (fun t => h1586 t v124 v2)
    have v126 := Not.intro (fun t => h328 t v125)
    have v127 := Not.intro (fun t => h226 t v50)
    have v128 := Not.intro (fun t => h1092 v52 v127 t v62)
    have v129 := Not.intro (fun t => h1875 t v128)
    have v130 := Not.intro (fun t => h493 t v129 v59)
    have v131 := Classical.byContradiction (fun t => h59 t)
    have v132 := Classical.byContradiction (fun t => h56 v130 v131 t)
    have v133 := Not.intro (fun t => h61 v132 t)
    have v134 := Classical.byContradiction (fun t => h560 v67 v68 t)
    have v135 := Not.intro (fun t => h2044 t v17 v134)
    have v136 := Not.intro (fun t => h1214 t v135 v17)
    have v137 := Classical.byContradiction (fun t => h314 t)
    have v138 := Not.intro (fun t => h2011 t)
    have v139 := Classical.byContradiction (fun t => h1749 v137 v138 t)
    have v140 := Not.intro (fun t => h1572 v133 v136 t v139)
    have v141 := Classical.byContradiction (fun t => h1593 v121 t v140)
    have v142 := Not.intro (fun t => h329 t v141)
    have v143 := Not.intro (fun t => h325 t v126 v142)
    have v144 := Not.intro (fun t => h170 t v45)
    have v145 := Classical.byContradiction (fun t => h482 v129 t v36 v6)
    have v146 := Classical.byContradiction (fun t => h1154 v145 v72 t)
    have v147 := Not.intro (fun t => h872 v130 v144 t v146)
    exact h898 v123 v143 v147
  have h2057 (z0 : ¬ (dot sb.V0 (run B y [F 0, T 0]) ≠ 0)) (z1 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) (z2 : lit A sa.m P [T 1] 2) (z3 : (dot sa.V0 (run A x [F 1]) ≠ 0)) (z4 : ¬ lit A x P [T 0, F 2, D] 0) (z5 : ¬ lit A x P [F 0, F 2] 0) (z6 : ¬ lit B y Q [F 0, F 1] 2) (z7 : lit B y Q [F 2, F 1] 2) (z8 : ¬ lit A x P [F 0, F 2, F 2] 0) (z9 : ¬ lit A x P [D, F 1] 0) (z10 : ¬ lit A x P [F 0, F 2, U] 0) (z11 : lit A x P [F 2, U] 0) (z12 : ¬ lit A x P [F 1, D] 0) (z13 : ¬ lit A x P [F 0, F 1] 0) (z14 : ¬ lit A x P [F 0, F 1, F 1] 0) (z15 : (dot sa.l (run A x [T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h257 t)
    have v1 := Classical.byContradiction (fun t => h73 t)
    have v2 := Classical.byContradiction (fun t => h1241 t v1 z1)
    have v3 := Not.intro (fun t => h62 t v2)
    have v4 := Classical.byContradiction (fun t => h211 t)
    have v5 := Classical.byContradiction (fun t => h1341 t v4 z0)
    have v6 := Not.intro (fun t => h253 t v5)
    have v7 := Classical.byContradiction (fun t => h183 t)
    have v8 := Not.intro (fun t => h250 t v7)
    have v9 := Classical.byContradiction (fun t => h209 t)
    have v10 := Classical.byContradiction (fun t => h1336 t v9 z0)
    have v11 := Not.intro (fun t => h252 t v10)
    have v12 := Not.intro (fun t => h2041 t v11 z13 z14 z15)
    have v13 := Not.intro (fun t => h680 v8 t v12)
    have v14 := Classical.byContradiction (fun t => h36 t)
    have v15 := Not.intro (fun t => h173 t v14)
    have v16 := Not.intro (fun t => h615 v15 t v12)
    have v17 := Classical.byContradiction (fun t => h1158 z11 v16 t)
    have v18 := Not.intro (fun t => h1162 z10 v13 v17 t)
    have v19 := Not.intro (fun t => h946 z8 t v18)
    have v20 := Not.intro (fun t => h1855 v6 t v19)
    have v21 := Not.intro (fun t => h925 z5 t v20)
    have v22 := Classical.byContradiction (fun t => h419 t)
    have v23 := Not.intro (fun t => h426 t v22)
    have v24 := Not.intro (fun t => h783 t v23 v12)
    have v25 := Classical.byContradiction (fun t => h423 t)
    have v26 := Classical.byContradiction (fun t => h421 v24 v25 t)
    have v27 := Not.intro (fun t => h425 v26 t)
    have v28 := Classical.byContradiction (fun t => h136 t)
    have v29 := Not.intro (fun t => h161 t v28)
    have v30 := Not.intro (fun t => h583 t v29 v12)
    have v31 := Classical.byContradiction (fun t => h142 t)
    have v32 := Classical.byContradiction (fun t => h140 v30 v31 t)
    have v33 := Not.intro (fun t => h144 v32 t)
    have v34 := Classical.byContradiction (fun t => h1578 z7 v33 t)
    have v35 := Classical.byContradiction (fun t => h178 t)
    have v36 := Not.intro (fun t => h120 t v35)
    have v37 := Not.intro (fun t => h563 t v36 v12)
    have v38 := Classical.byContradiction (fun t => h110 t)
    have v39 := Classical.byContradiction (fun t => h108 v37 v38 t)
    have v40 := Not.intro (fun t => h112 v39 t)
    have v41 := Classical.byContradiction (fun t => h116 t)
    have v42 := Classical.byContradiction (fun t => h1296 v40 v41 t)
    have v43 := Classical.byContradiction (fun t => h1597 t v27 v34 v42)
    have v44 := Not.intro (fun t => h415 t v43)
    have v45 := Classical.byContradiction (fun t => h416 t)
    have v46 := Classical.byContradiction (fun t => h781 v44 v45 t)
    have v47 := Classical.byContradiction (fun t => h1838 z4 t v46)
    have v48 := Classical.byContradiction (fun t => h406 t)
    have v49 := Not.intro (fun t => h429 t v48)
    have v50 := Not.intro (fun t => h795 v49 t v12)
    have v51 := Classical.byContradiction (fun t => h1179 v47 v50 t)
    have v52 := Not.intro (fun t => h1795 t v21 v51)
    have v53 := Not.intro (fun t => h1801 t v52)
    have v54 := Classical.byContradiction (fun t => h127 t)
    have v55 := Classical.byContradiction (fun t => h126 v53 t v54)
    have v56 := Classical.byContradiction (fun t => h935 v3 v55 t)
    have v57 := Not.intro (fun t => h2054 t z3 v56 z1)
    have v58 := Classical.byContradiction (fun t => h269 t)
    have v59 := Classical.byContradiction (fun t => h1366 v57 v58 t)
    have v60 := Classical.byContradiction (fun t => h1295 v40 v41 t)
    have v61 := Not.intro (fun t => h1606 v57 t z1)
    have v62 := Classical.byContradiction (fun t => h1931 v61 t)
    have v63 := Classical.byContradiction (fun t => h2055 t z3 z2 v59 v60 v62 z1)
    have v64 := Classical.byContradiction (fun t => h1591 t v63 z1)
    have v65 := Not.intro (fun t => h259 t v64)
    have v66 := Classical.byContradiction (fun t => h255 t v0 v65)
    have v67 := Classical.byContradiction (fun t => h332 t)
    have v68 := Classical.byContradiction (fun t => h1586 t v67 z1)
    have v69 := Not.intro (fun t => h328 t v68)
    have v70 := Not.intro (fun t => h493 t z12 v12)
    have v71 := Classical.byContradiction (fun t => h59 t)
    have v72 := Classical.byContradiction (fun t => h56 v70 v71 t)
    have v73 := Not.intro (fun t => h61 v72 t)
    have v74 := Classical.byContradiction (fun t => h314 t)
    have v75 := Not.intro (fun t => h2011 t)
    have v76 := Classical.byContradiction (fun t => h1749 v74 v75 t)
    have v77 := Not.intro (fun t => h1572 v73 z6 t v76)
    have v78 := Classical.byContradiction (fun t => h1593 v64 t v77)
    have v79 := Not.intro (fun t => h329 t v78)
    have v80 := Not.intro (fun t => h325 t v69 v79)
    have v81 := Classical.byContradiction (fun t => h22 t)
    have v82 := Not.intro (fun t => h43 t v81)
    have v83 := Classical.byContradiction (fun t => h46 t)
    have v84 := Classical.byContradiction (fun t => h445 v82 v83 t)
    have v85 := Classical.byContradiction (fun t => h482 z12 t v84 z3)
    have v86 := Classical.byContradiction (fun t => h1154 v85 v16 t)
    have v87 := Not.intro (fun t => h872 v70 z9 t v86)
    exact h898 v66 v80 v87
  have h2058 (z0 : lit B y Q [F 0, T 0, F 0] 1) (z1 : lit A sa.U P [F 0] 1) (z2 : ¬ (dot sb.V0 (run B y [F 0]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h251 t z0)
    have v1 := Classical.byContradiction (fun t => h22 t)
    have v2 := Not.intro (fun t => h43 t v1)
    have v3 := Classical.byContradiction (fun t => h46 t)
    have v4 := Classical.byContradiction (fun t => h446 v2 v3 t)
    have v5 := Classical.byContradiction (fun t => h832 t v0 z1 v4)
    have v6 := Classical.byContradiction (fun t => h1526 t z0 z2)
    exact h249 v5 v6
  have h2059 (z0 : (dot sa.V0 (run A x [F 1]) ≠ 0)) (z1 : ¬ lit A x P [D, F 1] 0) (z2 : ¬ lit A x P [F 1, D] 0) (z3 : ¬ lit A sa.n P [D] 0) (z4 : lit B sb.n Q [F 0] 0) (z5 : lit A sa.m P [T 1] 2) (z6 : ¬ (dot sb.V0 (run B y [F 0, T 0]) ≠ 0)) (z7 : ¬ lit A x P [F 0, F 2] 0) (z8 : ¬ lit B y Q [F 0, F 1] 2) (z9 : lit B y Q [F 2, F 1] 2) (z10 : ¬ lit A x P [F 0, F 2, F 2] 0) (z11 : ¬ lit A x P [F 0, F 2, U] 0) (z12 : ¬ lit A x P [F 0, F 1] 0) (z13 : ¬ lit A x P [F 0, F 1, F 1] 0) (z14 : (dot sa.l (run A x [T 0]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h209 t)
    have v1 := Classical.byContradiction (fun t => h1336 t v0 z6)
    have v2 := Not.intro (fun t => h252 t v1)
    have v3 := Not.intro (fun t => h2041 t v2 z12 z13 z14)
    have v4 := Classical.byContradiction (fun t => h419 t)
    have v5 := Not.intro (fun t => h426 t v4)
    have v6 := Not.intro (fun t => h1148 t v5 z3)
    have v7 := Classical.byContradiction (fun t => h136 t)
    have v8 := Not.intro (fun t => h161 t v7)
    have v9 := Not.intro (fun t => h1068 t v8 z3)
    have v10 := Not.intro (fun t => h85 t z9)
    have v11 := Classical.byContradiction (fun t => h92 t)
    have v12 := Classical.byContradiction (fun t => h561 v10 v11 t)
    have v13 := Classical.byContradiction (fun t => h1787 v9 t v12)
    have v14 := Classical.byContradiction (fun t => h2057 z6 t z5 z0 v6 z7 z8 z9 z10 z1 z11 v13 z2 z12 z13 z14)
    have v15 := Classical.byContradiction (fun t => h35 t)
    have v16 := Classical.byContradiction (fun t => h450 z12 v15 t)
    have v17 := Classical.byContradiction (fun t => h22 t)
    have v18 := Not.intro (fun t => h43 t v17)
    have v19 := Classical.byContradiction (fun t => h46 t)
    have v20 := Classical.byContradiction (fun t => h445 v18 v19 t)
    have v21 := Classical.byContradiction (fun t => h482 z2 t v20 z0)
    have v22 := Not.intro (fun t => h2039 t v14 z4 z3)
    have v23 := Classical.byContradiction (fun t => h2043 v3 v14 v16 z1 v21 v22 z2 v9 v13 t)
    exact h1108 v23 v22 z3
  have h2060 (z0 : lit B sb.U Q [] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h136 t)
    have v1 := Not.intro (fun t => h161 t v0)
    have v2 := Classical.byContradiction (fun t => h22 t)
    have v3 := Not.intro (fun t => h169 t v2)
    have v4 := Classical.byContradiction (fun t => h114 t)
    have v5 := Not.intro (fun t => h2056 t z0)
    have v6 := Classical.byContradiction (fun t => h1290 t v4 v5)
    have v7 := Not.intro (fun t => h179 t v6)
    have v8 := Classical.byContradiction (fun t => h373 t)
    have v9 := Not.intro (fun t => h2035 t z0)
    have v10 := Classical.byContradiction (fun t => h1696 t v8 v9)
    have v11 := Classical.byContradiction (fun t => h1420 t v10 v5)
    have v12 := Not.intro (fun t => h333 t v11)
    have v13 := Classical.byContradiction (fun t => h1455 t v8 v5)
    have v14 := Not.intro (fun t => h365 t v13)
    have v15 := Classical.byContradiction (fun t => h91 t)
    have v16 := Classical.byContradiction (fun t => h1280 t v15 v5)
    have v17 := Not.intro (fun t => h84 t v16)
    have v18 := Classical.byContradiction (fun t => h90 t)
    have v19 := Classical.byContradiction (fun t => h556 v17 v18 t)
    have v20 := Not.intro (fun t => h847 v12 v14 t v19)
    have v21 := Not.intro (fun t => h818 t v7 v20)
    have v22 := Not.intro (fun t => h167 v3 t v21)
    have v23 := Classical.byContradiction (fun t => h177 t)
    have v24 := Classical.byContradiction (fun t => h174 v23 t v7)
    have v25 := Classical.byContradiction (fun t => h805 v22 v24 t)
    have v26 := Classical.byContradiction (fun t => h21 t)
    have v27 := Not.intro (fun t => h106 t v6)
    have v28 := Not.intro (fun t => h823 t v27 v20)
    have v29 := Classical.byContradiction (fun t => h18 v26 t v28)
    have v30 := Not.intro (fun t => h23 v29 t)
    have v31 := Not.intro (fun t => h43 t v2)
    have v32 := Not.intro (fun t => h121 t v6)
    have v33 := Not.intro (fun t => h339 t v11)
    have v34 := Not.intro (fun t => h376 t v13)
    have v35 := Not.intro (fun t => h1142 v33 v34 t v19)
    have v36 := Not.intro (fun t => h1083 t v32 v35)
    have v37 := Not.intro (fun t => h41 v31 t v36)
    have v38 := Classical.byContradiction (fun t => h155 t)
    have v39 := Classical.byContradiction (fun t => h1325 t v38 v5)
    have v40 := Not.intro (fun t => h163 t v39)
    have v41 := Not.intro (fun t => h159 v1 t v40)
    have v42 := Classical.byContradiction (fun t => h164 t)
    have v43 := Classical.byContradiction (fun t => h595 v41 v42 t)
    have v44 := Classical.byContradiction (fun t => h46 t)
    have v45 := Classical.byContradiction (fun t => h446 v31 v44 t)
    have v46 := Classical.byContradiction (fun t => h457 v37 t v43 v45)
    have v47 := Not.intro (fun t => h48 v46 t)
    have v48 := Not.intro (fun t => h1202 v30 v47 z0 t)
    have v49 := Not.intro (fun t => h2058 t v25 v48)
    have v50 := Not.intro (fun t => h2011 t)
    have v51 := Classical.byContradiction (fun t => h228 t)
    have v52 := Classical.byContradiction (fun t => h1516 t v51 v48)
    have v53 := Not.intro (fun t => h195 t v52)
    have v54 := Not.intro (fun t => h243 t v51)
    have v55 := Not.intro (fun t => h1097 v53 v54 t v45)
    have v56 := Not.intro (fun t => h1878 t v55)
    have v57 := Not.intro (fun t => h98 t v16)
    have v58 := Classical.byContradiction (fun t => h2004 v56 t v43 v57)
    have v59 := Not.intro (fun t => h103 v58 t)
    have v60 := Classical.byContradiction (fun t => h445 v31 v44 t)
    have v61 := Classical.byContradiction (fun t => h93 t)
    have v62 := Classical.byContradiction (fun t => h1286 t v61 v9)
    have v63 := Not.intro (fun t => h85 t v62)
    have v64 := Classical.byContradiction (fun t => h92 t)
    have v65 := Classical.byContradiction (fun t => h561 v63 v64 t)
    have v66 := Classical.byContradiction (fun t => h522 v56 t v60 v65)
    have v67 := Not.intro (fun t => h102 v66 t)
    have v68 := Classical.byContradiction (fun t => h32 t)
    have v69 := Classical.byContradiction (fun t => h1636 v67 v68 t)
    have v70 := Not.intro (fun t => h1642 v59 v47 t v69)
    have v71 := Not.intro (fun t => h1670 v50 t v70)
    have v72 := Not.intro (fun t => h1342 v49 v71 z0 t)
    have v73 := Classical.byContradiction (fun t => h1923 t v72)
    have v74 := Not.intro (fun t => h252 t v73)
    have v75 := Classical.byContradiction (fun t => h1895 t v48)
    have v76 := Not.intro (fun t => h25 t v75)
    have v77 := Classical.byContradiction (fun t => h225 t)
    have v78 := Classical.byContradiction (fun t => h1711 t v77 v48)
    have v79 := Not.intro (fun t => h189 t v78)
    have v80 := Classical.byContradiction (fun t => h221 t)
    have v81 := Classical.byContradiction (fun t => h1511 t v80 v48)
    have v82 := Not.intro (fun t => h190 t v81)
    have v83 := Classical.byContradiction (fun t => h223 t)
    have v84 := Classical.byContradiction (fun t => h1651 t v83 v48)
    have v85 := Not.intro (fun t => h191 t v84)
    have v86 := Not.intro (fun t => h632 v82 v85 v60 t)
    have v87 := Not.intro (fun t => h639 t v79 v86)
    have v88 := Classical.byContradiction (fun t => h110 t)
    have v89 := Classical.byContradiction (fun t => h178 t)
    have v90 := Not.intro (fun t => h120 t v89)
    have v91 := Not.intro (fun t => h118 v90 t v32)
    have v92 := Classical.byContradiction (fun t => h574 v88 v91 t)
    have v93 := Not.intro (fun t => h2041 t v74 v76 v87 v92)
    have v94 := Not.intro (fun t => h583 t v1 v93)
    have v95 := Classical.byContradiction (fun t => h142 t)
    have v96 := Classical.byContradiction (fun t => h140 v94 v95 t)
    have v97 := Not.intro (fun t => h144 v96 t)
    have v98 := Not.intro (fun t => h226 t v80)
    have v99 := Not.intro (fun t => h1092 v82 v98 t v45)
    have v100 := Not.intro (fun t => h1875 t v99)
    have v101 := Not.intro (fun t => h493 t v100 v93)
    have v102 := Classical.byContradiction (fun t => h59 t)
    have v103 := Classical.byContradiction (fun t => h56 v101 v102 t)
    have v104 := Not.intro (fun t => h61 v103 t)
    have v105 := Classical.byContradiction (fun t => h80 t)
    have v106 := Not.intro (fun t => h170 t v75)
    have v107 := Not.intro (fun t => h1259 t v67 v9)
    have v108 := Classical.byContradiction (fun t => h1490 v107 v0 t)
    have v109 := Classical.byContradiction (fun t => h378 t)
    have v110 := Classical.byContradiction (fun t => h1736 t v109 v9)
    have v111 := Not.intro (fun t => h340 t v110)
    have v112 := Classical.byContradiction (fun t => h377 t)
    have v113 := Classical.byContradiction (fun t => h1040 v111 v112 t)
    have v114 := Classical.byContradiction (fun t => h1897 t v48)
    have v115 := Not.intro (fun t => h27 t v114)
    have v116 := Classical.byContradiction (fun t => h560 v63 v64 t)
    have v117 := Not.intro (fun t => h2044 t v48 v116)
    have v118 := Not.intro (fun t => h1214 t v117 v48)
    have v119 := Classical.byContradiction (fun t => h239 t)
    have v120 := Classical.byContradiction (fun t => h1741 t v119 v48)
    have v121 := Not.intro (fun t => h194 t v120)
    have v122 := Classical.byContradiction (fun t => h233 t)
    have v123 := Classical.byContradiction (fun t => h1656 t v122 v48)
    have v124 := Not.intro (fun t => h199 t v123)
    have v125 := Not.intro (fun t => h642 v53 v124 v60 t)
    have v126 := Not.intro (fun t => h649 t v121 v125)
    have v127 := Not.intro (fun t => h2059 t v106 v100 v55 v108 v113 v72 v115 v118 v62 v126 v124 v76 v87 v92)
    have v128 := Classical.byContradiction (fun t => h506 t v105 v127)
    have v129 := Classical.byContradiction (fun t => h75 v100 v128 t)
    have v130 := Not.intro (fun t => h78 v129 t)
    have v131 := Classical.byContradiction (fun t => h60 t)
    have v132 := Not.intro (fun t => h77 v128 t)
    have v133 := Classical.byContradiction (fun t => h1234 v131 v132 t)
    have v134 := Not.intro (fun t => h1247 v104 v130 t v133)
    exact h1330 v97 v39 v134
  have h2063 (z0 : lit B y Q [F 2, F 2, F 0] 1) (z1 : lit B sb.U Q [] 0) : False := by
    have v0 := Not.intro (fun t => h2060 t)
    have v1 := Classical.byContradiction (fun t => h1433 z0 t v0)
    have v2 := Not.intro (fun t => h362 t v1)
    have v3 := Classical.byContradiction (fun t => h363 t)
    have v4 := Classical.byContradiction (fun t => h360 t v2 v3)
    have v5 := Not.intro (fun t => h356 t z0)
    have v6 := Classical.byContradiction (fun t => h64 t)
    have v7 := Classical.byContradiction (fun t => h1230 t v6 v0)
    have v8 := Not.intro (fun t => h77 t v7)
    have v9 := Classical.byContradiction (fun t => h80 t)
    have v10 := Classical.byContradiction (fun t => h505 v8 v9 t)
    have v11 := Not.intro (fun t => h747 v5 v2 v10 t)
    have v12 := Classical.byContradiction (fun t => h746 t v4 v11)
    have v13 := Classical.byContradiction (fun t => h352 v12 v5 t)
    have v14 := Not.intro (fun t => h357 v13 t)
    have v15 := Classical.byContradiction (fun t => h364 t)
    have v16 := Not.intro (fun t => h355 v12 t)
    have v17 := Not.intro (fun t => h361 v4 t)
    have v18 := Not.intro (fun t => h1422 v16 v17 z1 t)
    exact h1446 v14 v15 v18
  have h2064 (z0 : lit B y Q [F 2, T 2, T 0] 1) (z1 : lit B sb.U Q [] 0) : False := by
    have v0 := Not.intro (fun t => h2060 t)
    have v1 := Classical.byContradiction (fun t => h1465 t z0 v0)
    have v2 := Not.intro (fun t => h388 t v1)
    have v3 := Not.intro (fun t => h394 t z0)
    have v4 := Classical.byContradiction (fun t => h64 t)
    have v5 := Classical.byContradiction (fun t => h1230 t v4 v0)
    have v6 := Not.intro (fun t => h77 t v5)
    have v7 := Classical.byContradiction (fun t => h80 t)
    have v8 := Classical.byContradiction (fun t => h505 v6 v7 t)
    have v9 := Not.intro (fun t => h757 v2 v3 v8 t)
    have v10 := Classical.byContradiction (fun t => h1998 v9 v2 t)
    have v11 := Classical.byContradiction (fun t => h384 v10 v2 t)
    have v12 := Not.intro (fun t => h389 v11 t)
    have v13 := Classical.byContradiction (fun t => h396 t)
    have v14 := Not.intro (fun t => h387 v10 t)
    have v15 := Classical.byContradiction (fun t => h395 t)
    have v16 := Classical.byContradiction (fun t => h392 t v3 v15)
    have v17 := Not.intro (fun t => h393 v16 t)
    have v18 := Not.intro (fun t => h1457 v14 v17 z1 t)
    exact h1471 v12 v13 v18
  have h2065 (z0 : lit B y Q [F 2, F 0] 0) (z1 : (dot sa.V0 (run A x [F 2]) ≠ 0)) (z2 : ¬ lit B y Q [F 2, T 0] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h1258 z0 z2 t)
    have v1 := Not.intro (fun t => h2063 t v0)
    have v2 := Classical.byContradiction (fun t => h1259 z0 z2 t)
    have v3 := Not.intro (fun t => h2035 v2 t)
    have v4 := Not.intro (fun t => h1435 v1 t v3)
    have v5 := Not.intro (fun t => h2064 t v0)
    have v6 := Not.intro (fun t => h1682 v4 v5 t v2)
    have v7 := Classical.byContradiction (fun t => h1964 t v6)
    have v8 := Not.intro (fun t => h103 t v7)
    have v9 := Classical.byContradiction (fun t => h64 t)
    have v10 := Classical.byContradiction (fun t => h1230 t v9 v3)
    have v11 := Not.intro (fun t => h77 t v10)
    have v12 := Classical.byContradiction (fun t => h80 t)
    have v13 := Classical.byContradiction (fun t => h505 v11 v12 t)
    have v14 := Classical.byContradiction (fun t => h537 t v8 v13 z1)
    have v15 := Classical.byContradiction (fun t => h1270 t v7 v3)
    exact h97 v14 v15
  have h2066 (z0 : (dot sb.V0 (run B y [F 1]) ≠ 0)) (z1 : ¬ lit A x P [F 2, D] 0) (z2 : ¬ lit A sa.M1 P [] 0) (z3 : ¬ lit A x P [F 1, D] 0) (z4 : ¬ lit A x P [D, F 1] 0) (z5 : lit A x P [F 2, U] 0) (z6 : lit B sb.n Q [F 0] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h22 t)
    have v1 := Not.intro (fun t => h43 t v0)
    have v2 := Not.intro (fun t => h453 t v1 z2)
    have v3 := Classical.byContradiction (fun t => h1774 v2 t)
    have v4 := Classical.byContradiction (fun t => h64 t)
    have v5 := Not.intro (fun t => h2060 t)
    have v6 := Classical.byContradiction (fun t => h1230 t v4 v5)
    have v7 := Not.intro (fun t => h77 t v6)
    have v8 := Classical.byContradiction (fun t => h80 t)
    have v9 := Classical.byContradiction (fun t => h506 v7 v8 t)
    have v10 := Classical.byContradiction (fun t => h1781 z3 t v9)
    have v11 := Classical.byContradiction (fun t => h136 t)
    have v12 := Not.intro (fun t => h161 t v11)
    have v13 := Classical.byContradiction (fun t => h4 t)
    have v14 := Not.intro (fun t => h14 t v13)
    have v15 := Classical.byContradiction (fun t => h10 t)
    have v16 := Classical.byContradiction (fun t => h1185 t v15 v5)
    have v17 := Not.intro (fun t => h15 t v16)
    have v18 := Not.intro (fun t => h13 v14 v17 t)
    have v19 := Classical.byContradiction (fun t => h16 t)
    have v20 := Classical.byContradiction (fun t => h436 v18 v19 t)
    have v21 := Not.intro (fun t => h1067 z1 v12 t v20)
    have v22 := Not.intro (fun t => h2039 t z0 z6 v21)
    have v23 := Classical.byContradiction (fun t => h2043 z2 z0 v3 z4 v10 v22 z3 z1 z5 t)
    exact h1108 v23 v22 v21
  have h2067 (z0 : ¬ lit B y Q [F 1, F 1, F 2] 1) (z1 : ¬ lit B y Q [F 1, T 1, F 1] 2) (z2 : lit B sb.m Q [] 2) (z3 : lit A sa.m P [T 1] 2) (z4 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h64 t)
    have v1 := Classical.byContradiction (fun t => h1231 t v0 z4)
    have v2 := Not.intro (fun t => h77 t v1)
    have v3 := Classical.byContradiction (fun t => h80 t)
    have v4 := Classical.byContradiction (fun t => h269 t)
    have v5 := Classical.byContradiction (fun t => h1366 z0 v4 t)
    have v6 := Not.intro (fun t => h1606 z0 t z4)
    have v7 := Classical.byContradiction (fun t => h1931 v6 t)
    have v8 := Not.intro (fun t => h2055 z1 t z3 v5 z2 v7 z4)
    exact h506 v2 v3 v8
  have h2069 (z0 : lit B y Q [F 0, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h64 t)
    have v1 := Not.intro (fun t => h2060 t)
    have v2 := Classical.byContradiction (fun t => h1230 t v0 v1)
    have v3 := Not.intro (fun t => h77 t v2)
    have v4 := Classical.byContradiction (fun t => h80 t)
    have v5 := Classical.byContradiction (fun t => h1205 t z0 v1)
    have v6 := Not.intro (fun t => h44 t v5)
    have v7 := Not.intro (fun t => h48 t z0)
    have v8 := Classical.byContradiction (fun t => h22 t)
    have v9 := Not.intro (fun t => h43 t v8)
    have v10 := Classical.byContradiction (fun t => h46 t)
    have v11 := Classical.byContradiction (fun t => h446 v9 v10 t)
    have v12 := Not.intro (fun t => h457 v6 v7 t v11)
    exact h505 v3 v4 v12
  have h2070 (z0 : lit B y Q [F 0, F 0, F 0] 1) (z1 : ¬ lit B y Q [F 2, T 0] 1) : False := by
    have v0 := Not.intro (fun t => h185 t z0)
    have v1 := Classical.byContradiction (fun t => h64 t)
    have v2 := Not.intro (fun t => h2060 t)
    have v3 := Classical.byContradiction (fun t => h1230 t v1 v2)
    have v4 := Not.intro (fun t => h77 t v3)
    have v5 := Classical.byContradiction (fun t => h80 t)
    have v6 := Classical.byContradiction (fun t => h505 v4 v5 t)
    have v7 := Classical.byContradiction (fun t => h181 t)
    have v8 := Not.intro (fun t => h184 t v7)
    have v9 := Classical.byContradiction (fun t => h186 t)
    have v10 := Classical.byContradiction (fun t => h626 v8 v9 t)
    have v11 := Classical.byContradiction (fun t => h627 v0 t v6 v10)
    have v12 := Not.intro (fun t => h188 v11 t)
    have v13 := Not.intro (fun t => h2069 t)
    have v14 := Classical.byContradiction (fun t => h8 t)
    have v15 := Classical.byContradiction (fun t => h3 t)
    have v16 := Classical.byContradiction (fun t => h10 t)
    have v17 := Classical.byContradiction (fun t => h1185 t v16 v2)
    have v18 := Not.intro (fun t => h5 t v17)
    have v19 := Classical.byContradiction (fun t => h0 v15 v18 t)
    have v20 := Not.intro (fun t => h6 v19 t)
    have v21 := Classical.byContradiction (fun t => h1189 v14 v20 t)
    have v22 := Not.intro (fun t => h1642 z1 v13 t v21)
    have v23 := Not.intro (fun t => h1663 t v12 v22)
    have v24 := Not.intro (fun t => h2011 t)
    have v25 := Classical.byContradiction (fun t => h165 t)
    have v26 := Classical.byContradiction (fun t => h1640 z1 v25 t)
    have v27 := Not.intro (fun t => h1670 v24 t v22)
    have v28 := Not.intro (fun t => h1343 t v27 v2)
    have v29 := Classical.byContradiction (fun t => h1524 z0 v28 t)
    exact h1657 v23 v24 v26 v29
  have h2071 (z0 : lit B y Q [F 2, F 2, T 2] 0) (z1 : ¬ (dot sb.V0 (run B y [F 2]) ≠ 0)) (z2 : lit A sa.n P [T 2] 0) (z3 : (dot sa.V0 (run A x [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h351 t z0)
    have v1 := Classical.byContradiction (fun t => h1052 v0 t z2 z3)
    have v2 := Classical.byContradiction (fun t => h1744 z0 t z1)
    exact h383 v1 v2
  have h2072 (z0 : ¬ lit A x P [T 2, F 2] 0) (z1 : lit A sa.M2 P [] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h150 t)
    have v1 := Classical.byContradiction (fun t => h147 z0 t v0)
    have v2 := Classical.byContradiction (fun t => h136 t)
    have v3 := Not.intro (fun t => h161 t v2)
    have v4 := Not.intro (fun t => h587 z0 v3 z1 t)
    have v5 := Classical.byContradiction (fun t => h599 v1 t v4)
    have v6 := Classical.byContradiction (fun t => h165 t)
    have v7 := Not.intro (fun t => h2060 t)
    have v8 := Classical.byContradiction (fun t => h1310 t v6 v7)
    exact h162 v5 v8
  have h2073 (z0 : lit B y Q [F 2, F 2, F 2] 0) (z1 : (dot sa.r (run A x [F 2]) ≠ 0)) (z2 : lit A sa.M2 P [F 2] 0) (z3 : ¬ (dot sb.r (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h344 t z0)
    have v1 := Classical.byContradiction (fun t => h957 v0 t z2 z1)
    have v2 := Classical.byContradiction (fun t => h1609 z0 t z3)
    exact h398 v1 v2
  have h2074 (z0 : ¬ (dot sb.V0 (run B y [F 2]) ≠ 0)) (z1 : (dot sa.V0 (run A x [F 2]) ≠ 0)) (z2 : ¬ lit A x P [D, F 2] 0) (z3 : lit A sa.M2 P [] 0) (z4 : ¬ lit A x P [F 2, D] 0) (z5 : lit A sa.n P [T 2] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h364 t)
    have v1 := Classical.byContradiction (fun t => h349 t)
    have v2 := Classical.byContradiction (fun t => h375 t)
    have v3 := Classical.byContradiction (fun t => h1731 t v2 z0)
    have v4 := Not.intro (fun t => h400 t v3)
    have v5 := Classical.byContradiction (fun t => h1044 v1 v4 t)
    have v6 := Classical.byContradiction (fun t => h532 t z4 z3 v5)
    have v7 := Classical.byContradiction (fun t => h928 v6 z2 t)
    have v8 := Not.intro (fun t => h86 v6 t)
    have v9 := Classical.byContradiction (fun t => h22 t)
    have v10 := Not.intro (fun t => h43 t v9)
    have v11 := Classical.byContradiction (fun t => h46 t)
    have v12 := Classical.byContradiction (fun t => h445 v10 v11 t)
    have v13 := Classical.byContradiction (fun t => h522 z4 t v12 z1)
    have v14 := Not.intro (fun t => h102 v13 t)
    have v15 := Not.intro (fun t => h1259 t v14 z0)
    have v16 := Classical.byContradiction (fun t => h2072 t z3)
    have v17 := Not.intro (fun t => h148 v16 t)
    have v18 := Classical.byContradiction (fun t => h136 t)
    have v19 := Classical.byContradiction (fun t => h1305 v17 v18 t)
    have v20 := Not.intro (fun t => h1262 v8 v15 v19 t)
    have v21 := Not.intro (fun t => h2073 t v5 v7 v20)
    have v22 := Not.intro (fun t => h2071 t z0 z5 z1)
    have v23 := Classical.byContradiction (fun t => h157 t)
    have v24 := Classical.byContradiction (fun t => h1300 v17 v23 t)
    have v25 := Not.intro (fun t => h1427 v21 v22 v24 t)
    have v26 := Classical.byContradiction (fun t => h1446 t v0 v25)
    have v27 := Not.intro (fun t => h343 t v26)
    have v28 := Classical.byContradiction (fun t => h1569 v26 t z0)
    have v29 := Not.intro (fun t => h381 t v28)
    have v30 := Classical.byContradiction (fun t => h91 t)
    have v31 := Classical.byContradiction (fun t => h1281 t v30 z0)
    have v32 := Not.intro (fun t => h84 t v31)
    have v33 := Classical.byContradiction (fun t => h135 t)
    have v34 := Classical.byContradiction (fun t => h165 t)
    have v35 := Not.intro (fun t => h2060 t)
    have v36 := Classical.byContradiction (fun t => h1310 t v34 v35)
    have v37 := Not.intro (fun t => h137 t v36)
    have v38 := Classical.byContradiction (fun t => h132 v33 v37 t)
    have v39 := Classical.byContradiction (fun t => h830 v32 v38 t)
    exact h852 v27 v29 v39 z1
  have h2076 (z0 : ¬ lit B y Q [F 2, T 2, T 0] 1) (z1 : ¬ lit A x P [F 2, F 2, D] 2) (z2 : lit B sb.n Q [F 0] 1) (z3 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z4 : lit B sb.n Q [T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h1682 t z0 z4 z3)
    have v1 := Not.intro (fun t => h2035 z3 t)
    have v2 := Classical.byContradiction (fun t => h1435 t v0 v1)
    have v3 := Not.intro (fun t => h356 t v2)
    have v4 := Not.intro (fun t => h352 t v3 z1)
    have v5 := Not.intro (fun t => h362 t v0)
    have v6 := Classical.byContradiction (fun t => h363 t)
    have v7 := Classical.byContradiction (fun t => h360 t v5 v6)
    have v8 := Classical.byContradiction (fun t => h64 t)
    have v9 := Classical.byContradiction (fun t => h1230 t v8 v1)
    have v10 := Not.intro (fun t => h77 t v9)
    have v11 := Classical.byContradiction (fun t => h80 t)
    have v12 := Classical.byContradiction (fun t => h505 v10 v11 t)
    have v13 := Not.intro (fun t => h747 v3 v5 v12 t)
    exact h746 v4 v7 v13
  have h2077 (z0 : lit B y Q [F 2, T 2, T 0] 1) (z1 : ¬ lit A sa.n P [D] 0) (z2 : lit B sb.n Q [T 0] 0) (z3 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h394 t z0)
    have v1 := Classical.byContradiction (fun t => h395 t)
    have v2 := Classical.byContradiction (fun t => h392 t v0 v1)
    have v3 := Not.intro (fun t => h393 v2 t)
    have v4 := Classical.byContradiction (fun t => h1677 t v3 z2 z3)
    have v5 := Not.intro (fun t => h2064 z0 t)
    have v6 := Classical.byContradiction (fun t => h1425 t v4 v5)
    have v7 := Not.intro (fun t => h355 t v6)
    have v8 := Not.intro (fun t => h2035 z3 t)
    have v9 := Classical.byContradiction (fun t => h1465 t z0 v8)
    have v10 := Not.intro (fun t => h388 t v9)
    have v11 := Classical.byContradiction (fun t => h64 t)
    have v12 := Classical.byContradiction (fun t => h1230 t v11 v8)
    have v13 := Not.intro (fun t => h77 t v12)
    have v14 := Classical.byContradiction (fun t => h80 t)
    have v15 := Classical.byContradiction (fun t => h505 v13 v14 t)
    have v16 := Not.intro (fun t => h757 v10 v0 v15 t)
    have v17 := Classical.byContradiction (fun t => h1998 v16 v10 t)
    exact h1130 v7 v17 z1
  have h2078 (z0 : ¬ lit B y Q [F 2, T 0] 1) (z1 : lit A sa.M2 P [] 0) (z2 : ¬ lit A x P [F 2, D] 1) : False := by
    have v0 := Not.intro (fun t => h2070 t z0)
    have v1 := Not.intro (fun t => h2060 t)
    have v2 := Not.intro (fun t => h1268 t z0 v1)
    have v3 := Not.intro (fun t => h2069 t)
    have v4 := Not.intro (fun t => h1203 t v3 v1)
    have v5 := Classical.byContradiction (fun t => h8 t)
    have v6 := Classical.byContradiction (fun t => h3 t)
    have v7 := Classical.byContradiction (fun t => h10 t)
    have v8 := Classical.byContradiction (fun t => h1185 t v7 v1)
    have v9 := Not.intro (fun t => h5 t v8)
    have v10 := Classical.byContradiction (fun t => h0 v6 v9 t)
    have v11 := Not.intro (fun t => h6 v10 t)
    have v12 := Classical.byContradiction (fun t => h1189 v5 v11 t)
    have v13 := Not.intro (fun t => h1497 v2 v4 t v12)
    have v14 := Not.intro (fun t => h1533 t v0 v13)
    have v15 := Not.intro (fun t => h2011 t)
    have v16 := Not.intro (fun t => h1353 t v15 v1)
    have v17 := Classical.byContradiction (fun t => h165 t)
    have v18 := Classical.byContradiction (fun t => h1310 t v17 v1)
    have v19 := Classical.byContradiction (fun t => h1495 v2 v18 t)
    have v20 := Not.intro (fun t => h1527 v14 v16 v19 t)
    have v21 := Classical.byContradiction (fun t => h1953 t v20)
    have v22 := Not.intro (fun t => h195 t v21)
    have v23 := Classical.byContradiction (fun t => h228 t)
    have v24 := Not.intro (fun t => h243 t v23)
    have v25 := Classical.byContradiction (fun t => h22 t)
    have v26 := Not.intro (fun t => h43 t v25)
    have v27 := Classical.byContradiction (fun t => h46 t)
    have v28 := Classical.byContradiction (fun t => h446 v26 v27 t)
    have v29 := Not.intro (fun t => h1097 v22 v24 t v28)
    have v30 := Not.intro (fun t => h1878 t v29)
    have v31 := Classical.byContradiction (fun t => h64 t)
    have v32 := Classical.byContradiction (fun t => h1230 t v31 v1)
    have v33 := Not.intro (fun t => h77 t v32)
    have v34 := Classical.byContradiction (fun t => h80 t)
    have v35 := Classical.byContradiction (fun t => h505 v33 v34 t)
    have v36 := Classical.byContradiction (fun t => h2001 t v30 v35 z2)
    have v37 := Classical.byContradiction (fun t => h541 z2 v36 t)
    have v38 := Classical.byContradiction (fun t => h1787 v30 t v37)
    have v39 := Not.intro (fun t => h102 v38 t)
    have v40 := Classical.byContradiction (fun t => h153 t)
    have v41 := Classical.byContradiction (fun t => h1630 v39 v40 t)
    have v42 := Classical.byContradiction (fun t => h1897 t v20)
    have v43 := Not.intro (fun t => h171 t v42)
    have v44 := Classical.byContradiction (fun t => h239 t)
    have v45 := Classical.byContradiction (fun t => h1741 t v44 v20)
    have v46 := Not.intro (fun t => h194 t v45)
    have v47 := Classical.byContradiction (fun t => h238 t)
    have v48 := Classical.byContradiction (fun t => h1050 v46 v47 t)
    have v49 := Classical.byContradiction (fun t => h2074 t v37 v43 z1 v30 v48)
    have v50 := Not.intro (fun t => h2077 t v29 v41 v49)
    have v51 := Not.intro (fun t => h1463 t v50 v1)
    have v52 := Classical.byContradiction (fun t => h1557 t v51 v19 v49)
    have v53 := Not.intro (fun t => h356 t v52)
    have v54 := Classical.byContradiction (fun t => h1640 z0 v17 t)
    have v55 := Classical.byContradiction (fun t => h2076 v50 t v19 v49 v54)
    have v56 := Classical.byContradiction (fun t => h354 t v53 v55)
    have v57 := Classical.byContradiction (fun t => h1128 v56 t v29)
    have v58 := Not.intro (fun t => h387 v57 t)
    have v59 := Classical.byContradiction (fun t => h1682 t v50 v54 v49)
    have v60 := Not.intro (fun t => h362 t v59)
    have v61 := Classical.byContradiction (fun t => h363 t)
    have v62 := Classical.byContradiction (fun t => h360 t v60 v61)
    have v63 := Not.intro (fun t => h361 v62 t)
    have v64 := Classical.byContradiction (fun t => h1677 v63 t v41 v49)
    have v65 := Not.intro (fun t => h2065 t v37 v39)
    have v66 := Not.intro (fun t => h1257 v65 v39 t v49)
    exact h1460 v58 v64 v66
  have h2079 (z0 : ¬ lit B y Q [F 2, F 2, F 0] 1) (z1 : ¬ lit B y Q [F 2, T 2, T 0] 1) (z2 : (dot sb.r (run B y [F 0]) ≠ 0)) (z3 : lit B sb.M2 Q [F 0] 1) (z4 : lit B sb.M2 Q [T 0] 1) (z5 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h2011 t)
    have v1 := Not.intro (fun t => h2035 z5 t)
    have v2 := Not.intro (fun t => h1353 t v0 v1)
    have v3 := Not.intro (fun t => h1463 t z1 v1)
    have v4 := Not.intro (fun t => h1557 z0 v3 t z5)
    have v5 := Not.intro (fun t => h1528 t v2 v4)
    have v6 := Classical.byContradiction (fun t => h1532 v5 t z3 z2)
    have v7 := Not.intro (fun t => h185 t v6)
    have v8 := Not.intro (fun t => h1435 z0 t v1)
    have v9 := Not.intro (fun t => h1682 v8 z1 t z5)
    have v10 := Not.intro (fun t => h1658 t v0 v9)
    have v11 := Classical.byContradiction (fun t => h1662 v10 t z4 z2)
    have v12 := Not.intro (fun t => h188 t v11)
    have v13 := Classical.byContradiction (fun t => h64 t)
    have v14 := Classical.byContradiction (fun t => h1230 t v13 v1)
    have v15 := Not.intro (fun t => h77 t v14)
    have v16 := Classical.byContradiction (fun t => h80 t)
    have v17 := Classical.byContradiction (fun t => h505 v15 v16 t)
    have v18 := Classical.byContradiction (fun t => h181 t)
    have v19 := Not.intro (fun t => h184 t v18)
    have v20 := Classical.byContradiction (fun t => h186 t)
    have v21 := Classical.byContradiction (fun t => h626 v19 v20 t)
    exact h627 v7 v12 v17 v21
  have h2080 (z0 : ¬ lit B y Q [F 2, T 2, T 0] 1) (z1 : lit B sb.n Q [T 0] 0) (z2 : ¬ (dot sa.V0 (run A x [F 2]) ≠ 0)) (z3 : (dot sb.r (run B y [F 0]) ≠ 0)) (z4 : lit B sb.M2 Q [F 0] 1) (z5 : lit B sb.M2 Q [T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h92 t)
    have v1 := Classical.byContradiction (fun t => h561 t v0 z2)
    have v2 := Not.intro (fun t => h85 v1 t)
    have v3 := Classical.byContradiction (fun t => h93 t)
    have v4 := Classical.byContradiction (fun t => h1286 v2 v3 t)
    have v5 := Classical.byContradiction (fun t => h2079 t z0 z3 z4 z5 v4)
    have v6 := Not.intro (fun t => h356 t v5)
    have v7 := Not.intro (fun t => h2060 t)
    have v8 := Not.intro (fun t => h1463 t z0 v7)
    have v9 := Classical.byContradiction (fun t => h1558 v5 v8 t)
    have v10 := Classical.byContradiction (fun t => h1433 v5 t v7)
    have v11 := Classical.byContradiction (fun t => h1683 v10 z0 t)
    have v12 := Classical.byContradiction (fun t => h2076 z0 t v9 v4 v11)
    have v13 := Classical.byContradiction (fun t => h354 t v6 v12)
    have v14 := Classical.byContradiction (fun t => h1129 v13 t z2)
    have v15 := Not.intro (fun t => h387 v14 t)
    have v16 := Not.intro (fun t => h355 v13 t)
    have v17 := Not.intro (fun t => h2063 v5 t)
    have v18 := Not.intro (fun t => h1425 v16 t v17)
    have v19 := Classical.byContradiction (fun t => h1677 v18 t z1 v4)
    exact h1460 v15 v19 v17
  have h2081 (z0 : lit B y Q [F 2, T 0] 1) (z1 : ¬ lit A x P [F 2, D] 1) : False := by
    have v0 := Not.intro (fun t => h103 t z0)
    have v1 := Classical.byContradiction (fun t => h104 t)
    have v2 := Classical.byContradiction (fun t => h101 t v0 v1)
    have v3 := Not.intro (fun t => h102 v2 t)
    have v4 := Classical.byContradiction (fun t => h153 t)
    have v5 := Classical.byContradiction (fun t => h1630 v3 v4 t)
    have v6 := Classical.byContradiction (fun t => h64 t)
    have v7 := Not.intro (fun t => h2060 t)
    have v8 := Classical.byContradiction (fun t => h1230 t v6 v7)
    have v9 := Not.intro (fun t => h77 t v8)
    have v10 := Classical.byContradiction (fun t => h80 t)
    have v11 := Classical.byContradiction (fun t => h505 v9 v10 t)
    have v12 := Not.intro (fun t => h537 z1 v0 v11 t)
    have v13 := Classical.byContradiction (fun t => h228 t)
    have v14 := Not.intro (fun t => h243 t v13)
    have v15 := Classical.byContradiction (fun t => h2001 v0 t v11 z1)
    have v16 := Classical.byContradiction (fun t => h136 t)
    have v17 := Not.intro (fun t => h161 t v16)
    have v18 := Classical.byContradiction (fun t => h1068 v15 v17 t)
    have v19 := Classical.byContradiction (fun t => h22 t)
    have v20 := Not.intro (fun t => h43 t v19)
    have v21 := Classical.byContradiction (fun t => h46 t)
    have v22 := Classical.byContradiction (fun t => h446 v20 v21 t)
    have v23 := Classical.byContradiction (fun t => h1097 t v14 v18 v22)
    have v24 := Not.intro (fun t => h195 v23 t)
    have v25 := Classical.byContradiction (fun t => h181 t)
    have v26 := Classical.byContradiction (fun t => h1521 v24 v25 t)
    have v27 := Classical.byContradiction (fun t => h1270 t z0 v7)
    have v28 := Not.intro (fun t => h2069 t)
    have v29 := Not.intro (fun t => h1203 t v28 v7)
    have v30 := Classical.byContradiction (fun t => h1498 v27 v29 t)
    have v31 := Classical.byContradiction (fun t => h1643 z0 v28 t)
    have v32 := Classical.byContradiction (fun t => h2080 t v5 v12 v26 v30 v31)
    have v33 := Classical.byContradiction (fun t => h1465 t v32 v7)
    have v34 := Not.intro (fun t => h388 t v33)
    have v35 := Not.intro (fun t => h394 t v32)
    have v36 := Not.intro (fun t => h757 v34 v35 v11 t)
    have v37 := Classical.byContradiction (fun t => h1998 v36 v34 t)
    have v38 := Classical.byContradiction (fun t => h1131 t v37 v12)
    have v39 := Classical.byContradiction (fun t => h395 t)
    have v40 := Classical.byContradiction (fun t => h392 t v35 v39)
    have v41 := Not.intro (fun t => h393 v40 t)
    have v42 := Classical.byContradiction (fun t => h90 t)
    have v43 := Not.intro (fun t => h83 t v27)
    have v44 := Not.intro (fun t => h89 t z0)
    have v45 := Not.intro (fun t => h542 v43 v44 v11 t)
    have v46 := Classical.byContradiction (fun t => h556 t v42 v45)
    have v47 := Not.intro (fun t => h84 v46 t)
    have v48 := Classical.byContradiction (fun t => h91 t)
    have v49 := Classical.byContradiction (fun t => h1281 v47 v48 t)
    have v50 := Classical.byContradiction (fun t => h1677 t v41 v5 v49)
    have v51 := Not.intro (fun t => h2064 v32 t)
    have v52 := Classical.byContradiction (fun t => h1425 t v50 v51)
    exact h355 v38 v52
  have h2082 (z0 : lit B y Q [F 2, T 2, T 0] 1) (z1 : (dot sa.V0 (run A x [F 2]) ≠ 0)) (z2 : ¬ lit B sb.M2 Q [T 0] 1) (z3 : ¬ lit B sb.M2 Q [F 0] 1) (z4 : ¬ lit A sa.n P [D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h165 t)
    have v1 := Not.intro (fun t => h2060 t)
    have v2 := Classical.byContradiction (fun t => h1310 t v0 v1)
    have v3 := Not.intro (fun t => h137 t v2)
    have v4 := Classical.byContradiction (fun t => h1465 t z0 v1)
    have v5 := Classical.byContradiction (fun t => h136 t)
    have v6 := Not.intro (fun t => h161 t v5)
    have v7 := Not.intro (fun t => h1068 t v6 z4)
    have v8 := Classical.byContradiction (fun t => h1787 v7 t z1)
    have v9 := Not.intro (fun t => h102 v8 t)
    have v10 := Classical.byContradiction (fun t => h153 t)
    have v11 := Classical.byContradiction (fun t => h1630 v9 v10 t)
    have v12 := Not.intro (fun t => h2077 z0 z4 v11 t)
    have v13 := Classical.byContradiction (fun t => h1561 t v4 v12)
    have v14 := Not.intro (fun t => h342 t v13)
    have v15 := Not.intro (fun t => h380 t v4)
    have v16 := Not.intro (fun t => h837 v14 v15 t z1)
    have v17 := Not.intro (fun t => h808 t v3 v16)
    have v18 := Classical.byContradiction (fun t => h1563 v13 t z3)
    have v19 := Not.intro (fun t => h397 t v18)
    have v20 := Classical.byContradiction (fun t => h349 t)
    have v21 := Classical.byContradiction (fun t => h375 t)
    have v22 := Classical.byContradiction (fun t => h1731 t v21 v12)
    have v23 := Not.intro (fun t => h400 t v22)
    have v24 := Classical.byContradiction (fun t => h1044 v20 v23 t)
    have v25 := Not.intro (fun t => h842 v14 v19 t v24)
    have v26 := Not.intro (fun t => h815 v17 t v25)
    have v27 := Classical.byContradiction (fun t => h64 t)
    have v28 := Classical.byContradiction (fun t => h1230 t v27 v1)
    have v29 := Not.intro (fun t => h77 t v28)
    have v30 := Classical.byContradiction (fun t => h80 t)
    have v31 := Classical.byContradiction (fun t => h505 v29 v30 t)
    have v32 := Classical.byContradiction (fun t => h91 t)
    have v33 := Classical.byContradiction (fun t => h1281 t v32 v12)
    have v34 := Not.intro (fun t => h84 t v33)
    have v35 := Classical.byContradiction (fun t => h90 t)
    have v36 := Classical.byContradiction (fun t => h556 v34 v35 t)
    have v37 := Classical.byContradiction (fun t => h542 v17 t v31 v36)
    have v38 := Classical.byContradiction (fun t => h1686 t z0 v12)
    have v39 := Not.intro (fun t => h348 t v38)
    have v40 := Classical.byContradiction (fun t => h1688 v38 t z2)
    have v41 := Not.intro (fun t => h399 t v40)
    have v42 := Not.intro (fun t => h987 v39 v41 t v24)
    have v43 := Classical.byContradiction (fun t => h973 v37 t v42)
    exact h1816 v26 v43
  have h2083 (z0 : ¬ lit A x P [T 0, F 1] 0) (z1 : ¬ lit B y Q [F 0, F 1] 2) (z2 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) (z3 : lit A sa.m P [T 1] 2) : False := by
    have v0 := Classical.byContradiction (fun t => h257 t)
    have v1 := Classical.byContradiction (fun t => h64 t)
    have v2 := Classical.byContradiction (fun t => h1231 t v1 z2)
    have v3 := Not.intro (fun t => h77 t v2)
    have v4 := Classical.byContradiction (fun t => h80 t)
    have v5 := Classical.byContradiction (fun t => h506 v3 v4 t)
    have v6 := Classical.byContradiction (fun t => h73 t)
    have v7 := Classical.byContradiction (fun t => h1241 t v6 z2)
    have v8 := Not.intro (fun t => h62 t v7)
    have v9 := Classical.byContradiction (fun t => h123 t)
    have v10 := Not.intro (fun t => h131 t v9)
    have v11 := Classical.byContradiction (fun t => h165 t)
    have v12 := Not.intro (fun t => h2060 t)
    have v13 := Classical.byContradiction (fun t => h1310 t v11 v12)
    have v14 := Not.intro (fun t => h162 t v13)
    have v15 := Classical.byContradiction (fun t => h314 t)
    have v16 := Classical.byContradiction (fun t => h1400 t v15 v12)
    have v17 := Classical.byContradiction (fun t => h1546 t v16 z2)
    have v18 := Not.intro (fun t => h277 t v17)
    have v19 := Not.intro (fun t => h321 t v16)
    have v20 := Not.intro (fun t => h1112 v18 v19 t v5)
    have v21 := Not.intro (fun t => h1078 t v14 v20)
    have v22 := Not.intro (fun t => h2081 t v21)
    have v23 := Not.intro (fun t => h2078 v22 t v21)
    have v24 := Not.intro (fun t => h578 t v10 v23)
    have v25 := Classical.byContradiction (fun t => h127 t)
    have v26 := Classical.byContradiction (fun t => h126 v24 t v25)
    have v27 := Classical.byContradiction (fun t => h935 v8 v26 t)
    have v28 := Not.intro (fun t => h2054 t v5 v27 z2)
    have v29 := Classical.byContradiction (fun t => h110 t)
    have v30 := Classical.byContradiction (fun t => h108 z0 v29 t)
    have v31 := Not.intro (fun t => h112 v30 t)
    have v32 := Classical.byContradiction (fun t => h116 t)
    have v33 := Classical.byContradiction (fun t => h1295 v31 v32 t)
    have v34 := Classical.byContradiction (fun t => h2067 v28 t v33 z3 z2)
    have v35 := Classical.byContradiction (fun t => h1591 t v34 z2)
    have v36 := Not.intro (fun t => h259 t v35)
    have v37 := Classical.byContradiction (fun t => h255 t v0 v36)
    have v38 := Not.intro (fun t => h2070 t v22)
    have v39 := Not.intro (fun t => h1268 t v22 v12)
    have v40 := Not.intro (fun t => h2069 t)
    have v41 := Not.intro (fun t => h1203 t v40 v12)
    have v42 := Classical.byContradiction (fun t => h8 t)
    have v43 := Classical.byContradiction (fun t => h3 t)
    have v44 := Classical.byContradiction (fun t => h10 t)
    have v45 := Classical.byContradiction (fun t => h1185 t v44 v12)
    have v46 := Not.intro (fun t => h5 t v45)
    have v47 := Classical.byContradiction (fun t => h0 v43 v46 t)
    have v48 := Not.intro (fun t => h6 v47 t)
    have v49 := Classical.byContradiction (fun t => h1189 v42 v48 t)
    have v50 := Not.intro (fun t => h1497 v39 v41 t v49)
    have v51 := Not.intro (fun t => h1533 t v38 v50)
    have v52 := Not.intro (fun t => h2011 t)
    have v53 := Not.intro (fun t => h1353 t v52 v12)
    have v54 := Classical.byContradiction (fun t => h1495 v39 v13 t)
    have v55 := Not.intro (fun t => h1527 v51 v53 v54 t)
    have v56 := Classical.byContradiction (fun t => h1951 t v55)
    have v57 := Not.intro (fun t => h190 t v56)
    have v58 := Classical.byContradiction (fun t => h221 t)
    have v59 := Not.intro (fun t => h226 t v58)
    have v60 := Classical.byContradiction (fun t => h22 t)
    have v61 := Not.intro (fun t => h43 t v60)
    have v62 := Classical.byContradiction (fun t => h46 t)
    have v63 := Classical.byContradiction (fun t => h446 v61 v62 t)
    have v64 := Not.intro (fun t => h1092 v57 v59 t v63)
    have v65 := Not.intro (fun t => h1875 t v64)
    have v66 := Classical.byContradiction (fun t => h178 t)
    have v67 := Not.intro (fun t => h120 t v66)
    have v68 := Classical.byContradiction (fun t => h135 t)
    have v69 := Not.intro (fun t => h137 t v13)
    have v70 := Classical.byContradiction (fun t => h132 v68 v69 t)
    have v71 := Not.intro (fun t => h138 v70 t)
    have v72 := Classical.byContradiction (fun t => h155 t)
    have v73 := Classical.byContradiction (fun t => h1325 v71 v72 t)
    have v74 := Classical.byContradiction (fun t => h2046 t v73)
    have v75 := Not.intro (fun t => h562 z0 v67 t v74)
    have v76 := Not.intro (fun t => h493 t v65 v75)
    have v77 := Classical.byContradiction (fun t => h1895 t v55)
    have v78 := Not.intro (fun t => h170 t v77)
    have v79 := Classical.byContradiction (fun t => h445 v61 v62 t)
    have v80 := Classical.byContradiction (fun t => h482 v65 t v79 v5)
    have v81 := Classical.byContradiction (fun t => h36 t)
    have v82 := Not.intro (fun t => h173 t v81)
    have v83 := Not.intro (fun t => h615 v82 t v75)
    have v84 := Classical.byContradiction (fun t => h1154 v80 v83 t)
    have v85 := Not.intro (fun t => h872 v76 v78 t v84)
    have v86 := Classical.byContradiction (fun t => h898 v37 t v85)
    have v87 := Classical.byContradiction (fun t => h332 t)
    have v88 := Classical.byContradiction (fun t => h1586 t v87 z2)
    have v89 := Not.intro (fun t => h328 t v88)
    have v90 := Classical.byContradiction (fun t => h325 v86 v89 t)
    have v91 := Classical.byContradiction (fun t => h59 t)
    have v92 := Classical.byContradiction (fun t => h56 v76 v91 t)
    have v93 := Not.intro (fun t => h61 v92 t)
    have v94 := Classical.byContradiction (fun t => h1749 v15 v52 t)
    have v95 := Not.intro (fun t => h1572 v93 z1 t v94)
    have v96 := Classical.byContradiction (fun t => h1593 v35 t v95)
    exact h329 v90 v96
  have h2084 (z0 : lit B y Q [F 2, F 0, F 2] 1) (z1 : ¬ lit A sa.U P [F 2] 0) (z2 : ¬ (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h337 t z0)
    have v1 := Classical.byContradiction (fun t => h371 t)
    have v2 := Classical.byContradiction (fun t => h1626 t v1 z2)
    have v3 := Not.intro (fun t => h338 t v2)
    have v4 := Not.intro (fun t => h334 t v0 v3)
    have v5 := Classical.byContradiction (fun t => h1614 z0 t z2)
    have v6 := Not.intro (fun t => h369 t v5)
    have v7 := Classical.byContradiction (fun t => h370 t)
    have v8 := Classical.byContradiction (fun t => h368 t v6 v7)
    exact h955 v4 v8 z1
  have h2085 (z0 : ¬ (dot sb.V0 (run B y [F 2]) ≠ 0)) (z1 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h346 t)
    have v1 := Classical.byContradiction (fun t => h165 t)
    have v2 := Not.intro (fun t => h2060 t)
    have v3 := Classical.byContradiction (fun t => h1310 t v1 v2)
    have v4 := Not.intro (fun t => h162 t v3)
    have v5 := Classical.byContradiction (fun t => h314 t)
    have v6 := Classical.byContradiction (fun t => h1400 t v5 v2)
    have v7 := Classical.byContradiction (fun t => h1546 t v6 z1)
    have v8 := Not.intro (fun t => h277 t v7)
    have v9 := Not.intro (fun t => h321 t v6)
    have v10 := Classical.byContradiction (fun t => h64 t)
    have v11 := Classical.byContradiction (fun t => h1231 t v10 z1)
    have v12 := Not.intro (fun t => h77 t v11)
    have v13 := Classical.byContradiction (fun t => h80 t)
    have v14 := Classical.byContradiction (fun t => h506 v12 v13 t)
    have v15 := Not.intro (fun t => h1112 v8 v9 t v14)
    have v16 := Not.intro (fun t => h1078 t v4 v15)
    have v17 := Not.intro (fun t => h2081 t v16)
    have v18 := Not.intro (fun t => h2070 t v17)
    have v19 := Not.intro (fun t => h1268 t v17 v2)
    have v20 := Not.intro (fun t => h2069 t)
    have v21 := Not.intro (fun t => h1203 t v20 v2)
    have v22 := Classical.byContradiction (fun t => h8 t)
    have v23 := Classical.byContradiction (fun t => h3 t)
    have v24 := Classical.byContradiction (fun t => h10 t)
    have v25 := Classical.byContradiction (fun t => h1185 t v24 v2)
    have v26 := Not.intro (fun t => h5 t v25)
    have v27 := Classical.byContradiction (fun t => h0 v23 v26 t)
    have v28 := Not.intro (fun t => h6 v27 t)
    have v29 := Classical.byContradiction (fun t => h1189 v22 v28 t)
    have v30 := Not.intro (fun t => h1497 v19 v21 t v29)
    have v31 := Not.intro (fun t => h1533 t v18 v30)
    have v32 := Classical.byContradiction (fun t => h373 t)
    have v33 := Classical.byContradiction (fun t => h1696 t v32 z0)
    have v34 := Not.intro (fun t => h2002 v33 t)
    have v35 := Not.intro (fun t => h1353 t v34 v2)
    have v36 := Classical.byContradiction (fun t => h1495 v19 v3 t)
    have v37 := Not.intro (fun t => h1527 v31 v35 v36 t)
    have v38 := Classical.byContradiction (fun t => h1897 t v37)
    have v39 := Not.intro (fun t => h27 t v38)
    have v40 := Classical.byContradiction (fun t => h178 t)
    have v41 := Not.intro (fun t => h120 t v40)
    have v42 := Not.intro (fun t => h2078 v17 t v16)
    have v43 := Not.intro (fun t => h568 t v41 v42)
    have v44 := Classical.byContradiction (fun t => h1895 t v37)
    have v45 := Not.intro (fun t => h25 t v44)
    have v46 := Classical.byContradiction (fun t => h93 t)
    have v47 := Classical.byContradiction (fun t => h1286 t v46 z0)
    have v48 := Not.intro (fun t => h85 t v47)
    have v49 := Classical.byContradiction (fun t => h92 t)
    have v50 := Classical.byContradiction (fun t => h560 v48 v49 t)
    have v51 := Not.intro (fun t => h2044 t v37 v50)
    have v52 := Not.intro (fun t => h1214 t v51 v37)
    have v53 := Classical.byContradiction (fun t => h378 t)
    have v54 := Classical.byContradiction (fun t => h1736 t v53 z0)
    have v55 := Not.intro (fun t => h340 t v54)
    have v56 := Classical.byContradiction (fun t => h377 t)
    have v57 := Classical.byContradiction (fun t => h1040 v55 v56 t)
    have v58 := Classical.byContradiction (fun t => h2083 t v52 z1 v57)
    have v59 := Classical.byContradiction (fun t => h871 v45 v58 t)
    have v60 := Not.intro (fun t => h922 v39 v43 t v59)
    have v61 := Not.intro (fun t => h2084 t v60 z0)
    have v62 := Classical.byContradiction (fun t => h136 t)
    have v63 := Not.intro (fun t => h161 t v62)
    have v64 := Not.intro (fun t => h588 t v63 v42)
    have v65 := Classical.byContradiction (fun t => h150 t)
    have v66 := Classical.byContradiction (fun t => h147 v64 t v65)
    have v67 := Classical.byContradiction (fun t => h598 v66 v4 t)
    have v68 := Classical.byContradiction (fun t => h349 t)
    have v69 := Classical.byContradiction (fun t => h375 t)
    have v70 := Classical.byContradiction (fun t => h1731 t v69 z0)
    have v71 := Not.intro (fun t => h400 t v70)
    have v72 := Classical.byContradiction (fun t => h1044 v68 v71 t)
    have v73 := Classical.byContradiction (fun t => h547 t v16 v67 v72)
    have v74 := Not.intro (fun t => h87 v73 t)
    have v75 := Not.intro (fun t => h149 v66 t)
    have v76 := Classical.byContradiction (fun t => h1320 v75 v3 t)
    have v77 := Not.intro (fun t => h1272 v74 v19 v76 t)
    have v78 := Not.intro (fun t => h1619 t v61 v77)
    have v79 := Classical.byContradiction (fun t => h561 v48 v49 t)
    have v80 := Not.intro (fun t => h1642 v17 v20 t v29)
    have v81 := Classical.byContradiction (fun t => h91 t)
    have v82 := Classical.byContradiction (fun t => h1281 t v81 z0)
    have v83 := Not.intro (fun t => h98 t v82)
    have v84 := Not.intro (fun t => h94 t v16 v83)
    have v85 := Classical.byContradiction (fun t => h4 t)
    have v86 := Not.intro (fun t => h14 t v85)
    have v87 := Not.intro (fun t => h15 t v25)
    have v88 := Not.intro (fun t => h13 v86 v87 t)
    have v89 := Classical.byContradiction (fun t => h16 t)
    have v90 := Classical.byContradiction (fun t => h436 v88 v89 t)
    have v91 := Not.intro (fun t => h1067 v84 v63 t v90)
    have v92 := Not.intro (fun t => h2082 t v79 v80 v30 v91)
    have v93 := Not.intro (fun t => h1463 t v92 v2)
    have v94 := Not.intro (fun t => h1559 t v93 z0)
    have v95 := Not.intro (fun t => h1437 v78 v94 v76 t)
    have v96 := Classical.byContradiction (fun t => h1449 v0 t v95)
    have v97 := Not.intro (fun t => h343 t v96)
    have v98 := Classical.byContradiction (fun t => h1569 v96 t z0)
    have v99 := Not.intro (fun t => h381 t v98)
    have v100 := Not.intro (fun t => h84 t v82)
    have v101 := Classical.byContradiction (fun t => h135 t)
    have v102 := Not.intro (fun t => h137 t v3)
    have v103 := Classical.byContradiction (fun t => h132 v101 v102 t)
    have v104 := Classical.byContradiction (fun t => h830 v100 v103 t)
    exact h852 v97 v99 v104 v79
  have h2086 (z0 : ¬ (dot sb.V0 (run B y [F 1]) ≠ 0)) : False := by
    have v0 := Classical.byContradiction (fun t => h165 t)
    have v1 := Not.intro (fun t => h2060 t)
    have v2 := Classical.byContradiction (fun t => h1310 t v0 v1)
    have v3 := Not.intro (fun t => h162 t v2)
    have v4 := Classical.byContradiction (fun t => h314 t)
    have v5 := Classical.byContradiction (fun t => h1400 t v4 v1)
    have v6 := Classical.byContradiction (fun t => h1546 t v5 z0)
    have v7 := Not.intro (fun t => h277 t v6)
    have v8 := Not.intro (fun t => h321 t v5)
    have v9 := Classical.byContradiction (fun t => h64 t)
    have v10 := Classical.byContradiction (fun t => h1231 t v9 z0)
    have v11 := Not.intro (fun t => h77 t v10)
    have v12 := Classical.byContradiction (fun t => h80 t)
    have v13 := Classical.byContradiction (fun t => h506 v11 v12 t)
    have v14 := Not.intro (fun t => h1112 v7 v8 t v13)
    have v15 := Not.intro (fun t => h1078 t v3 v14)
    have v16 := Not.intro (fun t => h2081 t v15)
    have v17 := Not.intro (fun t => h2070 t v16)
    have v18 := Not.intro (fun t => h1268 t v16 v1)
    have v19 := Not.intro (fun t => h2069 t)
    have v20 := Not.intro (fun t => h1203 t v19 v1)
    have v21 := Classical.byContradiction (fun t => h8 t)
    have v22 := Classical.byContradiction (fun t => h3 t)
    have v23 := Classical.byContradiction (fun t => h10 t)
    have v24 := Classical.byContradiction (fun t => h1185 t v23 v1)
    have v25 := Not.intro (fun t => h5 t v24)
    have v26 := Classical.byContradiction (fun t => h0 v22 v25 t)
    have v27 := Not.intro (fun t => h6 v26 t)
    have v28 := Classical.byContradiction (fun t => h1189 v21 v27 t)
    have v29 := Not.intro (fun t => h1497 v18 v20 t v28)
    have v30 := Not.intro (fun t => h1533 t v17 v29)
    have v31 := Not.intro (fun t => h2011 t)
    have v32 := Not.intro (fun t => h1353 t v31 v1)
    have v33 := Classical.byContradiction (fun t => h1495 v18 v2 t)
    have v34 := Not.intro (fun t => h1527 v30 v32 v33 t)
    have v35 := Classical.byContradiction (fun t => h1953 t v34)
    have v36 := Not.intro (fun t => h195 t v35)
    have v37 := Classical.byContradiction (fun t => h228 t)
    have v38 := Not.intro (fun t => h243 t v37)
    have v39 := Classical.byContradiction (fun t => h22 t)
    have v40 := Not.intro (fun t => h43 t v39)
    have v41 := Classical.byContradiction (fun t => h46 t)
    have v42 := Classical.byContradiction (fun t => h446 v40 v41 t)
    have v43 := Not.intro (fun t => h1097 v36 v38 t v42)
    have v44 := Not.intro (fun t => h1878 t v43)
    have v45 := Classical.byContradiction (fun t => h505 v11 v12 t)
    have v46 := Classical.byContradiction (fun t => h2001 t v44 v45 v15)
    have v47 := Classical.byContradiction (fun t => h541 v15 v46 t)
    have v48 := Not.intro (fun t => h1642 v16 v19 t v28)
    have v49 := Not.intro (fun t => h2082 t v47 v48 v29 v43)
    have v50 := Not.intro (fun t => h1463 t v49 v1)
    have v51 := Classical.byContradiction (fun t => h2085 t z0)
    have v52 := Classical.byContradiction (fun t => h1557 t v50 v33 v51)
    have v53 := Not.intro (fun t => h356 t v52)
    have v54 := Classical.byContradiction (fun t => h1640 v16 v0 t)
    have v55 := Classical.byContradiction (fun t => h2076 v49 t v33 v51 v54)
    have v56 := Classical.byContradiction (fun t => h354 t v53 v55)
    have v57 := Classical.byContradiction (fun t => h1128 v56 t v43)
    have v58 := Not.intro (fun t => h387 v57 t)
    have v59 := Classical.byContradiction (fun t => h1682 t v49 v54 v51)
    have v60 := Not.intro (fun t => h362 t v59)
    have v61 := Classical.byContradiction (fun t => h363 t)
    have v62 := Classical.byContradiction (fun t => h360 t v60 v61)
    have v63 := Not.intro (fun t => h361 v62 t)
    have v64 := Classical.byContradiction (fun t => h1787 v44 t v47)
    have v65 := Not.intro (fun t => h102 v64 t)
    have v66 := Classical.byContradiction (fun t => h153 t)
    have v67 := Classical.byContradiction (fun t => h1630 v65 v66 t)
    have v68 := Classical.byContradiction (fun t => h1677 v63 t v67 v51)
    have v69 := Not.intro (fun t => h2063 v52 t)
    exact h1460 v58 v68 v69
  have h2087 (z0 : ¬ lit A sa.n P [D] 0) (z1 : (dot sa.V0 (run A x [F 2]) ≠ 0)) (z2 : ¬ lit B y Q [F 2, F 2, T 0] 0) (z3 : ¬ lit B sb.U Q [] 0) (z4 : (dot sb.V0 (run B y [F 2]) ≠ 0)) (z5 : lit A x P [F 2, F 2, D] 0) : False := by
    have v0 := Classical.byContradiction (fun t => h1128 z5 t z0)
    have v1 := Not.intro (fun t => h387 v0 t)
    have v2 := Not.intro (fun t => h1460 v1 t z3)
    have v3 := Classical.byContradiction (fun t => h136 t)
    have v4 := Not.intro (fun t => h161 t v3)
    have v5 := Not.intro (fun t => h1068 t v4 z0)
    have v6 := Classical.byContradiction (fun t => h1787 v5 t z1)
    have v7 := Not.intro (fun t => h102 v6 t)
    have v8 := Classical.byContradiction (fun t => h153 t)
    have v9 := Classical.byContradiction (fun t => h1630 v7 v8 t)
    exact h1677 z2 v2 v9 z4
  have h2088 (z0 : lit B y Q [F 2, T 0] 1) : False := by
    have v0 := Classical.byContradiction (fun t => h2081 z0 t)
    have v1 := Not.intro (fun t => h97 v0 t)
    have v2 := Not.intro (fun t => h2060 t)
    exact h1270 v1 z0 v2
  have h2089 (z0 : (dot sa.V0 (run A x [F 2]) ≠ 0)) (z1 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h2088 t)
    have v1 := Not.intro (fun t => h2070 t v0)
    have v2 := Not.intro (fun t => h2035 z1 t)
    have v3 := Not.intro (fun t => h1268 t v0 v2)
    have v4 := Not.intro (fun t => h2069 t)
    have v5 := Not.intro (fun t => h1203 t v4 v2)
    have v6 := Classical.byContradiction (fun t => h8 t)
    have v7 := Classical.byContradiction (fun t => h3 t)
    have v8 := Classical.byContradiction (fun t => h10 t)
    have v9 := Classical.byContradiction (fun t => h1185 t v8 v2)
    have v10 := Not.intro (fun t => h5 t v9)
    have v11 := Classical.byContradiction (fun t => h0 v7 v10 t)
    have v12 := Not.intro (fun t => h6 v11 t)
    have v13 := Classical.byContradiction (fun t => h1189 v6 v12 t)
    have v14 := Not.intro (fun t => h1497 v3 v5 t v13)
    have v15 := Not.intro (fun t => h1533 t v1 v14)
    have v16 := Not.intro (fun t => h2011 t)
    have v17 := Not.intro (fun t => h1353 t v16 v2)
    have v18 := Classical.byContradiction (fun t => h165 t)
    have v19 := Classical.byContradiction (fun t => h1310 t v18 v2)
    have v20 := Classical.byContradiction (fun t => h1495 v3 v19 t)
    have v21 := Not.intro (fun t => h1527 v15 v17 v20 t)
    have v22 := Classical.byContradiction (fun t => h1953 t v21)
    have v23 := Not.intro (fun t => h195 t v22)
    have v24 := Classical.byContradiction (fun t => h228 t)
    have v25 := Not.intro (fun t => h243 t v24)
    have v26 := Classical.byContradiction (fun t => h22 t)
    have v27 := Not.intro (fun t => h43 t v26)
    have v28 := Classical.byContradiction (fun t => h46 t)
    have v29 := Classical.byContradiction (fun t => h446 v27 v28 t)
    have v30 := Not.intro (fun t => h1097 v23 v25 t v29)
    have v31 := Not.intro (fun t => h1642 v0 v4 t v13)
    have v32 := Not.intro (fun t => h2082 t z0 v31 v14 v30)
    have v33 := Classical.byContradiction (fun t => h1640 v0 v18 t)
    have v34 := Classical.byContradiction (fun t => h1682 t v32 v33 z1)
    have v35 := Not.intro (fun t => h362 t v34)
    have v36 := Classical.byContradiction (fun t => h363 t)
    have v37 := Classical.byContradiction (fun t => h360 t v35 v36)
    have v38 := Not.intro (fun t => h361 v37 t)
    have v39 := Not.intro (fun t => h1463 t v32 v2)
    have v40 := Classical.byContradiction (fun t => h1557 t v39 v20 z1)
    have v41 := Not.intro (fun t => h2063 v40 t)
    have v42 := Not.intro (fun t => h356 t v40)
    have v43 := Classical.byContradiction (fun t => h2076 v32 t v20 z1 v33)
    have v44 := Classical.byContradiction (fun t => h354 t v42 v43)
    exact h2087 v30 z0 v38 v41 z1 v44
  have h2090 (z0 : ¬ lit B y Q [F 2, T 2, F 0] 1) (z1 : lit A x P [F 2, F 2, D] 2) (z2 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h2088 t)
    have v1 := Not.intro (fun t => h2033 z0 z2 t)
    have v2 := Not.intro (fun t => h1268 t v0 v1)
    have v3 := Classical.byContradiction (fun t => h165 t)
    have v4 := Classical.byContradiction (fun t => h1310 t v3 v1)
    have v5 := Classical.byContradiction (fun t => h1495 v2 v4 t)
    have v6 := Classical.byContradiction (fun t => h1557 t z0 v5 z2)
    have v7 := Not.intro (fun t => h356 t v6)
    have v8 := Classical.byContradiction (fun t => h354 t v7 z1)
    have v9 := Not.intro (fun t => h1465 z0 t v1)
    have v10 := Classical.byContradiction (fun t => h1640 v0 v3 t)
    have v11 := Classical.byContradiction (fun t => h1682 t v9 v10 z2)
    have v12 := Not.intro (fun t => h362 t v11)
    have v13 := Classical.byContradiction (fun t => h363 t)
    have v14 := Classical.byContradiction (fun t => h360 t v12 v13)
    have v15 := Not.intro (fun t => h361 v14 t)
    have v16 := Not.intro (fun t => h2089 t z2)
    have v17 := Classical.byContradiction (fun t => h1129 v8 t v16)
    have v18 := Not.intro (fun t => h387 v17 t)
    have v19 := Not.intro (fun t => h2063 v6 t)
    have v20 := Not.intro (fun t => h1460 v18 t v19)
    have v21 := Not.intro (fun t => h1677 v15 v20 t z2)
    have v22 := Classical.byContradiction (fun t => h1960 t v21)
    have v23 := Not.intro (fun t => h102 t v22)
    have v24 := Not.intro (fun t => h524 t v23 v16)
    have v25 := Not.intro (fun t => h2070 t v0)
    have v26 := Not.intro (fun t => h2069 t)
    have v27 := Not.intro (fun t => h1203 t v26 v1)
    have v28 := Classical.byContradiction (fun t => h8 t)
    have v29 := Classical.byContradiction (fun t => h3 t)
    have v30 := Classical.byContradiction (fun t => h10 t)
    have v31 := Classical.byContradiction (fun t => h1185 t v30 v1)
    have v32 := Not.intro (fun t => h5 t v31)
    have v33 := Classical.byContradiction (fun t => h0 v29 v32 t)
    have v34 := Not.intro (fun t => h6 v33 t)
    have v35 := Classical.byContradiction (fun t => h1189 v28 v34 t)
    have v36 := Not.intro (fun t => h1497 v2 v27 t v35)
    have v37 := Not.intro (fun t => h1533 t v25 v36)
    have v38 := Not.intro (fun t => h2011 t)
    have v39 := Not.intro (fun t => h1353 t v38 v1)
    have v40 := Not.intro (fun t => h1527 v37 v39 v5 t)
    have v41 := Classical.byContradiction (fun t => h1895 t v40)
    have v42 := Not.intro (fun t => h170 t v41)
    have v43 := Classical.byContradiction (fun t => h223 t)
    have v44 := Classical.byContradiction (fun t => h1651 t v43 v40)
    have v45 := Not.intro (fun t => h430 t v44)
    have v46 := Classical.byContradiction (fun t => h233 t)
    have v47 := Classical.byContradiction (fun t => h1656 t v46 v40)
    have v48 := Not.intro (fun t => h431 t v47)
    have v49 := Not.intro (fun t => h88 t v22)
    have v50 := Classical.byContradiction (fun t => h32 t)
    have v51 := Not.intro (fun t => h172 t v50)
    have v52 := Classical.byContradiction (fun t => h7 t)
    have v53 := Classical.byContradiction (fun t => h4 t)
    have v54 := Not.intro (fun t => h14 t v53)
    have v55 := Not.intro (fun t => h15 t v31)
    have v56 := Not.intro (fun t => h13 v54 v55 t)
    have v57 := Classical.byContradiction (fun t => h439 v52 v56 t)
    have v58 := Not.intro (fun t => h967 v49 v51 t v57)
    have v59 := Not.intro (fun t => h1010 v48 t v58)
    have v60 := Classical.byContradiction (fun t => h64 t)
    have v61 := Classical.byContradiction (fun t => h1230 t v60 v1)
    have v62 := Not.intro (fun t => h53 t v61)
    have v63 := Classical.byContradiction (fun t => h1951 t v40)
    have v64 := Not.intro (fun t => h190 t v63)
    have v65 := Classical.byContradiction (fun t => h221 t)
    have v66 := Not.intro (fun t => h226 t v65)
    have v67 := Classical.byContradiction (fun t => h22 t)
    have v68 := Not.intro (fun t => h43 t v67)
    have v69 := Classical.byContradiction (fun t => h46 t)
    have v70 := Classical.byContradiction (fun t => h446 v68 v69 t)
    have v71 := Not.intro (fun t => h1092 v64 v66 t v70)
    have v72 := Not.intro (fun t => h1875 t v71)
    have v73 := Not.intro (fun t => h77 t v61)
    have v74 := Not.intro (fun t => h76 v72 v73 t)
    have v75 := Classical.byContradiction (fun t => h16 t)
    have v76 := Classical.byContradiction (fun t => h435 v56 v75 t)
    have v77 := Classical.byContradiction (fun t => h80 t)
    have v78 := Classical.byContradiction (fun t => h506 v73 v77 t)
    have v79 := Classical.byContradiction (fun t => h512 v74 t v76 v78)
    have v80 := Not.intro (fun t => h82 v79 t)
    have v81 := Not.intro (fun t => h357 z1 t)
    have v82 := Classical.byContradiction (fun t => h364 t)
    have v83 := Classical.byContradiction (fun t => h1445 v81 v82 t)
    have v84 := Classical.byContradiction (fun t => h2086 t)
    have v85 := Classical.byContradiction (fun t => h1242 t v80 v83 v84)
    have v86 := Not.intro (fun t => h54 t v85)
    have v87 := Not.intro (fun t => h50 t v62 v86)
    have v88 := Classical.byContradiction (fun t => h445 v68 v69 t)
    have v89 := Classical.byContradiction (fun t => h63 t)
    have v90 := Classical.byContradiction (fun t => h511 v62 v89 t)
    have v91 := Classical.byContradiction (fun t => h487 v87 t v88 v90)
    have v92 := Classical.byContradiction (fun t => h963 v91 v51 t)
    have v93 := Not.intro (fun t => h1002 v45 v59 v92 t)
    have v94 := Not.intro (fun t => h611 v42 t v93)
    have v95 := Not.intro (fun t => h1072 v24 v94 t v57)
    have v96 := Classical.byContradiction (fun t => h1133 v8 t v95)
    have v97 := Classical.byContradiction (fun t => h964 v91 v51 t)
    have v98 := Not.intro (fun t => h1062 v72 v94 t v97)
    have v99 := Classical.byContradiction (fun t => h1120 t v96 v98)
    have v100 := Not.intro (fun t => h341 v99 t)
    have v101 := Classical.byContradiction (fun t => h1138 v17 t v95)
    have v102 := Classical.byContradiction (fun t => h1125 t v101 v98)
    have v103 := Not.intro (fun t => h379 v102 t)
    have v104 := Classical.byContradiction (fun t => h482 v72 t v88 v78)
    have v105 := Not.intro (fun t => h79 v104 t)
    have v106 := Not.intro (fun t => h1218 t v105 v19)
    have v107 := Classical.byContradiction (fun t => h123 t)
    have v108 := Classical.byContradiction (fun t => h1485 v106 v107 t)
    exact h1552 v100 v103 v108 z2
  have h2091 (z0 : lit B y Q [F 2, T 2, F 0] 1) (z1 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h388 t z0)
    have v1 := Not.intro (fun t => h2035 z1 t)
    have v2 := Classical.byContradiction (fun t => h1463 z0 t v1)
    have v3 := Not.intro (fun t => h394 t v2)
    have v4 := Classical.byContradiction (fun t => h64 t)
    have v5 := Classical.byContradiction (fun t => h1230 t v4 v1)
    have v6 := Not.intro (fun t => h77 t v5)
    have v7 := Classical.byContradiction (fun t => h80 t)
    have v8 := Classical.byContradiction (fun t => h505 v6 v7 t)
    have v9 := Not.intro (fun t => h757 v0 v3 v8 t)
    have v10 := Classical.byContradiction (fun t => h1998 v9 v0 t)
    have v11 := Not.intro (fun t => h2089 t z1)
    have v12 := Classical.byContradiction (fun t => h1131 t v10 v11)
    have v13 := Not.intro (fun t => h355 v12 t)
    have v14 := Not.intro (fun t => h2064 v2 t)
    have v15 := Not.intro (fun t => h1425 v13 t v14)
    have v16 := Classical.byContradiction (fun t => h395 t)
    have v17 := Classical.byContradiction (fun t => h392 t v3 v16)
    have v18 := Not.intro (fun t => h393 v17 t)
    have v19 := Not.intro (fun t => h1677 v15 v18 t z1)
    have v20 := Classical.byContradiction (fun t => h1960 t v19)
    have v21 := Not.intro (fun t => h102 t v20)
    have v22 := Not.intro (fun t => h524 t v21 v11)
    have v23 := Not.intro (fun t => h2088 t)
    have v24 := Not.intro (fun t => h2070 t v23)
    have v25 := Not.intro (fun t => h1268 t v23 v1)
    have v26 := Not.intro (fun t => h2069 t)
    have v27 := Not.intro (fun t => h1203 t v26 v1)
    have v28 := Classical.byContradiction (fun t => h8 t)
    have v29 := Classical.byContradiction (fun t => h3 t)
    have v30 := Classical.byContradiction (fun t => h10 t)
    have v31 := Classical.byContradiction (fun t => h1185 t v30 v1)
    have v32 := Not.intro (fun t => h5 t v31)
    have v33 := Classical.byContradiction (fun t => h0 v29 v32 t)
    have v34 := Not.intro (fun t => h6 v33 t)
    have v35 := Classical.byContradiction (fun t => h1189 v28 v34 t)
    have v36 := Not.intro (fun t => h1497 v25 v27 t v35)
    have v37 := Not.intro (fun t => h1533 t v24 v36)
    have v38 := Not.intro (fun t => h2011 t)
    have v39 := Not.intro (fun t => h1353 t v38 v1)
    have v40 := Classical.byContradiction (fun t => h165 t)
    have v41 := Classical.byContradiction (fun t => h1310 t v40 v1)
    have v42 := Classical.byContradiction (fun t => h1495 v25 v41 t)
    have v43 := Not.intro (fun t => h1527 v37 v39 v42 t)
    have v44 := Classical.byContradiction (fun t => h1895 t v43)
    have v45 := Not.intro (fun t => h170 t v44)
    have v46 := Classical.byContradiction (fun t => h223 t)
    have v47 := Classical.byContradiction (fun t => h1651 t v46 v43)
    have v48 := Not.intro (fun t => h430 t v47)
    have v49 := Classical.byContradiction (fun t => h233 t)
    have v50 := Classical.byContradiction (fun t => h1656 t v49 v43)
    have v51 := Not.intro (fun t => h431 t v50)
    have v52 := Not.intro (fun t => h88 t v20)
    have v53 := Classical.byContradiction (fun t => h32 t)
    have v54 := Not.intro (fun t => h172 t v53)
    have v55 := Classical.byContradiction (fun t => h7 t)
    have v56 := Classical.byContradiction (fun t => h4 t)
    have v57 := Not.intro (fun t => h14 t v56)
    have v58 := Not.intro (fun t => h15 t v31)
    have v59 := Not.intro (fun t => h13 v57 v58 t)
    have v60 := Classical.byContradiction (fun t => h439 v55 v59 t)
    have v61 := Not.intro (fun t => h967 v52 v54 t v60)
    have v62 := Not.intro (fun t => h1010 v51 t v61)
    have v63 := Not.intro (fun t => h53 t v5)
    have v64 := Classical.byContradiction (fun t => h1951 t v43)
    have v65 := Not.intro (fun t => h190 t v64)
    have v66 := Classical.byContradiction (fun t => h221 t)
    have v67 := Not.intro (fun t => h226 t v66)
    have v68 := Classical.byContradiction (fun t => h22 t)
    have v69 := Not.intro (fun t => h43 t v68)
    have v70 := Classical.byContradiction (fun t => h46 t)
    have v71 := Classical.byContradiction (fun t => h446 v69 v70 t)
    have v72 := Not.intro (fun t => h1092 v65 v67 t v71)
    have v73 := Not.intro (fun t => h1875 t v72)
    have v74 := Not.intro (fun t => h76 v73 v6 t)
    have v75 := Classical.byContradiction (fun t => h16 t)
    have v76 := Classical.byContradiction (fun t => h435 v59 v75 t)
    have v77 := Classical.byContradiction (fun t => h506 v6 v7 t)
    have v78 := Classical.byContradiction (fun t => h512 v74 t v76 v77)
    have v79 := Not.intro (fun t => h82 v78 t)
    have v80 := Classical.byContradiction (fun t => h135 t)
    have v81 := Not.intro (fun t => h137 t v41)
    have v82 := Classical.byContradiction (fun t => h132 v80 v81 t)
    have v83 := Not.intro (fun t => h138 v82 t)
    have v84 := Classical.byContradiction (fun t => h155 t)
    have v85 := Classical.byContradiction (fun t => h1325 v83 v84 t)
    have v86 := Classical.byContradiction (fun t => h2086 t)
    have v87 := Classical.byContradiction (fun t => h1242 t v79 v85 v86)
    have v88 := Not.intro (fun t => h54 t v87)
    have v89 := Not.intro (fun t => h50 t v63 v88)
    have v90 := Classical.byContradiction (fun t => h445 v69 v70 t)
    have v91 := Classical.byContradiction (fun t => h63 t)
    have v92 := Classical.byContradiction (fun t => h511 v63 v91 t)
    have v93 := Classical.byContradiction (fun t => h487 v89 t v90 v92)
    have v94 := Classical.byContradiction (fun t => h963 v93 v54 t)
    have v95 := Not.intro (fun t => h1002 v48 v62 v94 t)
    have v96 := Not.intro (fun t => h611 v45 t v95)
    have v97 := Not.intro (fun t => h1072 v22 v96 t v60)
    have v98 := Classical.byContradiction (fun t => h1133 v12 t v97)
    have v99 := Classical.byContradiction (fun t => h964 v93 v54 t)
    have v100 := Not.intro (fun t => h1062 v73 v96 t v99)
    have v101 := Classical.byContradiction (fun t => h1120 t v98 v100)
    have v102 := Not.intro (fun t => h341 v101 t)
    have v103 := Classical.byContradiction (fun t => h1138 v10 t v97)
    have v104 := Classical.byContradiction (fun t => h1125 t v103 v100)
    have v105 := Not.intro (fun t => h379 v104 t)
    have v106 := Classical.byContradiction (fun t => h482 v73 t v90 v77)
    have v107 := Not.intro (fun t => h79 v106 t)
    have v108 := Not.intro (fun t => h1218 t v107 v14)
    have v109 := Classical.byContradiction (fun t => h123 t)
    have v110 := Classical.byContradiction (fun t => h1485 v108 v109 t)
    exact h1552 v102 v105 v110 z1
  have h2092 (z0 : (dot sb.V0 (run B y [F 2]) ≠ 0)) : False := by
    have v0 := Not.intro (fun t => h2091 t z0)
    have v1 := Not.intro (fun t => h2035 z0 t)
    have v2 := Not.intro (fun t => h1465 v0 t v1)
    have v3 := Not.intro (fun t => h2088 t)
    have v4 := Not.intro (fun t => h1268 t v3 v1)
    have v5 := Classical.byContradiction (fun t => h165 t)
    have v6 := Classical.byContradiction (fun t => h1310 t v5 v1)
    have v7 := Classical.byContradiction (fun t => h1495 v4 v6 t)
    have v8 := Classical.byContradiction (fun t => h1640 v3 v5 t)
    have v9 := Classical.byContradiction (fun t => h2076 v2 t v7 z0 v8)
    exact h2090 v0 v9 z0
  -- Empty clause
  have v0 := Classical.byContradiction (fun t => h346 t)
  have v1 := Not.intro (fun t => h2088 t)
  have v2 := Not.intro (fun t => h2070 t v1)
  have v3 := Not.intro (fun t => h2060 t)
  have v4 := Not.intro (fun t => h1268 t v1 v3)
  have v5 := Not.intro (fun t => h2069 t)
  have v6 := Not.intro (fun t => h1203 t v5 v3)
  have v7 := Classical.byContradiction (fun t => h8 t)
  have v8 := Classical.byContradiction (fun t => h3 t)
  have v9 := Classical.byContradiction (fun t => h10 t)
  have v10 := Classical.byContradiction (fun t => h1185 t v9 v3)
  have v11 := Not.intro (fun t => h5 t v10)
  have v12 := Classical.byContradiction (fun t => h0 v8 v11 t)
  have v13 := Not.intro (fun t => h6 v12 t)
  have v14 := Classical.byContradiction (fun t => h1189 v7 v13 t)
  have v15 := Not.intro (fun t => h1497 v4 v6 t v14)
  have v16 := Not.intro (fun t => h1533 t v2 v15)
  have v17 := Not.intro (fun t => h2011 t)
  have v18 := Not.intro (fun t => h1353 t v17 v3)
  have v19 := Classical.byContradiction (fun t => h165 t)
  have v20 := Classical.byContradiction (fun t => h1310 t v19 v3)
  have v21 := Classical.byContradiction (fun t => h1495 v4 v20 t)
  have v22 := Not.intro (fun t => h1527 v16 v18 v21 t)
  have v23 := Classical.byContradiction (fun t => h1897 t v22)
  have v24 := Not.intro (fun t => h27 t v23)
  have v25 := Classical.byContradiction (fun t => h178 t)
  have v26 := Not.intro (fun t => h120 t v25)
  have v27 := Not.intro (fun t => h2092 t)
  have v28 := Classical.byContradiction (fun t => h93 t)
  have v29 := Classical.byContradiction (fun t => h1286 t v28 v27)
  have v30 := Not.intro (fun t => h85 t v29)
  have v31 := Classical.byContradiction (fun t => h92 t)
  have v32 := Classical.byContradiction (fun t => h561 v30 v31 t)
  have v33 := Not.intro (fun t => h171 t v23)
  have v34 := Classical.byContradiction (fun t => h1953 t v22)
  have v35 := Not.intro (fun t => h195 t v34)
  have v36 := Classical.byContradiction (fun t => h228 t)
  have v37 := Not.intro (fun t => h243 t v36)
  have v38 := Classical.byContradiction (fun t => h22 t)
  have v39 := Not.intro (fun t => h43 t v38)
  have v40 := Classical.byContradiction (fun t => h46 t)
  have v41 := Classical.byContradiction (fun t => h446 v39 v40 t)
  have v42 := Not.intro (fun t => h1097 v35 v37 t v41)
  have v43 := Not.intro (fun t => h1878 t v42)
  have v44 := Classical.byContradiction (fun t => h239 t)
  have v45 := Classical.byContradiction (fun t => h1741 t v44 v22)
  have v46 := Not.intro (fun t => h194 t v45)
  have v47 := Classical.byContradiction (fun t => h238 t)
  have v48 := Classical.byContradiction (fun t => h1050 v46 v47 t)
  have v49 := Not.intro (fun t => h2074 v27 v32 v33 t v43 v48)
  have v50 := Not.intro (fun t => h568 t v26 v49)
  have v51 := Classical.byContradiction (fun t => h1895 t v22)
  have v52 := Not.intro (fun t => h25 t v51)
  have v53 := Classical.byContradiction (fun t => h2086 t)
  have v54 := Classical.byContradiction (fun t => h1951 t v22)
  have v55 := Not.intro (fun t => h190 t v54)
  have v56 := Classical.byContradiction (fun t => h221 t)
  have v57 := Not.intro (fun t => h226 t v56)
  have v58 := Not.intro (fun t => h1092 v55 v57 t v41)
  have v59 := Not.intro (fun t => h1875 t v58)
  have v60 := Not.intro (fun t => h170 t v51)
  have v61 := Classical.byContradiction (fun t => h445 v39 v40 t)
  have v62 := Classical.byContradiction (fun t => h522 v43 t v61 v32)
  have v63 := Not.intro (fun t => h102 v62 t)
  have v64 := Not.intro (fun t => h1259 t v63 v27)
  have v65 := Classical.byContradiction (fun t => h136 t)
  have v66 := Classical.byContradiction (fun t => h1490 v64 v65 t)
  have v67 := Classical.byContradiction (fun t => h2066 v53 v43 t v59 v60 v62 v66)
  have v68 := Classical.byContradiction (fun t => h135 t)
  have v69 := Not.intro (fun t => h137 t v20)
  have v70 := Classical.byContradiction (fun t => h132 v68 v69 t)
  have v71 := Not.intro (fun t => h138 v70 t)
  have v72 := Classical.byContradiction (fun t => h155 t)
  have v73 := Classical.byContradiction (fun t => h1325 v71 v72 t)
  have v74 := Classical.byContradiction (fun t => h2046 t v73)
  have v75 := Classical.byContradiction (fun t => h562 t v26 v67 v74)
  have v76 := Classical.byContradiction (fun t => h871 v52 v75 t)
  have v77 := Not.intro (fun t => h922 v24 v50 t v76)
  have v78 := Not.intro (fun t => h2084 t v77 v27)
  have v79 := Classical.byContradiction (fun t => h91 t)
  have v80 := Classical.byContradiction (fun t => h1281 t v79 v27)
  have v81 := Not.intro (fun t => h98 t v80)
  have v82 := Not.intro (fun t => h95 v43 t v81)
  have v83 := Not.intro (fun t => h161 t v65)
  have v84 := Not.intro (fun t => h588 t v83 v49)
  have v85 := Classical.byContradiction (fun t => h150 t)
  have v86 := Classical.byContradiction (fun t => h147 v84 t v85)
  have v87 := Not.intro (fun t => h162 t v20)
  have v88 := Classical.byContradiction (fun t => h598 v86 v87 t)
  have v89 := Classical.byContradiction (fun t => h349 t)
  have v90 := Classical.byContradiction (fun t => h375 t)
  have v91 := Classical.byContradiction (fun t => h1731 t v90 v27)
  have v92 := Not.intro (fun t => h400 t v91)
  have v93 := Classical.byContradiction (fun t => h1044 v89 v92 t)
  have v94 := Classical.byContradiction (fun t => h547 t v82 v88 v93)
  have v95 := Not.intro (fun t => h87 v94 t)
  have v96 := Not.intro (fun t => h149 v86 t)
  have v97 := Classical.byContradiction (fun t => h1320 v96 v20 t)
  have v98 := Not.intro (fun t => h1272 v95 v4 v97 t)
  have v99 := Not.intro (fun t => h1619 t v78 v98)
  have v100 := Not.intro (fun t => h1642 v1 v5 t v14)
  have v101 := Not.intro (fun t => h2082 t v32 v100 v15 v42)
  have v102 := Not.intro (fun t => h1463 t v101 v3)
  have v103 := Not.intro (fun t => h1559 t v102 v27)
  have v104 := Not.intro (fun t => h1437 v99 v103 v97 t)
  have v105 := Classical.byContradiction (fun t => h1449 v0 t v104)
  have v106 := Not.intro (fun t => h343 t v105)
  have v107 := Classical.byContradiction (fun t => h1569 v105 t v27)
  have v108 := Not.intro (fun t => h381 t v107)
  have v109 := Not.intro (fun t => h84 t v80)
  have v110 := Classical.byContradiction (fun t => h830 v109 v70 t)
  exact h852 v106 v108 v110 v32

end Layout660

open Layout660 in
theorem OG.Se983092b088d1bb2c3bba1b4e3f5f137 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD 62 0
let d := fun c : Fin 3 => (z / 10^c.val) % 10
let tab := fun (l : List ℕ) (c : Fin 3) => l.getD (d c) 0
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let dep := fun P : M => ∃ e : V, e ≠ 0 ∧ ∀ i : I, (∑ c : I, e c * P c i) = 0
let out := fun (P : M) (x : V) (c : I) => ∑ i, P c i * x i
¬ ∃ (A B : L → M) (x y : V) (P Q : M),
  (dep P ∨ dep Q) ∧
  fit A (tab [2,2,2,1,1,1,1,0,0,0]) (tab [2,1,0,1,1,0,0,0,0,0]) ∧
  fit B (tab [0,0,0,1,1,1,1,2,2,2]) (tab [0,0,0,1,0,1,0,2,1,0]) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  intro input vec mat letters layout digit table fits reading dependent output
  rintro ⟨A,B,x,y,P,Q,d,a,b,t⟩
  have al : fit A left pre := by
    have r : (fun c : Fin 3 => ([2,2,2,1,1,1,1,0,0,0] : List ℕ).getD ((660 / 10^c.val)%10) 0) = left := by
      funext i; fin_cases i <;> rfl
    have p : (fun c : Fin 3 => ([2,1,0,1,1,0,0,0,0,0] : List ℕ).getD ((660 / 10^c.val)%10) 0) = pre := by
      funext i; fin_cases i <;> rfl
    rw [← r,← p]
    exact a
  have br : fit B right noneBefore := by
    have r : (fun c : Fin 3 => ([0,0,0,1,1,1,1,2,2,2] : List ℕ).getD ((660 / 10^c.val)%10) 0) = right := by
      funext i; fin_cases i <;> rfl
    have p : (fun c : Fin 3 => ([0,0,0,1,0,1,0,2,1,0] : List ℕ).getD ((660 / 10^c.val)%10) 0) = noneBefore := by
      funext i; fin_cases i <;> rfl
    rw [← r,← p]
    exact b
  obtain ⟨v,dv,da⟩ := switched A left pre al
  obtain ⟨w,dw,db⟩ := switched B right noneBefore br
  rcases d with d|d
  · obtain ⟨R,n,k⟩ := normalize A B x y P Q t d
    have ban (i j : I) (ne : i ≠ j) (eq : R i = R j) : False :=
      exclude B A y x Q R (exchange A B x y R Q k) i j ne eq w dw (db i rfl) (db j rfl) v dv
    rcases n with n|n|n|n
    · exact ban 1 0 (by decide) n
    · exact ban 1 2 (by decide) n
    · exact ban 0 2 (by decide) n
    · exact p_side A B x y R Q al br k n
  · obtain ⟨R,n,k⟩ := normalize B A y x Q P (exchange A B x y P Q t) d
    have ok := exchange B A y x R P k
    rcases n with n|n|n|n
    · exact initial A B x y P R ok 1 (by decide) n.symm br v dv
    · exact exclude A B x y P R ok 1 2 (by decide) n v dv (da 1 rfl) (da 2 rfl) w dw
    · exact initial A B x y P R ok 2 (by decide) n br v dv
    · exact q_side A B x y P R al br ok n
