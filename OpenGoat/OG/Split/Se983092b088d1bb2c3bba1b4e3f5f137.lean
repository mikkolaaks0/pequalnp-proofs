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


end Layout660

open Layout660 in
theorem OG.Split.Se983092b088d1bb2c3bba1b4e3f5f137 :
    (let I := Fin 3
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
let out := fun (P : M) (x : V) (c : I) => ∑ i, P c i * x i
¬ ∃ (A B : L → M) (x y : V) (P Q : M),
  P 1 = P 0 + P 2 ∧
  fit A ![2,1,1] ![2,0,0] ∧
  fit B ![0,1,1] (fun _ => 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    (let I := Fin 3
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
let out := fun (P : M) (x : V) (c : I) => ∑ i, P c i * x i
¬ ∃ (A B : L → M) (x y : V) (P Q : M),
  Q 1 = Q 0 + Q 2 ∧
  fit A ![2,1,1] ![2,0,0] ∧
  fit B ![0,1,1] (fun _ => 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    (let I := Fin 3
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
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro ca cb input vec mat letters layout digit table fits reading dependent output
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
    · exact ca ⟨A,B,x,y,R,Q,n,al,br,k⟩
  · obtain ⟨R,n,k⟩ := normalize B A y x Q P (exchange A B x y P Q t) d
    have ok := exchange B A y x R P k
    rcases n with n|n|n|n
    · exact initial A B x y P R ok 1 (by decide) n.symm br v dv
    · exact exclude A B x y P R ok 1 2 (by decide) n v dv (da 1 rfl) (da 2 rfl) w dw
    · exact initial A B x y P R ok 2 (by decide) n br v dv
    · exact cb ⟨A,B,x,y,P,R,n,al,br,ok⟩
