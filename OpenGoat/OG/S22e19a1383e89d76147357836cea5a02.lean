import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pi.Basic

namespace Layout962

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
private def left : I → ℕ := ![2,1,0]
private def right : I → ℕ := ![0,1,2]
private def noneBefore : I → ℕ := fun _ => 0
private def test (A B : L → M) (x y : V) (P Q : M) : Prop :=
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)

private def boundary (A B : L → M) (x y : V) (P Q : M) : Prop :=
  ∀ s t : List L, (∀ e ∈ s ++ t, e.2 = true ∧ e.1 ≠ none) →
    let w := s ++ (none,false) :: t
    out P (run A x w) 0 = 0 ∧ out P (run A x w) 2 ≠ 0 ∧
    out Q (run B y w) 0 ≠ 0 ∧ out Q (run B y w) 1 = 0 ∧ out Q (run B y w) 2 = 0

private def normal (P : M) := P 1 = P 0 ∨ P 1 = P 2 ∨ P 1 = P 0 + P 2
private def swap : I → I := ![2,1,0]
private def flipLetter (e : L) : L := (e.1.map swap, e.2)
private def flipScan (A : L → M) (e : L) := A (flipLetter e)
private def flipRows (P : M) (c : I) := P (swap c)

private theorem flip_swap (i : I) : swap (swap i) = i := by
  fin_cases i <;> rfl

private theorem flip_fit (A : L → M) (r : I → ℕ) (h : fit A r noneBefore) :
    fit (flipScan A) (fun c => r (swap c)) noneBefore := by
  obtain ⟨u,v,b,f⟩ := h
  exact ⟨u,v,b,fun c => f (swap c)⟩

private theorem flip_dep (P : M) (h : dep P) : dep (flipRows P) := by
  obtain ⟨e,ne,reln⟩ := h
  refine ⟨fun i => e (swap i), ?_, ?_⟩
  · intro hn
    apply ne
    funext i
    have := congrFun hn (swap i)
    simpa [flip_swap] using this
  · intro i
    change (∑ c : Fin 3, e (swap c) * P (swap c) i) = 0
    have r := reln i
    simp only [Fin.sum_univ_three] at r ⊢
    change e 2 * P 2 i + e 1 * P 1 i + e 0 * P 0 i = 0
    rw [add_comm, add_comm (e 2 * P 2 i), ← add_assoc]
    exact r

private theorem flip_run (A : L → M) (x : V) (w : List L) :
    run (flipScan A) x w = run A x (w.map flipLetter) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (fun i => ∑ j, A (flipLetter a) i j * x j)

private theorem flip_count (w : List L) :
    ((w.map flipLetter).filter fun e => e.1.isNone).length =
      (w.filter fun e => e.1.isNone).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨_ | a, b⟩ <;> simp [flipLetter, ih]

private theorem flip_test (A B : L → M) (x y : V) (P Q : M) (h : test A B x y P Q) :
    test (flipScan B) (flipScan A) y x (flipRows Q) (flipRows P) := by
  intro w hw c
  rw [flip_run, flip_run, mul_comm]
  change out P (run A x (w.map flipLetter)) (swap c) *
    out Q (run B y (w.map flipLetter)) (swap c) ≠ 0 ↔ _
  rw [h _ (by rwa [flip_count])]
  constructor
  · intro ok e he
    have r := ok (flipLetter e) (List.mem_map_of_mem he)
    rcases r with r|r
    · exact .inl r
    · right
      have m := congrArg (Option.map swap) r
      change Option.map swap (Option.map swap e.1) = some (swap (swap c)) at m
      cases h' : e.1 <;> simpa only [h', Option.map, flip_swap] using m
  · intro ok e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    rcases ok d hd with hd'|hd'
    · exact .inl hd'
    · exact .inr (by simp [flipLetter,hd'])


private theorem eq_blank {A : L → M} {r : I → ℕ} (f : fit A r noneBefore)
    (c : I) (h : r c = 0) : A (some c,false) = A (none,false) := by
  obtain ⟨_,_,_,all⟩ := f
  obtain ⟨a,b,k,hb⟩ := all c
  funext i j
  simpa [h] using (hb i j).1

private theorem empty_filter (s : List L) (hs : ∀ e ∈ s, e.1 ≠ none) :
    (s.filter fun e => e.1.isNone) = [] := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have h := hs a (by simp)
    have ht := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    cases e : a.1 with
    | none => exact (h e).elim
    | some i => simp [e,ht]

private theorem out_add (P : M) (z : V) (h : P 1 = P 0 + P 2) :
    out P z 1 = out P z 0 + out P z 2 := by
  simp only [out, h, Pi.add_apply, add_mul, Finset.sum_add_distrib]

-- Inserting a blank into an arbitrary context of retained true flags
-- annihilates the zeroth left row and the second right row.
private theorem ends (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (s t : List L)
    (clean : ∀ e ∈ s ++ t, e.2 = true ∧ e.1 ≠ none) :
    let w := s ++ (none,false) :: t
    out P (run A x w) 0 = 0 ∧ out P (run A x w) 2 ≠ 0 ∧
    out Q (run B y w) 0 ≠ 0 ∧ out Q (run B y w) 2 = 0 ∧
    (out P (run A x (s ++ (some 0,false) :: t)) 1 ≠ 0 →
       out Q (run B y w) 1 = 0) ∧
    (out P (run A x w) 1 ≠ 0 → out Q (run B y w) 1 = 0) := by
  let W := fun c : Option I => s ++ (c,false) :: t
  have ae : run A x (W (some 2)) = run A x (W none) := by
    simp only [W, run, List.foldl_append, List.foldl_cons, eq_blank a 2 (by rfl)]
  have be : run B y (W (some 0)) = run B y (W none) := by
    simp only [W, run, List.foldl_append, List.foldl_cons, eq_blank b 0 (by rfl)]
  have hs := empty_filter s (fun e he => (clean e (List.mem_append_left _ he)).2)
  have ht := empty_filter t (fun e he => (clean e (List.mem_append_right _ he)).2)
  have valid (c : Option I) : ((W c).filter fun e => e.1.isNone).length ≤ 1 := by
    cases c <;> simp [W, List.filter_append, hs, ht]
  have hits (c : I) : out P (run A x (W (some c))) c ≠ 0 ∧
      out Q (run B y (W (some c))) c ≠ 0 := by
    rw [← mul_ne_zero_iff, ok _ (valid _)]
    intro e he
    rcases List.mem_append.mp he with es|es
    · exact .inl (clean e (List.mem_append_left _ es)).1
    rcases List.mem_cons.mp es with rfl|et
    · exact .inr rfl
    · exact .inl (clean e (List.mem_append_right _ et)).1
  have miss (d : Option I) (c : I) (h : d ≠ some c) :
      out P (run A x (W d)) c * out Q (run B y (W d)) c = 0 := by
    by_contra hn
    have e := (ok _ (valid d) c).mp hn (d,false) (by simp [W])
    exact h (e.resolve_left (by simp))
  have p := (hits 2).1
  have q := (hits 0).2
  rw [ae] at p
  rw [be] at q
  refine ⟨(mul_eq_zero.mp (miss none 0 (by decide))).resolve_right q, p, q,
    (mul_eq_zero.mp (miss none 2 (by decide))).resolve_left p, ?_,
    fun h => (mul_eq_zero.mp (miss none 1 (by decide))).resolve_left h⟩
  intro h
  have r := (mul_eq_zero.mp (miss (some 0) 1 (by decide))).resolve_left h
  rw [be] at r
  exact r

private theorem force_boundary (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (form : normal P) : boundary A B x y P Q := by
  intro s t clean
  obtain ⟨p0,p2,q0,q2,d0,db⟩ := ends A B x y P Q a b ok s t clean
  refine ⟨p0,p2,q0,?_,q2⟩
  rcases form with h|h|h
  · apply d0
    have true0 : ∀ e ∈ s ++ (some 0,false) :: t, e.2 = true ∨ e.1 = some 0 := by
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with hs|rfl|ht
      · exact .inl (clean e (List.mem_append_left _ hs)).1
      · exact .inr rfl
      · exact .inl (clean e (List.mem_append_right _ ht)).1
    have v := empty_filter (s ++ (some 0,false) :: t) (by
      intro e he
      simp only [List.mem_append,List.mem_cons] at he
      rcases he with hs|rfl|ht
      · exact (clean e (List.mem_append_left _ hs)).2
      · simp
      · exact (clean e (List.mem_append_right _ ht)).2)
    have hv := (mul_ne_zero_iff.mp ((ok _ (by rw [v]; decide) 0).mpr true0)).1
    simpa only [out, h] using hv
  · apply db
    simpa only [out, h] using p2
  · apply db
    rw [out_add P _ h,p0,zero_add]
    exact p2


-- The first and last left rows are independent. Evaluating a relation on
-- the blank and then on the empty input proves its middle coefficient is nonzero.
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
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (depP : dep P) :
    ∃ R : M, normal R ∧ test A B x y R Q := by
  obtain ⟨e,ne,eq⟩ := depP
  have live (c : I) : out P x c ≠ 0 :=
    (mul_ne_zero_iff.mp ((ok [] (by decide) c).mpr (by simp))).1
  have mid : e 1 ≠ 0 := by
    intro h
    obtain ⟨p0,p2,_⟩ := ends A B x y P Q a b ok [] [] (by simp)
    have r := relation P e (run A x [(none,false)]) eq
    change out P (run A x [(none,false)]) 0 = 0 at p0
    rw [h,p0,mul_zero,zero_mul,zero_add,zero_add] at r
    have e2 := (mul_eq_zero.mp r).resolve_right p2
    have r' := relation P e x eq
    rw [h,e2,zero_mul,zero_mul,add_zero,add_zero] at r'
    have e0 := (mul_eq_zero.mp r').resolve_right (live 0)
    apply ne
    funext c
    fin_cases c
    · exact e0
    · exact h
    · exact e2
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
  right; right
  funext i
  change e 1 * P 1 i = (if e 0 = 0 then 1 else -e 0) * P 0 i +
    (if e 2 = 0 then 1 else -e 2) * P 2 i
  rw [ite_eq_right h0, ite_eq_right h2,r]

private theorem oriented (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (d : dep P ∨ dep Q) :
    ∃ (A' B' : L → M) (x' y' : V) (R S : M),
    normal R ∧ fit A' left noneBefore ∧ fit B' right noneBefore ∧
    test A' B' x' y' R S ∧ boundary A' B' x' y' R S := by
  rcases d with d|d
  · obtain ⟨R,n,t⟩ := normalize A B x y P Q a b ok d
    exact ⟨A,B,x,y,R,Q,n,a,b,t,force_boundary A B x y R Q a b t n⟩
  · have e : (fun c => right (swap c)) = left := by funext i; fin_cases i <;> rfl
    have f : (fun c => left (swap c)) = right := by funext i; fin_cases i <;> rfl
    have a' := flip_fit B right b
    have b' := flip_fit A left a
    rw [e] at a'
    rw [f] at b'
    obtain ⟨R,n,t⟩ := normalize _ _ _ _ _ _ a' b' (flip_test A B x y P Q ok) (flip_dep Q d)
    exact ⟨_,_,_,_,R,flipRows P,n,a',b',t,force_boundary _ _ _ _ _ _ a' b' t n⟩



-- All flag changes have the same input functional, even though their
-- output vectors differ. This is the special feature of layout 962.
private theorem kicks (A : L → M) (r : I → ℕ) (f : fit A r noneBefore) (P : M) :
    ∃ Vtest : V → ℤ, ∀ letter : Option I, ∃ d : V, ∀ z : V, ∀ c : I,
    out P (run A z [(letter,true)]) c =
    out P (run A z [(letter,false)]) c + d c * Vtest z := by
  obtain ⟨u,v,base,rest⟩ := f
  refine ⟨fun z => ∑ j : I, v j * z j, ?_⟩
  intro l
  have delta : ∃ t : V, ∀ i j, A (l,true) i j = A (l,false) i j + t i * v j := by
    cases l with
    | none => exact ⟨u,base⟩
    | some k =>
      obtain ⟨a,b,h,ab⟩ := rest k
      refine ⟨fun i => u i + ∑ m : Fin 2, if noneBefore k ≤ m.val ∧ m.val < r k then
        h m * a m i else 0, fun i j => ?_⟩
      simpa [noneBefore] using (ab i j).2
  obtain ⟨t,ht⟩ := delta
  refine ⟨out P t, fun z c => ?_⟩
  have step (i : I) : run A z [(l,true)] i =
      run A z [(l,false)] i + t i * (∑ j : I, v j * z j) := by
    simp only [run,List.foldl_cons,List.foldl_nil,ht,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  simp only [out,step,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

private abbrev two : L := (some 2,false)
private abbrev skipTwo : L := (some 2,true)

-- If the left middle row accepts both a 2 and a 2 followed by a deleted 2,
-- then the right middle row must accept 22. In particular the left middle
-- row must vanish on 22. Only words of length at most two are used here.
private theorem double_two (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q)
    (first : out P (run A x [two]) 1 ≠ 0)
    (next : out P (run A x [two,skipTwo]) 1 ≠ 0) :
    out Q (run B y [two,two]) 1 ≠ 0 ∧ out P (run A x [two,two]) 1 = 0 := by
  obtain ⟨v,hv⟩ := kicks B right b Q
  obtain ⟨s,hs⟩ := hv none
  obtain ⟨t,ht⟩ := hv (some 2)
  let Y := run B y [two]
  have p := (mul_ne_zero_iff.mp ((ok [two,two] (by decide) 2).mpr (by simp [two]))).1
  have p' : out P (run A x [two,(none,false)]) 2 ≠ 0 := by
    simpa only [two,run,List.foldl_cons,List.foldl_nil,eq_blank a 2 rfl] using p
  have z : out Q (run B Y [(none,false)]) 2 = 0 := by
    by_contra hn
    have h := (ok [two,(none,false)] (by decide) 2).mp (mul_ne_zero p' hn)
    simpa using h (none,false) (by simp)
  have vn : v Y ≠ 0 := by
    have h := (mul_ne_zero_iff.mp ((ok [two,(none,true)] (by decide) 2).mpr (by simp [two]))).2
    change out Q (run B Y [(none,true)]) 2 ≠ 0 at h
    intro hy
    exact h (by rw [hs,z,hy,mul_zero,add_zero])
  have z1 : out Q (run B y [two]) 1 = 0 := by
    by_contra hn
    have h := (ok [two] (by decide) 1).mp (mul_ne_zero first hn)
    simpa [two] using h two (by simp)
  have tn : t 1 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp ((ok [skipTwo] (by decide) 1).mpr (by simp [skipTwo]))).2
    intro hz
    exact h (by rw [show skipTwo = (some 2,true) from rfl,ht,hz,zero_mul,add_zero]; exact z1)
  have z2 : out Q (run B Y [skipTwo]) 1 = 0 := by
    by_contra hn
    have h := (ok [two,skipTwo] (by decide) 1).mp (mul_ne_zero next hn)
    simpa [two] using h two (by simp)
  have live : out Q (run B y [two,two]) 1 ≠ 0 := by
    intro hz
    change out Q (run B Y [(some 2,false)]) 1 = 0 at hz
    change out Q (run B Y [(some 2,true)]) 1 = 0 at z2
    rw [ht, hz, zero_add] at z2
    exact mul_ne_zero tn vn z2
  refine ⟨live, ?_⟩
  by_contra hn
  have h := (ok [two,two] (by decide) 1).mp (mul_ne_zero hn live)
  simpa [two] using h two (by simp)

private theorem eliminate_right (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 2) : False := by
  have live (w : List L) (hw : (w.filter fun e => e.1.isNone).length ≤ 1)
      (clean : ∀ e ∈ w, e.2 = true ∨ e.1 = some 2) :
      out P (run A x w) 1 ≠ 0 := by
    simpa only [out,eq] using (mul_ne_zero_iff.mp ((ok w hw 2).mpr clean)).1
  have r := double_two A B x y P Q a b ok (live _ (by decide) (by simp [two]))
    (live _ (by decide) (by simp [two,skipTwo]))
  exact live [two,two] (by decide) (by simp [two]) r.2


-- The middle colour changes each scanner by one outer product.
private theorem middle_jump (A : L → M) (r : I → ℕ) (f : fit A r noneBefore)
    (hr : r 1 = 1) (P : M) :
    ∃ (s d : V), ∀ (z : V) (c : I),
      out P (run A z [(some 1,false)]) c =
        out P (run A z [(none,false)]) c + d c * (∑ j, s j * z j) := by
  obtain ⟨_,_,_,rest⟩ := f
  obtain ⟨a,b,_,ab⟩ := rest 1
  have delta (i j : I) : A (some 1,false) i j =
      A (none,false) i j + a 0 i * b 0 j := by
    simpa [Fin.sum_univ_two,hr] using (ab i j).1
  refine ⟨b 0, out P (a 0), fun z c => ?_⟩
  have step (i : I) : run A z [(some 1,false)] i =
      run A z [(none,false)] i + a 0 i * (∑ j : I, b 0 j * z j) := by
    simp only [run,List.foldl_cons,List.foldl_nil,delta,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  simp only [out,step,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

-- A zero survives every true flag. Equal first two rows would force the
-- right scanner to suppress both versions of a middle letter after a zero.
private theorem eliminate_left (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0) : False := by
  obtain ⟨s,d,da⟩ := middle_jump A left a rfl P
  obtain ⟨t,g,db⟩ := middle_jump B right b rfl Q
  obtain ⟨v,hv⟩ := kicks B right b Q
  obtain ⟨u,hu⟩ := hv none
  obtain ⟨k,hk⟩ := hv (some 1)
  have edge := force_boundary A B x y P Q a b ok (Or.inl eq)
  have base := edge [] [] (by simp)
  have pz : out P (run A x [(none,false)]) 0 = 0 := base.1
  have qz : out Q (run B y [(none,false)]) 1 = 0 := base.2.2.2.1
  have one := mul_ne_zero_iff.mp
    ((ok [(some 1,false)] (by decide) 1).mpr (by simp))
  have de : d 0 ≠ 0 := by
    have h : out P (run A x [(some 1,false)]) 0 ≠ 0 := by
      simpa only [out,eq] using one.1
    intro he
    exact h (by rw [da,pz,he,zero_mul,zero_add])
  have ge : g 1 ≠ 0 := by
    intro he
    exact one.2 (by rw [db,qz,he,zero_mul,zero_add])
  have ue : u 1 ≠ 0 := by
    have h := (mul_ne_zero_iff.mp
      ((ok [(none,true)] (by decide) 1).mpr (by simp))).2
    intro he
    exact h (by rw [hu,qz,he,zero_mul,zero_add])
  have vanish (w : List L) (mem : (some 0,false) ∈ w)
      (clean : ∀ e ∈ w, e.2 = true ∨ e.1 = some 0)
      (named : ∀ e ∈ w, e.1 ≠ none) :
      (∑ j, s j * run A x w j) = 0 ∧
      out P (run A (run A x w) [(none,false)]) 0 = 0 ∧
      out P (run A (run A x w) [(none,true)]) 0 ≠ 0 := by
    have valid (l : L) : ((w ++ [l]).filter fun e => e.1.isNone).length ≤ 1 := by
      rcases l with ⟨_ | i,f⟩ <;> simp [List.filter_append,empty_filter w named]
    have testAt (l : L) (c : I) :
        out P (run A (run A x w) [l]) c * out Q (run B (run B y w) [l]) c ≠ 0 ↔
          ∀ e ∈ w ++ [l], e.2 = true ∨ e.1 = some c := by
      simpa only [run,List.foldl_append] using ok (w ++ [l]) (valid l) c
    have pass (l : L) (hl : l.2 = true ∨ l.1 = some 0) :
        out P (run A (run A x w) [l]) 0 ≠ 0 ∧
        out Q (run B (run B y w) [l]) 0 ≠ 0 ∧
        out Q (run B (run B y w) [l]) 1 = 0 := by
      have h := mul_ne_zero_iff.mp ((testAt l 0).mpr (by
        intro e he
        rcases List.mem_append.mp he with hw|hs
        · exact clean e hw
        · rw [List.mem_singleton.mp hs]
          exact hl))
      refine ⟨h.1,h.2,?_⟩
      have h1 : out P (run A (run A x w) [l]) 1 ≠ 0 := by
        simpa only [out,eq] using h.1
      by_contra hn
      have bad := (testAt l 1).mp (mul_ne_zero h1 hn)
        (some 0,false) (List.mem_append_left _ mem)
      simp at bad
    have h0 := pass (some 0,false) (Or.inr rfl)
    have hT := pass (none,true) (Or.inl rfl)
    have hU := pass (some 1,true) (Or.inl rfl)
    have hD : out Q (run B (run B y w) [(none,false)]) 0 ≠ 0 ∧
        out Q (run B (run B y w) [(none,false)]) 1 = 0 := by
      simpa only [run,List.foldl_cons,List.foldl_nil,eq_blank b 0 rfl] using h0.2
    have vz : v (run B y w) = 0 := by
      have e := hT.2.2
      rw [hu,hD.2,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left ue
    have tz : (∑ j, t j * run B y w j) = 0 := by
      have e := hU.2.2
      rw [hk,vz,mul_zero,add_zero,db,hD.2,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left ge
    have hit : out Q (run B (run B y w) [(some 1,false)]) 0 ≠ 0 := by
      rw [db,tz,mul_zero,add_zero]
      exact hD.1
    have miss (l : Option I) (bad : l ≠ some 0)
        (live : out Q (run B (run B y w) [(l,false)]) 0 ≠ 0) :
        out P (run A (run A x w) [(l,false)]) 0 = 0 := by
      by_contra hn
      have e := (testAt (l,false) 0).mp (mul_ne_zero hn live) (l,false) (by simp)
      exact bad (e.resolve_left (by simp))
    have zero := miss none (by decide) hD.1
    have middle := miss (some 1) (by decide) hit
    rw [da,zero,zero_add] at middle
    exact ⟨(mul_eq_zero.mp middle).resolve_left de,zero,hT.1⟩
  let R : M := fun i => if i = 0 then P 0 else s
  obtain ⟨vA,hA⟩ := kicks A left a R
  obtain ⟨uA,hD⟩ := hA none
  obtain ⟨bA,hF⟩ := hA (some 0)
  let X := run A x [(some 0,false)]
  have z := vanish [(some 0,false)] (by simp) (by simp) (by simp)
  have nz : vA X ≠ 0 := by
    intro hn
    have e := hD X 0
    rw [hn,mul_zero,add_zero] at e
    change out P (run A X [(none,true)]) 0 = out P (run A X [(none,false)]) 0 at e
    exact z.2.2 (e.trans z.2.1)
  have bf : bA 1 = 0 := by
    have e := hF X 1
    have l : out R (run A X [(some 0,true)]) 1 = 0 :=
      (vanish [(some 0,false),(some 0,true)] (by simp) (by simp) (by simp)).1
    have r : out R (run A X [(some 0,false)]) 1 = 0 :=
      (vanish [(some 0,false),(some 0,false)] (by simp) (by simp) (by simp)).1
    rw [l,r,zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_right nz
  let Y := run A x [(some 0,true)]
  have sy : (∑ j, s j * Y j) = 0 := by
    have e := hF x 1
    rw [bf,zero_mul,add_zero] at e
    exact e.trans z.1
  have h := (mul_ne_zero_iff.mp
    ((ok [(some 0,true),(some 1,false)] (by decide) 1).mpr (by simp))).1
  have h0 : out P (run A Y [(some 1,false)]) 0 ≠ 0 := by
    simpa only [out,eq,run,List.foldl_cons,List.foldl_nil,Y] using h
  have endz : out P (run A Y [(none,false)]) 0 = 0 :=
    (edge [(some 0,true)] [] (by simp)).1
  exact h0 (by rw [da,endz,sy,mul_zero,zero_add])

private theorem mixed_two (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2) :
    out Q (run B y [two]) 1 = 0 ∧ out Q (run B y [two,two]) 1 ≠ 0 ∧
    out P (run A x [two,two]) 1 = 0 ∧ out Q (run B y [two,two]) 0 = 0 := by
  have edges := force_boundary A B x y P Q a b ok (.inr (.inr eq))
  have p := edges [] [] (by simp)
  have p' := edges [] [skipTwo] (by simp [skipTwo])
  simp only [List.nil_append] at p p'
  have e : run A x [two] = run A x [(none,false)] := by
    simp only [run,two,List.foldl_cons,List.foldl_nil,eq_blank a 2 rfl]
  have e' : run A x [two,skipTwo] = run A x [(none,false),skipTwo] := by
    simp only [run,two,List.foldl_cons,List.foldl_nil,eq_blank a 2 rfl]
  have first : out P (run A x [two]) 1 ≠ 0 := by
    rw [e,out_add _ _ eq,p.1,zero_add]
    exact p.2.1
  have nxt : out P (run A x [two,skipTwo]) 1 ≠ 0 := by
    rw [e',out_add _ _ eq,p'.1,zero_add]
    exact p'.2.1
  have res := double_two A B x y P Q a b ok first nxt
  refine ⟨?_,res.1,res.2,?_⟩
  · by_contra hn
    have h := (ok [two] (by decide) 1).mp (mul_ne_zero first hn)
    simpa [two] using h two (by simp)
  · have ac := (mul_ne_zero_iff.mp ((ok [two,two] (by decide) 2).mpr (by simp [two]))).1
    have good : out P (run A x [two,two]) 0 ≠ 0 := by
      intro hz
      have hh := res.2
      rw [out_add _ _ eq,hz,zero_add] at hh
      exact ac hh
    by_contra hn
    have h := (ok [two,two] (by decide) 0).mp (mul_ne_zero good hn)
    simpa [two] using h two (by simp)



private def pairing (f x : V) : ℤ := ∑ i, f i * x i

private def vol (x y z : V) : ℤ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  y 0 * (x 1 * z 2 - x 2 * z 1) +
  z 0 * (x 1 * y 2 - x 2 * y 1)

private theorem cramer (f x y z w : V) :
    vol x y z * pairing f w =
      vol w y z * pairing f x + vol x w z * pairing f y + vol x y w * pairing f z := by
  simp only [vol, pairing, Fin.sum_univ_three]
  ring

private theorem mix_det (f g h x y z : V)
    (fx : pairing f x ≠ 0) (gy : pairing g y ≠ 0) (hz : pairing h z ≠ 0)
    (fy : pairing f y = 0) (fz : pairing f z = 0) (gz : pairing g z = 0) :
    vol x y z ≠ 0 := by
  let w : V := ![g 1*h 2-g 2*h 1, g 2*h 0-g 0*h 2, g 0*h 1-g 1*h 0]
  have e : vol w y z = pairing g y * pairing h z - pairing g z * pairing h y := by
    simp [vol,w,pairing,Fin.sum_univ_three]
    ring
  have nz : vol w y z ≠ 0 := by
    rw [e,gz,zero_mul,sub_zero]
    exact mul_ne_zero gy hz
  intro he
  have a := cramer f x y z w
  simp only [fy,fz,he,mul_zero,zero_mul,add_zero] at a
  exact mul_ne_zero nz fx a.symm

private theorem mix_row (P : M) (i : I) (A : L → M) (e : L) :
    ∃ f : V, ∀ x : V, pairing f x = out P (run A x [e]) i := by
  refine ⟨fun j => ∑ k, P i k * A e k j, fun x => ?_⟩
  simp only [pairing,run,List.foldl_cons,List.foldl_nil,out,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

-- If two independent states vanish in the same row before and after a
-- letter, the row's action changes by a scalar, with no division required.
private theorem mix_eigen (Q : M) (B : L → M) (e : L) (i j k : I) (x y z : V)
    (fx : out Q x i ≠ 0) (gy : out Q y j ≠ 0) (hz : out Q z k ≠ 0)
    (fy : out Q y i = 0) (fz : out Q z i = 0) (gz : out Q z j = 0)
    (uy : out Q (run B y [e]) i = 0) (uz : out Q (run B z [e]) i = 0) (w : V) :
    out Q x i * out Q (run B w [e]) i = out Q (run B x [e]) i * out Q w i := by
  have det := mix_det (Q i) (Q j) (Q k) x y z fx gy hz fy fz gz
  obtain ⟨f,hf⟩ := mix_row Q i B e
  have a := cramer (Q i) x y z w
  have b := cramer f x y z w
  change vol x y z * out Q w i = vol w y z * out Q x i +
    vol x w z * out Q y i + vol x y w * out Q z i at a
  simp only [hf,fy,fz,uy,uz,mul_zero,add_zero] at a b
  apply mul_left_cancel₀ det
  rw [mul_left_comm _ (out Q x i), b, mul_left_comm (vol x y z) (out Q (run B x [e]) i), a]
  ring

private theorem mix_line (Q : M) (B : L → M) (x y z w : V)
    (fx : out Q x 1 ≠ 0) (gy : out Q (run B y [two]) 0 ≠ 0) (hz : out Q z 2 ≠ 0)
    (fy : out Q y 1 = 0) (fz : out Q z 1 = 0) (gz : out Q (run B z [two]) 0 = 0)
    (fw : out Q w 1 = 0) (gw : out Q (run B w [two]) 0 = 0) :
    out Q z 2 * out Q w 0 = out Q w 2 * out Q z 0 := by
  obtain ⟨g,hg⟩ := mix_row Q 0 B two
  have gy' : pairing g y ≠ 0 := by rwa [hg]
  have gz' : pairing g z = 0 := by rwa [hg]
  have det := mix_det (Q 1) g (Q 2) x y z fx gy' hz fy fz gz'
  have step (i : I) : vol x y z * out Q w i = vol w y z * out Q x i +
      vol x w z * out Q y i + vol x y w * out Q z i := cramer (Q i) x y z w
  have nx : vol w y z = 0 := by
    have d := step 1
    simp only [fy,fz,fw,mul_zero,add_zero] at d
    exact (mul_eq_zero.mp d.symm).resolve_right fx
  have ny : vol x w z = 0 := by
    have d := cramer g x y z w
    simp only [hg,gz,gw,nx,zero_mul,mul_zero,add_zero,zero_add] at d
    exact (mul_eq_zero.mp d.symm).resolve_right gy
  have a := step 2
  have b := step 0
  simp only [nx,ny,zero_mul,zero_add] at a b
  apply mul_left_cancel₀ det
  rw [mul_left_comm _ (out Q z 2),b,← mul_assoc (vol x y z) (out Q w 2),a]
  ring

private abbrev mixZero : L := (some 0,false)
private abbrev mixFlag : L := (some 0,true)

-- A 0 or a 2 can stand for a blank on the opposite scanner.
private theorem mix_left_blank (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (s t : List L)
    (clean : ∀ e ∈ s ++ t, (e.2 = true ∨ e.1 = some 2) ∧ e.1 ≠ none) :
    out Q (run B y (s ++ mixZero :: t)) 2 = 0 := by
  have hs := empty_filter s (fun e he => (clean e (List.mem_append_left _ he)).2)
  have ht := empty_filter t (fun e he => (clean e (List.mem_append_right _ he)).2)
  have pass : out P (run A x (s ++ two :: t)) 2 ≠ 0 := by
    refine (mul_ne_zero_iff.mp ((ok (s ++ two :: t)
      (by simp [List.filter_append,hs,ht,two]) 2).mpr ?_)).1
    intro e he
    rcases List.mem_append.mp he with es|es
    · exact (clean e (List.mem_append_left _ es)).1
    rcases List.mem_cons.mp es with rfl|et
    · exact Or.inr rfl
    · exact (clean e (List.mem_append_right _ et)).1
  have pass' : out P (run A x (s ++ (none,false) :: t)) 2 ≠ 0 := by
    simpa only [two,run,List.foldl_append,List.foldl_cons,eq_blank a 2 rfl] using pass
  by_contra hn
  have hn' : out Q (run B y (s ++ (none,false) :: t)) 2 ≠ 0 := by
    simpa only [mixZero,run,List.foldl_append,List.foldl_cons,eq_blank b 0 rfl] using hn
  have bad := (ok (s ++ (none,false) :: t) (by simp [List.filter_append,hs,ht]) 2).mp
    (mul_ne_zero pass' hn') (none,false) (by simp)
  simp at bad

private theorem mix_right_blank (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2) (s t : List L)
    (clean : ∀ e ∈ s ++ t, e.2 = true ∧ e.1 ≠ none) :
    out Q (run B y (s ++ mixZero :: t)) 1 = 0 ∧
    out Q (run B y (s ++ two :: t)) 1 = 0 := by
  have edge := force_boundary A B x y P Q a b ok (Or.inr (Or.inr eq)) s t clean
  constructor
  · simpa only [mixZero,run,List.foldl_append,List.foldl_cons,eq_blank b 0 rfl]
      using edge.2.2.2.1
  have hs := empty_filter s (fun e he => (clean e (List.mem_append_left _ he)).2)
  have ht := empty_filter t (fun e he => (clean e (List.mem_append_right _ he)).2)
  have hn : out P (run A x (s ++ (none,false) :: t)) 1 ≠ 0 := by
    rw [out_add P _ eq,edge.1,zero_add]
    exact edge.2.1
  have hp : out P (run A x (s ++ two :: t)) 1 ≠ 0 := by
    simpa only [two,run,List.foldl_append,List.foldl_cons,eq_blank a 2 rfl] using hn
  by_contra h
  have bad := (ok (s ++ two :: t) (by simp [List.filter_append,hs,ht,two]) 1).mp
    (mul_ne_zero hp h) two (by simp)
  simp [two] at bad

private theorem mix_only_one (A B : L → M) (x y : V) (P Q : M)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2)
    (w : List L) (valid : (w.filter fun e => e.1.isNone).length ≤ 1) (mem : two ∈ w)
    (clean : ∀ e ∈ w, e.2 = true ∨ e.1 = some 2) :
    out Q (run B y w) 1 ≠ 0 → out Q (run B y w) 0 = 0 := by
  have p := (mul_ne_zero_iff.mp ((ok w valid 2).mpr clean)).1
  intro hn
  by_contra hq
  have z : out P (run A x w) 0 = 0 := by
    by_contra he
    have bad := (ok w valid 0).mp (mul_ne_zero he hq) two mem
    simp [two] at bad
  have live : out P (run A x w) 1 ≠ 0 := by
    rw [out_add P _ eq,z,zero_add]
    exact p
  have bad := (ok w valid 1).mp (mul_ne_zero live hn) two mem
  simp [two] at bad


-- The second application of F fixes the ratio of the two test rows.
-- A third application would force that ratio to alternate in sign.
private theorem mix_finish (p r q v : V → ℤ) (U F : V → V) (b : V) (y X Y : V)
    (_py : p y ≠ 0) (px : p X ≠ 0) (pY : p Y ≠ 0) (pu : p (U y) ≠ 0)
    (ry : r y ≠ 0) (rY : r Y ≠ 0) (ru : r (U y) ≠ 0) (qu : q (U y) ≠ 0)
    (vy : v y ≠ 0)
    (vx : v X * p y = v y * p X) (vY : v Y * p y = v y * p Y)
    (scale : p y * r (U y) = p (U y) * r y)
    (pe : p y * p (U X) = p (U y) * p X)
    (re : r y * r (U Y) = r (U y) * r Y)
    (line : p X * q (U X) = p (U X) * q X)
    (p1 : p (U y) = p X + b 2 * v y) (p2 : p (U X) = p Y + b 2 * v X)
    (r1 : r (U y) = b 1 * v y) (r2 : 0 = r Y + b 1 * v X)
    (r3 : r (U Y) = r (F Y) + b 1 * v Y)
    (q1 : q (U y) = q X + b 0 * v y) (q2 : q (U X) = b 0 * v X)
    (q3 : q (U Y) = q (F Y) + b 0 * v Y)
    (killU : r (U Y) ≠ 0 → q (U Y) = 0)
    (killF : r (F Y) ≠ 0 → q (F Y) = 0) : False := by
  have cross : p y * q (U X) = p (U y) * q X := by
    apply mul_left_cancel₀ px
    linear_combination p y * line + q X * pe
  have b0 : b 0 ≠ 0 := by
    intro he
    rw [he,zero_mul] at q2
    rw [he,zero_mul,add_zero] at q1
    rw [q2,mul_zero,← q1] at cross
    exact mul_ne_zero pu qu cross.symm
  have b1 : b 1 ≠ 0 := by
    intro he
    exact ru (by rw [r1,he,zero_mul])
  have vYn : v Y ≠ 0 := by
    intro he
    rw [he,zero_mul] at vY
    exact mul_ne_zero vy pY vY.symm
  have ur : r (U Y) ≠ 0 := by
    intro he
    rw [he,mul_zero] at re
    exact mul_ne_zero ru rY re.symm
  have fr : r (F Y) = 0 := by
    by_contra hn
    rw [killU ur,killF hn,zero_add] at q3
    exact mul_ne_zero b0 vYn q3.symm
  have quad : p y * p Y = p X * p X := by
    rw [p2,p1] at pe
    linear_combination pe - b 2 * vx
  have vr : v Y * r y = v y * r Y := by
    rw [r3,fr,zero_add,r1] at re
    apply mul_left_cancel₀ b1
    linear_combination re
  have cap : p y * r Y = p Y * r y := by
    apply mul_left_cancel₀ vy
    linear_combination r y * vY - p y * vr
  have tail : p y * r Y + r (U y) * p X = 0 := by
    rw [r1]
    linear_combination -p y * r2 - b 1 * vx
  have opp : p (U y) = -p X := by
    apply mul_right_cancel₀ ry
    apply mul_left_cancel₀ px
    linear_combination -r y * quad - p y * cap + p y * tail - p X * scale
  rw [q2,opp] at cross
  apply mul_ne_zero qu px
  rw [q1]
  linear_combination cross - b 0 * vx

private theorem mix_signal (p v : V → ℤ) (D T : V → V) (u : ℤ)
    (kick : ∀ a, p (T a) = p (D a) + u * v a) (y z : V)
    (dy : p (D y) = 0) (dz : p (D z) = 0) (ty : p (T y) ≠ 0)
    (eigen : p y * p (T z) = p (T y) * p z) :
    v z * p y = v y * p z := by
  have un : u ≠ 0 := by
    intro h
    exact ty (by rw [kick,dy,h,zero_mul,zero_add])
  rw [kick z,kick y,dy,dz,zero_add,zero_add] at eigen
  apply mul_left_cancel₀ un
  linear_combination eigen


private theorem mix_charge (Q : M) (B : L → M) (b : fit B right noneBefore)
    (y z : V) (l : Option I) (pd : out Q (run B z [mixZero]) 2 = 0)
    (pt : out Q (run B z [mixFlag]) 2 ≠ 0)
    (rg : out Q (run B y [(l,false)]) 1 = 0)
    (rh : out Q (run B y [(l,true)]) 1 ≠ 0)
    (rz : out Q (run B z [(l,true)]) 1 = 0) :
    out Q (run B z [(l,false)]) 1 ≠ 0 := by
  obtain ⟨v,hv⟩ := kicks B right b Q
  obtain ⟨u,hu⟩ := hv (some 0)
  obtain ⟨d,hd⟩ := hv l
  have vn : v z ≠ 0 := by
    intro he
    have e := hu z 2
    rw [he,mul_zero,add_zero] at e
    exact pt (e.trans pd)
  have dn : d 1 ≠ 0 := by
    intro he
    exact rh (by rw [hd,rg,he,zero_mul,zero_add])
  intro he
  rw [hd,he,zero_add] at rz
  exact mul_ne_zero dn vn rz

-- The two relevant rows are eigenrows for every flagged letter.
private theorem mix_flags (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2)
    (e : L) (held : e.2 = true ∧ e.1 ≠ none) (w : V) :
    out Q y 2 * out Q (run B w [e]) 2 = out Q (run B y [e]) 2 * out Q w 2 ∧
    out Q y 1 * out Q (run B w [e]) 1 = out Q (run B y [e]) 1 * out Q w 1 := by
  let X := run B y [two]
  let Z := run B y [mixZero]
  let J := run B X [mixZero]
  have z0 : out Q Z 0 ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [mixZero] (by decide) 0).mpr (by simp [mixZero]))).2
  have x2 : out Q X 2 ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [two] (by decide) 2).mpr (by simp [two]))).2
  have y2 : out Q y 2 ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [] (by decide) 2).mpr (by simp))).2
  have y1 : out Q y 1 ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [] (by decide) 1).mpr (by simp))).2
  have v := mix_right_blank A B x y P Q a b ok eq
  have u := mix_left_blank A B x y P Q a b ok
  have vz := v [] [] (by simp)
  have z2 : out Q Z 2 = 0 := u [] [] (by simp)
  have j2 : out Q J 2 = 0 := u [two] [] (by simp [two])
  have j1 : out Q J 1 ≠ 0 := by
    refine mix_charge Q B b y X (some 0) j2 ?_ vz.1 ?_ ?_
    · exact (mul_ne_zero_iff.mp
        ((ok [two,mixFlag] (by decide) 2).mpr (by simp [two,mixFlag]))).2
    · exact (mul_ne_zero_iff.mp
        ((ok [mixFlag] (by decide) 1).mpr (by simp [mixFlag]))).2
    · exact (v [] [mixFlag] (by simp [mixFlag])).2
  have ve := v [] [e] (by simp [held.1,held.2])
  constructor
  · exact mix_eigen Q B e 2 1 0 y J Z y2 j1 z0 j2 z2 vz.1
      (u [two] [e] (by simp [two,held.1,held.2]))
      (u [] [e] (by simp [held.1,held.2])) w
  · exact mix_eigen Q B e 1 2 0 y X Z y1 x2 z0 vz.2 vz.1 z2 ve.2 ve.1 w

private theorem mix_z_live (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2) :
    out Q (run B y [mixZero,two]) 0 ≠ 0 := by
  let Z := run B y [mixZero]
  obtain ⟨v,hv⟩ := kicks B right b Q
  obtain ⟨u,hu⟩ := hv (some 0)
  obtain ⟨d,hd⟩ := hv (some 2)
  have mid := mix_right_blank A B x y P Q a b ok eq
  have endp := mix_left_blank A B x y P Q a b ok
  have vz : v Z = 0 := by
    by_contra hn
    have jump (i : I) (first : out Q (run B y [mixZero]) i = 0)
        (flag : out Q (run B Z [mixFlag]) i = 0) : out P (run A x [mixZero,mixZero]) i = 0 := by
      have un : u i ≠ 0 := by
        intro he
        have h := (mul_ne_zero_iff.mp
          ((ok [mixFlag] (by decide) i).mpr (by simp [mixFlag]))).2
        have k := hu y i
        rw [he,zero_mul,add_zero] at k
        exact h (k.trans first)
      have live : out Q (run B Z [mixZero]) i ≠ 0 := by
        intro h
        have k := hu Z i
        change out Q (run B Z [mixFlag]) i =
          out Q (run B Z [mixZero]) i + u i * v Z at k
        rw [flag,h,zero_add] at k
        exact mul_ne_zero un hn k.symm
      by_cases hi : i = 0
      · subst i
        exact ((mul_ne_zero_iff.mp
          ((ok [mixZero] (by decide) 0).mpr (by simp [mixZero]))).2 first).elim
      by_contra h
      have bad := (ok [mixZero,mixZero] (by decide) i).mp (mul_ne_zero h live)
        mixZero (by simp)
      simp [Ne.symm hi] at bad
    have j1 := jump 1 (mid [] [] (by simp)).1 (mid [] [mixFlag] (by simp [mixFlag])).1
    have j2 := jump 2 (endp [] [] (by simp)) (endp [] [mixFlag] (by simp [mixFlag]))
    have j0 := (mul_ne_zero_iff.mp
      ((ok [mixZero,mixZero] (by decide) 0).mpr (by simp [mixZero]))).1
    rw [out_add P _ eq,j2,add_zero] at j1
    exact j0 j1
  have h := (mul_ne_zero_iff.mp
    ((ok [mixZero,skipTwo] (by decide) 0).mpr (by simp [mixZero,skipTwo]))).2
  have r := hd Z 0
  rw [vz,mul_zero,add_zero] at r
  exact fun bad => h (r.trans bad)


private theorem eliminate_mixed (A B : L → M) (x y : V) (P Q : M)
    (a : fit A left noneBefore) (b : fit B right noneBefore)
    (ok : test A B x y P Q) (eq : P 1 = P 0 + P 2) : False := by
  let p := fun w : V => out Q w 2
  let r := fun w : V => out Q w 1
  let q := fun w : V => out Q w 0
  let D := fun w : V => run B w [mixZero]
  let T := fun w : V => run B w [mixFlag]
  let F := fun w : V => run B w [two]
  let U := fun w : V => run B w [skipTwo]
  let Z := D y
  let X := F y
  let Y := F X
  obtain ⟨v,hv⟩ := kicks B right b Q
  obtain ⟨c,hc⟩ := hv (some 0)
  obtain ⟨d,hd⟩ := hv (some 2)
  have hits (i : I) : out Q y i ≠ 0 :=
    (mul_ne_zero_iff.mp ((ok [] (by decide) i).mpr (by simp))).2
  have flagged (i : I) : out Q (U y) i ≠ 0 :=
    (mul_ne_zero_iff.mp ((ok [skipTwo] (by decide) i).mpr (by simp [skipTwo]))).2
  have retained (i : I) : out Q (T y) i ≠ 0 :=
    (mul_ne_zero_iff.mp ((ok [mixFlag] (by decide) i).mpr (by simp [mixFlag]))).2
  have mx := mixed_two A B x y P Q a b ok eq
  have rX : r X = 0 := mx.1
  have rY : r Y ≠ 0 := mx.2.1
  have qY : q Y = 0 := mx.2.2.2
  have px : p X ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [two] (by decide) 2).mpr (by simp [two]))).2
  have py2 : p Y ≠ 0 := (mul_ne_zero_iff.mp
    ((ok [two,two] (by decide) 2).mpr (by simp [two]))).2
  have mid := mix_right_blank A B x y P Q a b ok eq
  have pzero := mix_left_blank A B x y P Q a b ok
  have flags := mix_flags A B x y P Q a b ok eq
  have trow := flags mixFlag (by simp)
  have urow := flags skipTwo (by simp)
  have pz : p Z = 0 := pzero [] [] (by simp)
  have rz : r Z = 0 := (mid [] [] (by simp)).1
  have rux : r (U X) = 0 := (mid [] [skipTwo] (by simp [skipTwo])).2
  have vy : v y ≠ 0 := by
    intro he
    have h := hc y 2
    rw [he,mul_zero,add_zero] at h
    exact retained 2 (h.trans pz)
  have ps (w : V) (hw : p (D w) = 0) : v w * p y = v y * p w :=
    mix_signal p v D T (c 2) (fun z => hc z 2) y w pz hw (retained 2) (trow w).1
  have scale : p y * r (U y) = p (U y) * r y := by
    have hp := ps (U y) (pzero [skipTwo] [] (by simp [skipTwo]))
    have hr := mix_signal r v D T (c 1) (fun z => hc z 1) y (U y)
      rz (mid [skipTwo] [] (by simp [skipTwo])).1 (retained 1) (trow (U y)).2
    apply mul_left_cancel₀ vy
    linear_combination r y * hp - p y * hr
  have line : p X * q (U X) = p (U X) * q X := by
    have rr : r (F (U X)) ≠ 0 := by
      refine mix_charge Q B b y (U X) (some 2)
        (pzero [two,skipTwo] [] (by simp [two,skipTwo])) ?_ rX (flagged 1) ?_
      · exact (mul_ne_zero_iff.mp
          ((ok [two,skipTwo,mixFlag] (by decide) 2).mpr
            (by simp [two,skipTwo,mixFlag]))).2
      · exact (mid [] [skipTwo,skipTwo] (by simp [skipTwo])).2
    have qq : q (F (U X)) = 0 :=
      mix_only_one A B x y P Q ok eq [two,skipTwo,two] (by decide) (by simp)
        (by simp [two,skipTwo]) rr
    exact mix_line Q B y Z X (U X) (hits 1) (mix_z_live A B x y P Q a b ok eq)
      px rz rX qY rux qq
  have r1 : r (U y) = d 1 * v y := by
    have e : r (U y) = r X + d 1 * v y := hd y 1
    rwa [rX,zero_add] at e
  have r2 : 0 = r Y + d 1 * v X := by
    have e : r (U X) = r Y + d 1 * v X := hd X 1
    rwa [rux] at e
  have q2 : q (U X) = d 0 * v X := by
    have e : q (U X) = q Y + d 0 * v X := hd X 0
    rwa [qY,zero_add] at e
  exact mix_finish p r q v U F d y X Y (hits 2) px py2 (flagged 2)
    (hits 1) rY (flagged 1) (flagged 0) vy
    (ps X (pzero [two] [] (by simp [two])))
    (ps Y (pzero [two,two] [] (by simp [two])))
    scale (urow X).1 (urow Y).2 line (hd y 2) (hd X 2)
    r1 r2 (hd Y 1) (hd y 0) q2 (hd Y 0)
    (mix_only_one A B x y P Q ok eq [two,two,skipTwo] (by decide) (by simp)
      (by simp [two,skipTwo]))
    (mix_only_one A B x y P Q ok eq [two,two,two] (by decide) (by simp)
      (by simp [two]))

end Layout962

open Layout962

theorem OG.S22e19a1383e89d76147357836cea5a02 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let z := ([622,842,500,722,320,632,862,520,732,330,641,920,530,742,333,644,932,540,760,411,652,0,543,771,422,661,111,551,811,432,664,211,610,822,441,710,222,621,841,444,721,311,631,861,511,731,322,640,882,522,741,332,643,922,532,752,410,651,962,542,762,421,660,110,550,810,431,663,210,600,821,440,700,221,620,832,443,720,310,630,852,510,730,321,633,872,521,740,331,642,921,531,751,400,650,942,541,761,420,654,100,544,772,430,662,200,552,820,433,666,220,611,831,442,711,300] : List ℕ).getD 58 0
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
  have al : fit A left noneBefore := by
    have r : (fun c : Fin 3 => ([2,2,2,1,1,1,1,0,0,0] : List ℕ).getD ((962 / 10^c.val)%10) 0) = left := by
      funext i; fin_cases i <;> rfl
    have p : (fun c : Fin 3 => ([2,1,0,1,1,0,0,0,0,0] : List ℕ).getD ((962 / 10^c.val)%10) 0) = noneBefore := by
      funext i; fin_cases i <;> rfl
    rw [← r,← p]
    exact a
  have br : fit B right noneBefore := by
    have r : (fun c : Fin 3 => ([0,0,0,1,1,1,1,2,2,2] : List ℕ).getD ((962 / 10^c.val)%10) 0) = right := by
      funext i; fin_cases i <;> rfl
    have p : (fun c : Fin 3 => ([0,0,0,1,0,1,0,2,1,0] : List ℕ).getD ((962 / 10^c.val)%10) 0) = noneBefore := by
      funext i; fin_cases i <;> rfl
    rw [← r,← p]
    exact b
  obtain ⟨U,W,u,v,R,S,n,f,g,ok,edges⟩ := oriented A B x y P Q al br t d
  rcases n with n|n|n
  · exact eliminate_left U W u v R S f g ok n
  · exact eliminate_right U W u v R S f g ok n
  · exact eliminate_mixed U W u v R S f g ok n
