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



end Layout962

open Layout962

-- Exchange the two readers if needed, normalize dependent rows, and
-- eliminate both equal-row cases. The only remaining sum form has a
-- forced zero pattern on the words 2 and 22. Split on the remaining
-- cross-score of the right reader on 2.
theorem OG.Split.S22e19a1383e89d76147357836cea5a02 :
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
  out Q (run B y [(some 2,false)]) 0 = 0 ∧
  out Q (run B y [(some 2,false)]) 1 = 0 ∧
  out Q (run B y [(some 2,false),(some 2,false)]) 1 ≠ 0 ∧
  out P (run A x [(some 2,false),(some 2,false)]) 1 = 0 ∧
  out Q (run B y [(some 2,false),(some 2,false)]) 0 = 0 ∧
  fit A ![2,1,0] (fun _ => 0) ∧ fit B ![0,1,2] (fun _ => 0) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
  ∀ s t : List L, (∀ e ∈ s ++ t, e.2 = true ∧ e.1 ≠ none) →
    let w := s ++ (none,false) :: t
    out P (run A x w) 0 = 0 ∧ out P (run A x w) 2 ≠ 0 ∧
    out Q (run B y w) 0 ≠ 0 ∧ out Q (run B y w) 1 = 0 ∧ out Q (run B y w) 2 = 0) →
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
  out Q (run B y [(some 2,false)]) 0 ≠ 0 ∧
  out Q (run B y [(some 2,false)]) 1 = 0 ∧
  out Q (run B y [(some 2,false),(some 2,false)]) 1 ≠ 0 ∧
  out P (run A x [(some 2,false),(some 2,false)]) 1 = 0 ∧
  out Q (run B y [(some 2,false),(some 2,false)]) 0 = 0 ∧
  fit A ![2,1,0] (fun _ => 0) ∧ fit B ![0,1,2] (fun _ => 0) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
  ∀ s t : List L, (∀ e ∈ s ++ t, e.2 = true ∧ e.1 ≠ none) →
    let w := s ++ (none,false) :: t
    out P (run A x w) 0 = 0 ∧ out P (run A x w) 2 ≠ 0 ∧
    out Q (run B y w) 0 ≠ 0 ∧ out Q (run B y w) 1 = 0 ∧ out Q (run B y w) 2 = 0) →
    (let I := Fin 3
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
    (out P (run A x w) c * out Q (run B y w) c ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro first mixed input vec mat letters layout digit table fits reading dependent output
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
  · obtain ⟨one,twoR,twoL,miss⟩ := mixed_two U W u v R S f g ok n
    by_cases h : out S (run W v [two]) 0 = 0
    · exact first ⟨U,W,u,v,R,S,n,h,one,twoR,twoL,miss,f,g,ok,edges⟩
    · exact mixed ⟨U,W,u,v,R,S,n,h,one,twoR,twoL,miss,f,g,ok,edges⟩
