import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7382_aux

open MvPolynomial

variable {σ R : Type} [DecidableEq σ] [Fintype σ] [CommRing R]

def exp (s : List σ) : σ →₀ ℕ := (s : Multiset σ).toFinsupp

noncomputable def mono (s : List σ) (r : R) : MvPolynomial σ R := monomial (exp s) r

def read (s : List σ) (p : MvPolynomial σ R) : R := p.coeff (exp s)

theorem exp_append (s t : List σ) : exp (s ++ t) = exp s + exp t := by
  simp only [exp, ← Multiset.coe_add, Multiset.toFinsupp_add]

theorem mono_nil (r : R) : mono ([] : List σ) r = C r := by
  rw [mono, exp, Multiset.coe_nil, Multiset.toFinsupp_zero, C_apply]

theorem mono_var (i : σ) : mono [i] (1 : R) = X i := by
  rw [mono, exp, Multiset.coe_singleton, Multiset.toFinsupp_singleton, X]

theorem mono_add (s t : List σ) (a b : R) :
    mono s a * mono t b = mono (s ++ t) (a * b) := by
  simp only [mono, monomial_mul_monomial, exp_append]

theorem mono_coeff (s t : List σ) (r : R) :
    read s (mono t r) = if List.Perm t s then r else 0 := by
  simp only [mono, read, coeff_monomial, exp, Multiset.toFinsupp.injective.eq_iff,
    Multiset.coe_eq_coe]

theorem perm_two {u v a b : σ} :
    List.Perm [u,v] [a,b] ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  simp [List.perm_pair]

theorem perm_tri {u v w a b c : σ} :
    List.Perm [u,v,w] [a,b,c] ↔
      (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
      (u=b ∧ v=a ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨
      (u=c ∧ v=a ∧ w=b) ∨ (u=c ∧ v=b ∧ w=a) := by
  constructor
  · intro h
    have hu : u ∈ [a,b,c] := h.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with h₁ | h₂ | h₃
    · subst a
      rcases perm_two.mp h.cons_inv with H | H
      · exact Or.inl ⟨rfl,H⟩
      · exact Or.inr (Or.inl ⟨rfl,H⟩)
    · subst b
      have hb : List.Perm [a,u,c] [u,a,c] := List.Perm.swap u a [c]
      rcases perm_two.mp (h.trans hb).cons_inv with H | H
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,H⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,H⟩)))
    · subst c
      have hc : List.Perm [a,b,u] [u,a,b] := List.perm_append_singleton u [a,b]
      rcases perm_two.mp (h.trans hc).cons_inv with H | H
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,H⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,H⟩))))
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact List.Perm.refl _
    · exact (List.Perm.swap _ _ []).cons _
    · exact List.Perm.swap _ _ _
    · exact List.perm_append_singleton _ [_,_]
    · exact (List.perm_append_singleton _ [_,_]).symm
    · exact ((List.Perm.swap _ _ []).cons _).trans (List.perm_append_singleton _ [_,_]).symm

theorem not_perm_length {s t : List σ} (h : s.length ≠ t.length) : ¬ List.Perm s t :=
  fun hp => h hp.length_eq

def value (s t : List σ) (r : R) : R := if List.Perm t s then r else 0

theorem value_zero_of_length {s t : List σ} (h : t.length ≠ s.length) (r : R) :
    value s t r = 0 := by simp [value, not_perm_length h]

theorem value_nil (s : List σ) (r : R) : value [] s r = if s = [] then r else 0 := by
  simp [value]

theorem mono_quad (u v : σ) (r : R) :
    C r * (X u ^ 2 + X u * X v + X v ^ 2) =
      mono [u,u] r + mono [u,v] r + mono [v,v] r := by
  simp only [mul_add, pow_two, ← mul_assoc, ← mono_nil r, ← mono_var u, ← mono_var v, mono_add,
    mul_one, List.nil_append, List.cons_append]

theorem mono_cubic (u v w : σ) (r : R) :
    (C r * X w) * (X u ^ 2 + X u * X v + X v ^ 2) =
      mono [w,u,u] r + mono [w,u,v] r + mono [w,v,v] r := by
  simp only [mul_add, pow_two, ← mul_assoc, ← mono_nil r, ← mono_var u, ← mono_var v,
    ← mono_var w, mono_add, mul_one, List.nil_append, List.cons_append]

theorem mono_cube (v : σ) (r : R) : C r * X v ^ 3 = mono [v,v,v] r := by
  simp only [pow_succ, pow_zero, one_mul, ← mul_assoc, ← mono_nil r, ← mono_var v, mono_add,
    mul_one, List.nil_append, List.cons_append]

theorem read_C (s : List σ) (r : R) (h : 2 ≤ s.length) : read s (C r) = 0 := by
  rw [← mono_nil r, mono_coeff, if_neg]
  exact not_perm_length (by simp; omega)

theorem read_linear (s : List σ) (r : R) (i : σ) (h : 2 ≤ s.length) :
    read s (C r * X i) = 0 := by
  rw [← mono_nil r, ← mono_var i, mono_add, mul_one, List.nil_append, mono_coeff, if_neg]
  exact not_perm_length (by simp; omega)

def quad (s : List σ) (u v : σ) (r : R) : R :=
  value s [u,u] r + value s [u,v] r + value s [v,v] r

def cub (s : List σ) (u v w : σ) (r : R) : R :=
  value s [w,u,u] r + value s [w,u,v] r + value s [w,v,v] r

noncomputable def equation (edge : σ → σ → Prop) [DecidableRel edge] (affine : Bool)
    (c : σ → σ → R) (d : σ → σ → σ → R) (q : σ → R) : MvPolynomial σ R :=
  (Finset.univ : Finset σ).sum (fun u =>
    (Finset.univ : Finset σ).sum (fun v =>
      if edge u v then
        (C (c u v) + (Finset.univ : Finset σ).sum (fun w => C (d u v w) * X w)) *
          (X u ^ 2 + X u * X v + X v ^ 2 - (if affine then 1 else 0))
      else 0)) +
    (Finset.univ : Finset σ).sum (fun v =>
      C (q v) * (X v ^ 3 - (if affine then X v else 1)))

def reading (edge : σ → σ → Prop) [DecidableRel edge] (s : List σ)
    (c : σ → σ → R) (d : σ → σ → σ → R) (q : σ → R) : R :=
  (Finset.univ : Finset σ).sum (fun u =>
    (Finset.univ : Finset σ).sum (fun v =>
      if edge u v then quad s u v (c u v) +
        (Finset.univ : Finset σ).sum (fun w => cub s u v w (d u v w))
      else 0)) +
    (Finset.univ : Finset σ).sum (fun v => value s [v,v,v] (q v))

theorem equation_read (edge : σ → σ → Prop) [DecidableRel edge] (affine : Bool)
    (s : List σ) (c : σ → σ → R) (d : σ → σ → σ → R) (q : σ → R) (h : 2 ≤ s.length) :
    read s (equation edge affine c d q) = reading edge s c d q := by
  have hc (r : R) : (C r : MvPolynomial σ R).coeff (exp s) = 0 := read_C s r h
  have hl (r : R) (i : σ) : (C r * X i : MvPolynomial σ R).coeff (exp s) = 0 :=
    read_linear s r i h
  have hm (t : List σ) (r : R) : (mono t r).coeff (exp s) = value s t r :=
    mono_coeff s t r
  have hs (p q : MvPolynomial σ R) :
      (p - q).coeff (exp s) = p.coeff (exp s) - q.coeff (exp s) :=
    map_sub (coeffAddMonoidHom (exp s)) p q
  unfold read equation reading
  simp only [MvPolynomial.coeff_add, coeff_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases he : edge u v
    · cases affine <;>
        simp only [if_pos he, Bool.false_eq_true, if_false, if_true, sub_zero, mul_sub, add_mul,
          Finset.sum_mul, mul_one, mono_quad, mono_cubic, hs, MvPolynomial.coeff_add, coeff_sum,
          hc, hl, Finset.sum_const_zero, add_zero, sub_zero, hm, quad, cub]
    · simp [he]
  · apply Finset.sum_congr rfl
    intro v hv
    cases affine <;>
      simp only [Bool.false_eq_true, if_false, if_true, mul_sub, mul_one, mono_cube, hs,
        hc, hl, sub_zero, hm]

theorem equation_vanish (edge : σ → σ → Prop) [DecidableRel edge] (affine : Bool)
    (c : σ → σ → R) (d : σ → σ → σ → R) (q : σ → R) (lam : R)
    (h : equation edge affine c d q = C lam) :
    ∀ s : List σ, 2 ≤ s.length → reading edge s c d q = 0 := by
  intro s hs
  rw [← equation_read edge affine s c d q hs, h, read_C s lam hs]

end PEqualNP.Outside.L_lib_7382_aux

namespace PEqualNP.Outside.L_lib_7382_aux

variable {σ R : Type} [DecidableEq σ] [Fintype σ] [CommRing R]

theorem value_two_three (x y u v w : σ) (r : R) :
    value [x,y] [u,v,w] r = 0 :=
  value_zero_of_length (by simp) r

theorem value_three_two (x y z u v : σ) (r : R) :
    value [x,y,z] [u,v] r = 0 :=
  value_zero_of_length (by simp) r

theorem quad_diff {x y : σ} (h : x ≠ y) (u v : σ) (r : R) :
    quad [x,y] u v r = if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then r else 0 := by
  have hu : ¬ (u=x ∧ u=y) := by grind
  have hu' : ¬ (u=y ∧ u=x) := by grind
  have hv : ¬ (v=x ∧ v=y) := by grind
  have hv' : ¬ (v=y ∧ v=x) := by grind
  simp [quad,value,perm_two,hu,hu',hv,hv']

theorem cub_distinct {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (u v w : σ) (r : R) : cub [x,y,z] u v w r = value [x,y,z] [w,u,v] r := by
  have hu : ¬ List.Perm [w,u,u] [x,y,z] := by rw [perm_tri]; grind
  have hv : ¬ List.Perm [w,v,v] [x,y,z] := by rw [perm_tri]; grind
  simp [cub, value, hu, hv]

theorem cub_double {x y u v : σ} (hxy : x ≠ y) (huv : u ≠ v) (w : σ) (r : R) :
    cub [x,x,y] u v w r =
      (if w=y ∧ (u=x ∨ v=x) then r else 0) +
      (if w=x ∧ ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) then r else 0) := by
  have h₁ : List.Perm [w,u,u] [x,x,y] ↔ w=y ∧ u=x := by rw [perm_tri]; grind
  have h₂ : List.Perm [w,u,v] [x,x,y] ↔
      w=x ∧ ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) := by rw [perm_tri]; grind
  have h₃ : List.Perm [w,v,v] [x,x,y] ↔ w=y ∧ v=x := by rw [perm_tri]; grind
  simp only [cub,value,h₁,h₂,h₃]
  by_cases hu : u=x <;> by_cases hv : v=x <;> simp_all [add_comm]

theorem cub_same {u v : σ} (huv : u ≠ v) (x w : σ) (r : R) :
    cub [x,x,x] u v w r = if w=x ∧ (u=x ∨ v=x) then r else 0 := by
  have h₁ : List.Perm [w,u,u] [x,x,x] ↔ w=x ∧ u=x := by rw [perm_tri]; grind
  have h₂ : ¬ List.Perm [w,u,v] [x,x,x] := by rw [perm_tri]; grind
  have h₃ : List.Perm [w,v,v] [x,x,x] ↔ w=x ∧ v=x := by rw [perm_tri]; grind
  simp only [cub,value,h₁,h₂,h₃,if_false,add_zero]
  by_cases hu : u=x <;> by_cases hv : v=x <;> simp_all

theorem cube_distinct {x y z : σ} (hxy : x ≠ y) (u : σ) (r : R) :
    value [x,y,z] [u,u,u] r = 0 := by
  have h : ¬ List.Perm [u,u,u] [x,y,z] := by rw [perm_tri]; grind
  simp [value,h]

theorem cube_double {x y : σ} (hxy : x ≠ y) (u : σ) (r : R) :
    value [x,x,y] [u,u,u] r = 0 := by
  have h : ¬ List.Perm [u,u,u] [x,x,y] := by rw [perm_tri]; grind
  simp [value,h]

theorem cube_same (x u : σ) (r : R) :
    value [x,x,x] [u,u,u] r = if u=x then r else 0 := by
  simp [value,perm_tri]

end PEqualNP.Outside.L_lib_7382_aux

namespace PEqualNP.Outside.L_lib_7382_aux

variable {R : Type} [CommRing R] {n : ℕ}

abbrev ordered (adj : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x.val < y.val ∧ adj x y = true

theorem ordered_ne {adj : Fin n → Fin n → Bool} {x y : Fin n} (h : ordered adj x y) :
    x ≠ y := by
  intro he
  subst y
  exact (Nat.lt_irrefl _) h.1

theorem ordered_no_reverse {adj : Fin n → Fin n → Bool} {x y : Fin n}
    (h : ordered adj x y) : ¬ ordered adj y x :=
  fun h' => (Nat.lt_asymm h.1) h'.1

theorem sum_point (x y : Fin n) (r : R) :
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (Finset.univ : Finset (Fin n)).sum (fun v =>
        if u=x ∧ v=y then r else 0)) = r := by
  have hl (u : Fin n) :
      (Finset.univ : Finset (Fin n)).sum (fun v => if u=x ∧ v=y then r else 0) =
        if u=x then r else 0 := by
    by_cases h : u=x <;> simp [h]
  simp only [hl,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem coef_quad
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    {x y : Fin n} (hxy : ordered adj x y) :
    reading (ordered adj) [x,y] c d q = c x y := by
  have pair (u v : Fin n) :
      (if ordered adj u v then quad [x,y] u v (c u v) else 0) =
        if u=x ∧ v=y then c x y else 0 := by
    rw [quad_diff (ordered_ne hxy)]
    by_cases h : u=x ∧ v=y
    · obtain ⟨rfl,rfl⟩ := h
      simp [hxy]
    · have hrev : (u=y ∧ v=x) → ¬ ordered adj u v := by
        rintro ⟨rfl,rfl⟩
        exact ordered_no_reverse hxy
      by_cases he : ordered adj u v
      · rw [if_pos he, if_neg (not_or_intro h (fun hh => hrev hh he)), if_neg h]
      · rw [if_neg he, if_neg h]
  simp only [reading,cub,value_two_three,add_zero,Finset.sum_const_zero,pair,sum_point]

theorem coef_triple_unique
    (adj : Fin n → Fin n → Bool) (sym : ∀ u v, adj u v = adj v u)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    {x y z : Fin n} (hxy : ordered adj x y) (hxz : x≠z) (hyz : y≠z)
    (hxn : adj x z = false) (hyn : adj y z = false) :
    reading (ordered adj) [x,y,z] c d q = d x y z := by
  have hn := ordered_ne hxy
  have hxn' : adj z x = false := (sym z x).trans hxn
  have hyn' : adj z y = false := (sym z y).trans hyn
  have elim (u v w : Fin n) (h : ordered adj u v) :
      List.Perm [w,u,v] [x,y,z] ↔ u=x ∧ v=y ∧ w=z := by
    rw [perm_tri]
    constructor
    · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
      · simp [ordered,hyn] at h
      · simp [ordered,hyn'] at h
      · simp [ordered,hxn] at h
      · simp [ordered,hxn'] at h
      · simp
      · exact False.elim (ordered_no_reverse hxy h)
    · rintro ⟨rfl,rfl,rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
  have pair (u v : Fin n) :
      (if ordered adj u v then
        (Finset.univ : Finset (Fin n)).sum (fun w => value [x,y,z] [w,u,v] (d u v w))
        else 0) =
      if u=x ∧ v=y then d x y z else 0 := by
    by_cases h : u=x ∧ v=y
    · obtain ⟨hx,hy⟩ := h
      subst u; subst v
      simp [hxy,value,elim x y _ hxy]
    · by_cases he : ordered adj u v
      · rw [if_pos he, if_neg h]
        apply Finset.sum_eq_zero
        intro w hw
        have hf : ¬ List.Perm [w,u,v] [x,y,z] := fun hp =>
          h ⟨((elim u v w he).mp hp).1, ((elim u v w he).mp hp).2.1⟩
        simp [value,hf]
      · rw [if_neg he, if_neg h]
  simp only [reading,quad,value_three_two,zero_add,cub_distinct hn hxz hyz,
    cube_distinct hn,Finset.sum_const_zero,add_zero,pair,sum_point]

theorem coef_double
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    {x z : Fin n} (hxz : x ≠ z) :
    reading (ordered adj) [x,x,z] c d q =
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        (Finset.univ : Finset (Fin n)).sum (fun v =>
          if ordered adj u v then
            (if u=x ∨ v=x then d u v z else 0) +
            (if (u=x ∧ v=z) ∨ (u=z ∧ v=x) then d u v x else 0)
          else 0)) := by
  simp only [reading,quad,value_three_two,zero_add,cube_double hxz,
    Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases he : ordered adj u v
  · simp only [if_pos he,cub_double hxz (ordered_ne he),Finset.sum_add_distrib]
    by_cases h₁ : u=x ∨ v=x <;> by_cases h₂ : (u=x ∧ v=z) ∨ (u=z ∧ v=x) <;> simp [h₁,h₂]
  · simp [he]

theorem coef_cube
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (x : Fin n) :
    reading (ordered adj) [x,x,x] c d q =
      q x + (Finset.univ : Finset (Fin n)).sum (fun u =>
        if ordered adj u x then d u x x else if ordered adj x u then d x u x else 0) := by
  have split (u v : Fin n) :
      (if ordered adj u v then
        (Finset.univ : Finset (Fin n)).sum (fun w => cub [x,x,x] u v w (d u v w))
        else 0) =
      ((if ordered adj u x ∧ v=x then d u x x else 0) +
       (if ordered adj x v ∧ u=x then d x v x else 0)) := by
    by_cases hu : u=x <;> by_cases hv : v=x
    · subst u; subst v; simp [ordered]
    · subst u
      by_cases h : ordered adj x v
      · simp [h, hv, cub_same (ordered_ne h)]
      · simp only [h, hv, false_and, and_false, if_false, if_true, true_and, and_true, add_zero]
    · subst v
      by_cases h : ordered adj u x
      · simp [h, hu, cub_same (ordered_ne h)]
      · simp only [h, hu, false_and, and_false, if_false, if_true, true_and, and_true, zero_add]
    · by_cases h : ordered adj u v
      · simp [h,hu,hv,cub_same (ordered_ne h)]
      · simp [h,hu,hv]
  simp only [reading,quad,value_three_two,zero_add,cube_same,split,Finset.sum_add_distrib]
  have H (u : Fin n) :
      (Finset.univ : Finset (Fin n)).sum
          (fun v => if ordered adj u x ∧ v=x then d u x x else 0) =
        if ordered adj u x then d u x x else 0 := by
    by_cases h : ordered adj u x
    · rw [if_pos h]
      calc
        _ = (Finset.univ : Finset (Fin n)).sum
            (fun v => if v=x then d u x x else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          by_cases hV : v=x
          · rw [if_pos ⟨h,hV⟩, if_pos hV]
          · rw [if_neg (fun hh => hV hh.2), if_neg hV]
        _ = d u x x := by simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro v hv
      exact if_neg (fun hh => h hh.1)
  have K (u : Fin n) :
      (Finset.univ : Finset (Fin n)).sum
          (fun v => if ordered adj x v ∧ u=x then d x v x else 0) =
        if u=x then (Finset.univ : Finset (Fin n)).sum
          (fun v => if ordered adj x v then d x v x else 0) else 0 := by
    by_cases h : u=x <;> simp [h]
  simp only [H,K,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  by_cases h : ordered adj u x
  · simp [h,ordered_no_reverse h]
  · simp [h]

theorem order_match {adj : Fin n → Fin n → Bool} {a b u v : Fin n}
    (h : ordered adj a b) (huv : ordered adj u v)
    (hp : (u=a ∧ v=b) ∨ (u=b ∧ v=a)) : u=a ∧ v=b := by
  rcases hp with hh | ⟨rfl,rfl⟩
  · exact hh
  · exact False.elim (ordered_no_reverse h huv)

theorem outside_at_wedge
    (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u)
    (unique : ∀ a b1 b2 c : Fin n, a ≠ c → adj a b1 = true → adj b1 c = true →
      adj a b2 = true → adj b2 c = true → b1 = b2)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (zeroRead : ∀ s, 2 ≤ s.length → reading (ordered adj) s c d q = 0)
    {a b p o z : Fin n} (hab : ordered adj a b)
    (ht : (p=a ∧ o=b) ∨ (p=b ∧ o=a))
    (hpz : p≠z) (hpn : adj p z = false) (hpo : adj p o = true) (hoz : adj o z = true) :
    d a b z = 0 := by
  have zero := zeroRead [p,p,z] (by simp)
  rw [coef_double adj c d q hpz] at zero
  have hzp : adj z p = false := (sym z p).trans hpn
  have zeroMixed {u v : Fin n} (h : ordered adj u v) :
      ¬ ((u=p ∧ v=z) ∨ (u=z ∧ v=p)) := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · simp [ordered,hpn] at h
    · simp [ordered,hzp] at h
  have hnot_target {u v : Fin n} (huv : ordered adj u v) (hn : ¬ (u=a ∧ v=b))
      (hp : u=p ∨ v=p) : d u v z=0 := by
    rcases hp with hp | hp
    · subst u
      have hvz : v ≠ z := by
        rintro rfl
        simp [ordered,hpn] at huv
      by_cases h : adj v z = true
      · have ho : v=o := unique p v o z hpz huv.2 h hpo hoz
        have hpair : (p=a ∧ v=b) ∨ (p=b ∧ v=a) := by simpa [ho] using ht
        exact False.elim (hn (order_match hab huv hpair))
      · have hFalse : adj v z = false := by cases hval : adj v z <;> simp_all
        rw [← coef_triple_unique adj sym c d q huv hpz hvz hpn hFalse]
        exact zeroRead [p,v,z] (by simp)
    · subst v
      have huz : u ≠ z := by
        rintro rfl
        simp [ordered,hzp] at huv
      by_cases h : adj u z = true
      · have hpu : adj p u = true := (sym p u).trans huv.2
        have ho : u=o := unique p u o z hpz hpu h hpo hoz
        have hpair : (u=a ∧ p=b) ∨ (u=b ∧ p=a) := by grind
        exact False.elim (hn (order_match hab huv hpair))
      · have hFalse : adj u z = false := by cases hval : adj u z <;> simp_all
        rw [← coef_triple_unique adj sym c d q huv huz hpz hFalse hpn]
        exact zeroRead [u,p,z] (by simp)
  have each (u v : Fin n) :
      (if ordered adj u v then
        (if u=p ∨ v=p then d u v z else 0) +
        (if (u=p ∧ v=z) ∨ (u=z ∧ v=p) then d u v p else 0)
        else 0) =
      if u=a ∧ v=b then d a b z else 0 := by
    by_cases h : u=a ∧ v=b
    · obtain ⟨ha,hb⟩ := h
      subst u; subst v
      have hhit : a=p ∨ b=p := by grind
      simp [hab,hhit,zeroMixed hab]
    · by_cases huv : ordered adj u v
      · by_cases hp : u=p ∨ v=p
        · simp [h,huv,hp,zeroMixed huv,hnot_target huv h hp]
        · simp [h,huv,hp,zeroMixed huv]
      · simp [h,huv]
  simpa only [each,sum_point] using zero

theorem outside_coeff
    (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u)
    (triangle : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (unique : ∀ a b1 b2 c : Fin n, a ≠ c → adj a b1 = true → adj b1 c = true →
      adj a b2 = true → adj b2 c = true → b1 = b2)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (zeroRead : ∀ s, 2 ≤ s.length → reading (ordered adj) s c d q = 0)
    {u v w : Fin n} (h : ordered adj u v) (hu : w≠u) (hv : w≠v) :
    d u v w = 0 := by
  cases hU : adj u w
  · cases hV : adj v w
    · rw [← coef_triple_unique adj sym c d q h (Ne.symm hu) (Ne.symm hv) hU hV]
      exact zeroRead [u,v,w] (by simp)
    · exact outside_at_wedge adj sym unique c d q zeroRead h (Or.inl ⟨rfl,rfl⟩)
        (Ne.symm hu) hU h.2 hV
  · have hvu : adj v u = true := (sym v u).trans h.2
    have hV : adj v w = false := triangle v u w hvu hU
    exact outside_at_wedge adj sym unique c d q zeroRead h (Or.inr ⟨rfl,rfl⟩)
      (Ne.symm hv) hV hvu hU

theorem paired_coeff
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (zeroRead : ∀ s, 2 ≤ s.length → reading (ordered adj) s c d q = 0)
    (dOutside : ∀ u v w, ordered adj u v → w≠u → w≠v → d u v w=0)
    {x y : Fin n} (hxy : ordered adj x y) :
    d x y x + d x y y = 0 := by
  have zero := zeroRead [x,x,y] (by simp)
  rw [coef_double adj c d q (ordered_ne hxy)] at zero
  have each (u v : Fin n) :
      (if ordered adj u v then
        (if u=x ∨ v=x then d u v y else 0) +
        (if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then d u v x else 0)
        else 0) =
      if u=x ∧ v=y then d x y y + d x y x else 0 := by
    by_cases h : u=x ∧ v=y
    · obtain ⟨rfl,rfl⟩ := h
      simp [hxy]
    · by_cases huv : ordered adj u v
      · have he : ¬ ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) := fun hj => h (order_match hxy huv hj)
        by_cases hx : u=x ∨ v=x
        · have yu : y≠u := by grind
          have yv : y≠v := by grind
          rw [if_pos huv, if_pos hx, if_neg he, if_neg h, dOutside u v y huv yu yv, add_zero]
        · rw [if_pos huv, if_neg hx, if_neg he, if_neg h, add_zero]
      · simp [h,huv]
  have hz : d x y y + d x y x = 0 := by simpa only [each,sum_point] using zero
  simpa [add_comm] using hz

end PEqualNP.Outside.L_lib_7382_aux

namespace PEqualNP.Outside.L_lib_7382_aux

open MvPolynomial

variable {R : Type} [CommRing R] {n : ℕ}

theorem eq_quad_zero
    (adj : Fin n → Fin n → Bool) (affine : Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (lam : R) (h : equation (ordered adj) affine c d q = C lam) :
    ∀ x y, ordered adj x y → c x y=0 := by
  intro x y he
  have hr := equation_vanish (ordered adj) affine c d q lam h [x,y] (by simp)
  rwa [coef_quad adj c d q he] at hr

theorem affine_constant
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (lam : R) (h : equation (ordered adj) true c d q = C lam) : lam=0 := by
  have hc := eq_quad_zero adj true c d q lam h
  let e : MvPolynomial (Fin n) R →+* R := eval (fun _ => 0)
  have hz : e (equation (ordered adj) true c d q) = 0 := by
    simp only [equation,map_add,map_sum]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0:R))
    · apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      by_cases he : ordered adj u v
      · rw [if_pos he]
        simp [e,hc u v he]
      · rw [if_neg he]
        exact map_zero e
    · apply Finset.sum_eq_zero
      intro v hv
      simp [e]
  have hh := congrArg (fun p => e p) h
  rw [hz] at hh
  simpa [e] using hh.symm

theorem homogeneous_constant
    (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (lam : R) (h : equation (ordered adj) false c d q = C lam)
    (dOutside : ∀ u v w, ordered adj u v → w≠u → w≠v → d u v w=0)
    (dPair : ∀ u v, ordered adj u v → d u v u + d u v v=0) :
    lam=0 := by
  have hc := eq_quad_zero adj false c d q lam h
  have hsum (u v : Fin n) (he : ordered adj u v) :
      (Finset.univ : Finset (Fin n)).sum (d u v) = 0 := by
    calc
      _ = (Finset.univ : Finset (Fin n)).sum (fun w =>
          (if w=u then d u v u else 0) + (if w=v then d u v v else 0)) := by
        apply Finset.sum_congr rfl
        intro w hw
        by_cases h₁ : w=u
        · subst w
          simp [ordered_ne he]
        · by_cases h₂ : w=v
          · subst w
            simp [Ne.symm (ordered_ne he)]
          · simp [h₁,h₂,dOutside u v w he h₁ h₂]
      _ = 0 := by simpa [Finset.sum_add_distrib] using dPair u v he
  let e : MvPolynomial (Fin n) R →+* R := eval (fun _ => 1)
  have hz : e (equation (ordered adj) false c d q) = 0 := by
    simp only [equation,map_add,map_sum]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0:R))
    · apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      by_cases he : ordered adj u v
      · rw [if_pos he]
        simp [e,hc u v he,hsum u v he]
      · rw [if_neg he]
        exact map_zero e
    · apply Finset.sum_eq_zero
      intro v hv
      simp [e]
  have hh := congrArg (fun p => e p) h
  rw [hz] at hh
  simpa [e] using hh.symm

theorem full_shape
    (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u)
    (triangle : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (unique : ∀ a b1 b2 c : Fin n, a ≠ c → adj a b1 = true → adj b1 c = true →
      adj a b2 = true → adj b2 c = true → b1 = b2)
    (affine : Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R)
    (lam : R) (h : equation (ordered adj) affine c d q = C lam) :
    lam = 0 ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = 0) ∧
      (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = 0) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = 0) ∧
      (∀ v : Fin n, q v + (Finset.univ : Finset (Fin n)).sum (fun u =>
        if u.val < v.val ∧ adj u v = true then d u v v
        else if v.val < u.val ∧ adj v u = true then d v u v
        else 0) = 0) := by
  have zero := equation_vanish (ordered adj) affine c d q lam h
  have dOutside (u v w : Fin n) (he : ordered adj u v) (hu : w≠u) (hv : w≠v) : d u v w=0 :=
    outside_coeff adj sym triangle unique c d q zero he hu hv
  have dPair (u v : Fin n) (he : ordered adj u v) : d u v u + d u v v = 0 :=
    paired_coeff adj c d q zero dOutside he
  refine ⟨?_, fun u v hu hv => eq_quad_zero adj affine c d q lam h u v ⟨hu,hv⟩,
    fun u v w hu hv => dOutside u v w ⟨hu,hv⟩,
    fun u v hu hv => dPair u v ⟨hu,hv⟩, ?_⟩
  · cases affine
    · exact homogeneous_constant adj c d q lam h dOutside dPair
    · exact affine_constant adj c d q lam h
  · intro v
    have hv := zero [v,v,v] (by simp)
    rwa [coef_cube adj c d q] at hv

end PEqualNP.Outside.L_lib_7382_aux

open PEqualNP.Outside.L_lib_7382_aux in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7382 :
  (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
      let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
      let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
      let F2 : MvPolynomial (Fin n) R :=
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
            if u.val < v.val ∧ adj u v = true then
              (C (c u v) +
                (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
              (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
            else (0 : MvPolynomial (Fin n) R))) +
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          C (q v) * (X v ^ (3 : ℕ) - X v))
      (F2 = C lam →
        lam = (0 : R) ∧
        (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R))) ∧
      ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R))) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) →
    (∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
      adj a b2 = true → adj b2 c0 = true → b1 = b2) →
    ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
      let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
      let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
      let F1 : MvPolynomial (Fin n) R :=
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
            if u.val < v.val ∧ adj u v = true then
              (C (c u v) +
                (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
              (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
            else (0 : MvPolynomial (Fin n) R))) +
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
      let F2 : MvPolynomial (Fin n) R :=
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
            if u.val < v.val ∧ adj u v = true then
              (C (c u v) +
                (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
              (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
            else (0 : MvPolynomial (Fin n) R))) +
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          C (q v) * (X v ^ (3 : ℕ) - X v))
      ((F1 = C lam →
        lam = (0 : R) ∧
        (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
        (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
        (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
        (∀ v : Fin n, q v +
          (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
            if u.val < v.val ∧ adj u v = true then d u v v
            else if v.val < u.val ∧ adj v u = true then d v u v
            else (0 : R)) = (0 : R))) ∧
       ((1 : R) ≠ (0 : R) → F1 ≠ (1 : MvPolynomial (Fin n) R))) ∧
      ((F2 = C lam →
        lam = (0 : R) ∧
        (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
        (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
        (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
        (∀ v : Fin n, q v +
          (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
            if u.val < v.val ∧ adj u v = true then d u v v
            else if v.val < u.val ∧ adj v u = true then d v u v
            else (0 : R)) = (0 : R))) ∧
       ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R)))) := by
  constructor
  · intro R hR n adj hloop hsym c d q lam
    constructor
    · intro h
      have hh : equation (ordered adj) true c d q = MvPolynomial.C lam := by
        simpa [equation, ordered] using h
      exact ⟨affine_constant adj c d q lam hh,
        fun u v hu hv => eq_quad_zero adj true c d q lam hh u v ⟨hu,hv⟩⟩
    · intro hn h
      have hh : equation (ordered adj) true c d q = MvPolynomial.C (1 : R) := by
        simpa [equation, ordered] using h
      exact hn (affine_constant adj c d q 1 hh)
  · intro R hR n adj hloop hsym ht hu c d q lam
    constructor
    · constructor
      · intro h
        have hh : equation (ordered adj) false c d q = MvPolynomial.C lam := by
          simpa [equation, ordered] using h
        exact full_shape adj hsym ht hu false c d q lam hh
      · intro hn h
        have hh : equation (ordered adj) false c d q = MvPolynomial.C (1 : R) := by
          simpa [equation, ordered] using h
        exact hn (full_shape adj hsym ht hu false c d q 1 hh).1
    · constructor
      · intro h
        have hh : equation (ordered adj) true c d q = MvPolynomial.C lam := by
          simpa [equation, ordered] using h
        exact full_shape adj hsym ht hu true c d q lam hh
      · intro hn h
        have hh : equation (ordered adj) true c d q = MvPolynomial.C (1 : R) := by
          simpa [equation, ordered] using h
        exact hn (full_shape adj hsym ht hu true c d q 1 hh).1
