import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_gct_194

private abbrev Quad := Fin 5 × Fin 5 × Fin 5 × Fin 5

private def choices : Fin 120 → Quad :=
  ![(0,1,2,3), (0,1,2,4), (0,1,3,2), (0,1,3,4), (0,1,4,2), (0,1,4,3), (0,2,1,3), (0,2,1,4), (0,2,3,1), (0,2,3,4),
    (0,2,4,1), (0,2,4,3), (0,3,1,2), (0,3,1,4), (0,3,2,1), (0,3,2,4), (0,3,4,1), (0,3,4,2), (0,4,1,2), (0,4,1,3),
    (0,4,2,1), (0,4,2,3), (0,4,3,1), (0,4,3,2), (1,0,2,3), (1,0,2,4), (1,0,3,2), (1,0,3,4), (1,0,4,2), (1,0,4,3),
    (1,2,0,3), (1,2,0,4), (1,2,3,0), (1,2,3,4), (1,2,4,0), (1,2,4,3), (1,3,0,2), (1,3,0,4), (1,3,2,0), (1,3,2,4),
    (1,3,4,0), (1,3,4,2), (1,4,0,2), (1,4,0,3), (1,4,2,0), (1,4,2,3), (1,4,3,0), (1,4,3,2), (2,0,1,3), (2,0,1,4),
    (2,0,3,1), (2,0,3,4), (2,0,4,1), (2,0,4,3), (2,1,0,3), (2,1,0,4), (2,1,3,0), (2,1,3,4), (2,1,4,0), (2,1,4,3),
    (2,3,0,1), (2,3,0,4), (2,3,1,0), (2,3,1,4), (2,3,4,0), (2,3,4,1), (2,4,0,1), (2,4,0,3), (2,4,1,0), (2,4,1,3),
    (2,4,3,0), (2,4,3,1), (3,0,1,2), (3,0,1,4), (3,0,2,1), (3,0,2,4), (3,0,4,1), (3,0,4,2), (3,1,0,2), (3,1,0,4),
    (3,1,2,0), (3,1,2,4), (3,1,4,0), (3,1,4,2), (3,2,0,1), (3,2,0,4), (3,2,1,0), (3,2,1,4), (3,2,4,0), (3,2,4,1),
    (3,4,0,1), (3,4,0,2), (3,4,1,0), (3,4,1,2), (3,4,2,0), (3,4,2,1), (4,0,1,2), (4,0,1,3), (4,0,2,1), (4,0,2,3),
    (4,0,3,1), (4,0,3,2), (4,1,0,2), (4,1,0,3), (4,1,2,0), (4,1,2,3), (4,1,3,0), (4,1,3,2), (4,2,0,1), (4,2,0,3),
    (4,2,1,0), (4,2,1,3), (4,2,3,0), (4,2,3,1), (4,3,0,1), (4,3,0,2), (4,3,1,0), (4,3,1,2), (4,3,2,0), (4,3,2,1)]

private def atColumn (quad : Quad) : Fin 4 → Fin 5 :=
  ![quad.1, quad.2.1, quad.2.2.1, quad.2.2.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma distinct_rows : ∀ (k : Fin 120) (i j : Fin 4),
    atColumn (choices k) i = atColumn (choices k) j → i = j := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma distinct_choices : ∀ (i j : Fin 120), choices i = choices j → i = j := by
  decide +kernel

private def chosen (i : Fin 120) : Fin 4 ↪ Fin 5 :=
  ⟨atColumn (choices i), distinct_rows i⟩

private lemma chosen_injective : Function.Injective chosen := by
  intro i j eq
  have different := congrArg (fun f : Fin 4 ↪ Fin 5 => (f 0, f 1, f 2, f 3)) eq
  change choices i = choices j at different
  exact distinct_choices _ _ different

private noncomputable def enumeration : Fin 120 ≃ (Fin 4 ↪ Fin 5) :=
  Equiv.ofBijective chosen ((Fintype.bijective_iff_injective_and_card chosen).2
    ⟨chosen_injective, by norm_num [Fintype.card_embedding_eq, Nat.descFactorial_succ]⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma expand (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, F (f 0).val (f 1).val (f 2).val (f 3).val) =
    F 0 1 2 3 + (
    F 0 1 2 4 + (
    F 0 1 3 2 + (
    F 0 1 3 4 + (
    F 0 1 4 2 + (
    F 0 1 4 3 + (
    F 0 2 1 3 + (
    F 0 2 1 4 + (
    F 0 2 3 1 + (
    F 0 2 3 4 + (
    F 0 2 4 1 + (
    F 0 2 4 3 + (
    F 0 3 1 2 + (
    F 0 3 1 4 + (
    F 0 3 2 1 + (
    F 0 3 2 4 + (
    F 0 3 4 1 + (
    F 0 3 4 2 + (
    F 0 4 1 2 + (
    F 0 4 1 3 + (
    F 0 4 2 1 + (
    F 0 4 2 3 + (
    F 0 4 3 1 + (
    F 0 4 3 2 + (
    F 1 0 2 3 + (
    F 1 0 2 4 + (
    F 1 0 3 2 + (
    F 1 0 3 4 + (
    F 1 0 4 2 + (
    F 1 0 4 3 + (
    F 1 2 0 3 + (
    F 1 2 0 4 + (
    F 1 2 3 0 + (
    F 1 2 3 4 + (
    F 1 2 4 0 + (
    F 1 2 4 3 + (
    F 1 3 0 2 + (
    F 1 3 0 4 + (
    F 1 3 2 0 + (
    F 1 3 2 4 + (
    F 1 3 4 0 + (
    F 1 3 4 2 + (
    F 1 4 0 2 + (
    F 1 4 0 3 + (
    F 1 4 2 0 + (
    F 1 4 2 3 + (
    F 1 4 3 0 + (
    F 1 4 3 2 + (
    F 2 0 1 3 + (
    F 2 0 1 4 + (
    F 2 0 3 1 + (
    F 2 0 3 4 + (
    F 2 0 4 1 + (
    F 2 0 4 3 + (
    F 2 1 0 3 + (
    F 2 1 0 4 + (
    F 2 1 3 0 + (
    F 2 1 3 4 + (
    F 2 1 4 0 + (
    F 2 1 4 3 + (
    F 2 3 0 1 + (
    F 2 3 0 4 + (
    F 2 3 1 0 + (
    F 2 3 1 4 + (
    F 2 3 4 0 + (
    F 2 3 4 1 + (
    F 2 4 0 1 + (
    F 2 4 0 3 + (
    F 2 4 1 0 + (
    F 2 4 1 3 + (
    F 2 4 3 0 + (
    F 2 4 3 1 + (
    F 3 0 1 2 + (
    F 3 0 1 4 + (
    F 3 0 2 1 + (
    F 3 0 2 4 + (
    F 3 0 4 1 + (
    F 3 0 4 2 + (
    F 3 1 0 2 + (
    F 3 1 0 4 + (
    F 3 1 2 0 + (
    F 3 1 2 4 + (
    F 3 1 4 0 + (
    F 3 1 4 2 + (
    F 3 2 0 1 + (
    F 3 2 0 4 + (
    F 3 2 1 0 + (
    F 3 2 1 4 + (
    F 3 2 4 0 + (
    F 3 2 4 1 + (
    F 3 4 0 1 + (
    F 3 4 0 2 + (
    F 3 4 1 0 + (
    F 3 4 1 2 + (
    F 3 4 2 0 + (
    F 3 4 2 1 + (
    F 4 0 1 2 + (
    F 4 0 1 3 + (
    F 4 0 2 1 + (
    F 4 0 2 3 + (
    F 4 0 3 1 + (
    F 4 0 3 2 + (
    F 4 1 0 2 + (
    F 4 1 0 3 + (
    F 4 1 2 0 + (
    F 4 1 2 3 + (
    F 4 1 3 0 + (
    F 4 1 3 2 + (
    F 4 2 0 1 + (
    F 4 2 0 3 + (
    F 4 2 1 0 + (
    F 4 2 1 3 + (
    F 4 2 3 0 + (
    F 4 2 3 1 + (
    F 4 3 0 1 + (
    F 4 3 0 2 + (
    F 4 3 1 0 + (
    F 4 3 1 2 + (
    F 4 3 2 0 + (
    F 4 3 2 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [← Equiv.sum_comp enumeration]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl

private noncomputable def term (c d : ℂ) (j : Fin 4) (i : ℕ) : ℂ :=
  1 + (if i = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0)
    else c * (if j.val = i then 1 else if j.val = (i + 1) % 4 then Complex.I
      else if j.val = (i + 2) % 4 then -Complex.I else -1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma exact_sum (c d : ℂ) :
    (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, term c d j (f j).val) = 120 := by
  simp only [Fin.prod_univ_four]
  rw [expand (fun a b f g => term c d 0 a * term c d 1 b * term c d 2 f * term c d 3 g)]
  norm_num [term]
  linear_combination (2*c^4*Complex.I^2 - 8*c^4*Complex.I + 2*c^4 + 24*c^2) * Complex.I_sq

end PEqualNP.Outside.L_gct_194

theorem PEqualNP.Outside.L_gct_194 :
    ∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120 :=
  PEqualNP.Outside.L_gct_194.exact_sum
