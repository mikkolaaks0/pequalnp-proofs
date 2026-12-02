import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_gct_141

private noncomputable def f (x : ℝ) : ℝ :=
  (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) -
  (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13)

private lemma continuous_f : Continuous f := by
  unfold f
  fun_prop

private lemma inside {a b x : ℝ} (within : x ∈ Set.Icc a b) (zero : f x = 0)
    (ha : f a ≠ 0) (hb : f b ≠ 0) : a < x ∧ x < b := by
  have xa : x ≠ a := by
    intro eq
    exact ha (eq ▸ zero)
  have xb : x ≠ b := by
    intro eq
    exact hb (eq ▸ zero)
  exact ⟨lt_of_le_of_ne within.1 xa.symm, lt_of_le_of_ne within.2 xb⟩

private lemma root {a b : ℝ} (lt : a < b)
    (signs : (0 < f a ∧ f b < 0) ∨ (f a < 0 ∧ 0 < f b)) :
    ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  rcases signs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have between : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
    obtain ⟨x, hx, zero⟩ := intermediate_value_Icc' lt.le continuous_f.continuousOn between
    exact ⟨x, (inside hx zero (ne_of_gt ha) (ne_of_lt hb)).1,
      (inside hx zero (ne_of_gt ha) (ne_of_lt hb)).2, zero⟩
  · have between : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
    obtain ⟨x, hx, zero⟩ := intermediate_value_Icc lt.le continuous_f.continuousOn between
    exact ⟨x, (inside hx zero (ne_of_lt ha) (ne_of_gt hb)).1,
      (inside hx zero (ne_of_lt ha) (ne_of_gt hb)).2, zero⟩

private lemma certificate : ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0 := by
  classical
  have sign0 : 0 < f (1/2) := by norm_num [f]
  have sign1 : f (153/200) < 0 := by norm_num [f]
  have sign2 : 0 < f (71/80) := by norm_num [f]
  have sign3 : f (47/50) < 0 := by norm_num [f]
  have sign4 : 0 < f (403/400) := by norm_num [f]
  have sign5 : f (91/80) < 0 := by norm_num [f]
  have sign6 : 0 < f (231/200) := by norm_num [f]
  have sign7 : f (29/25) < 0 := by norm_num [f]
  obtain ⟨x0, lo0, hi0, zero0⟩ := root (a := 1/2) (b := 153/200)
    (by norm_num) (Or.inl ⟨sign0, sign1⟩)
  obtain ⟨x1, lo1, hi1, zero1⟩ := root (a := 153/200) (b := 71/80)
    (by norm_num) (Or.inr ⟨sign1, sign2⟩)
  obtain ⟨x2, lo2, hi2, zero2⟩ := root (a := 71/80) (b := 47/50)
    (by norm_num) (Or.inl ⟨sign2, sign3⟩)
  obtain ⟨x3, lo3, hi3, zero3⟩ := root (a := 47/50) (b := 403/400)
    (by norm_num) (Or.inr ⟨sign3, sign4⟩)
  obtain ⟨x4, lo4, hi4, zero4⟩ := root (a := 403/400) (b := 91/80)
    (by norm_num) (Or.inl ⟨sign4, sign5⟩)
  obtain ⟨x5, lo5, hi5, zero5⟩ := root (a := 91/80) (b := 231/200)
    (by norm_num) (Or.inr ⟨sign5, sign6⟩)
  obtain ⟨x6, lo6, hi6, zero6⟩ := root (a := 231/200) (b := 29/25)
    (by norm_num) (Or.inl ⟨sign6, sign7⟩)
  let setOfRoots : Finset ℝ := {x0, x1, x2, x3, x4, x5, x6}
  refine ⟨setOfRoots, ?_, ?_⟩
  · have ne01 : x0 ≠ x1 := by linarith only [hi0, lo1]
    have ne02 : x0 ≠ x2 := by linarith only [hi0, lo2]
    have ne03 : x0 ≠ x3 := by linarith only [hi0, lo3]
    have ne04 : x0 ≠ x4 := by linarith only [hi0, lo4]
    have ne05 : x0 ≠ x5 := by linarith only [hi0, lo5]
    have ne06 : x0 ≠ x6 := by linarith only [hi0, lo6]
    have ne12 : x1 ≠ x2 := by linarith only [hi1, lo2]
    have ne13 : x1 ≠ x3 := by linarith only [hi1, lo3]
    have ne14 : x1 ≠ x4 := by linarith only [hi1, lo4]
    have ne15 : x1 ≠ x5 := by linarith only [hi1, lo5]
    have ne16 : x1 ≠ x6 := by linarith only [hi1, lo6]
    have ne23 : x2 ≠ x3 := by linarith only [hi2, lo3]
    have ne24 : x2 ≠ x4 := by linarith only [hi2, lo4]
    have ne25 : x2 ≠ x5 := by linarith only [hi2, lo5]
    have ne26 : x2 ≠ x6 := by linarith only [hi2, lo6]
    have ne34 : x3 ≠ x4 := by linarith only [hi3, lo4]
    have ne35 : x3 ≠ x5 := by linarith only [hi3, lo5]
    have ne36 : x3 ≠ x6 := by linarith only [hi3, lo6]
    have ne45 : x4 ≠ x5 := by linarith only [hi4, lo5]
    have ne46 : x4 ≠ x6 := by linarith only [hi4, lo6]
    have ne56 : x5 ≠ x6 := by linarith only [hi5, lo6]
    simp [setOfRoots, ne01, ne02, ne03, ne04, ne05, ne06, ne12, ne13, ne14, ne15, ne16, ne23, ne24, ne25, ne26, ne34, ne35, ne36, ne45, ne46, ne56]
  · intro x member
    simp only [setOfRoots, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith only [lo0], zero0⟩
    · exact ⟨by linarith only [lo1], zero1⟩
    · exact ⟨by linarith only [lo2], zero2⟩
    · exact ⟨by linarith only [lo3], zero3⟩
    · exact ⟨by linarith only [lo4], zero4⟩
    · exact ⟨by linarith only [lo5], zero5⟩
    · exact ⟨by linarith only [lo6], zero6⟩

end PEqualNP.Outside.L_gct_141

theorem PEqualNP.Outside.L_gct_141 :
    ∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0 :=
  PEqualNP.Outside.L_gct_141.certificate
