import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- The support-weight reduction follows the method of L-lib-7377.
-- The length-six chord case handles the additional cycles allowed here.

namespace PEqualNP.Outside.L_lib_7383_aux

open scoped BigOperators

def divergence {n m : ℕ} (src dst : Fin m → Fin n) (z : Fin m → ℤ) (v : Fin n) : ℤ :=
  ∑ e, ((if src e = v then z e else 0) - (if dst e = v then z e else 0))

theorem summationByParts {n m : ℕ} (src dst : Fin m → Fin n) (z : Fin m → ℤ)
    (c : Fin n → ℤ) :
    (∑ e, z e * (c (src e) - c (dst e))) = ∑ v, c v * divergence src dst z v := by
  classical
  simp only [divergence, Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp [mul_ite, Finset.sum_sub_distrib, Finset.sum_ite_eq', mul_comm]

theorem signedPairing {n m : ℕ} (src dst : Fin m → Fin n) (z : Fin m → ℤ)
    (hz : ∀ v, (3 : ℤ) ∣ divergence src dst z v)
    (hodd : ¬ (2 : ℤ) ∣ (∑ e, z e))
    (c : Fin n → ℤ) (s : Fin m → ℤ)
    (hsgn : ∀ e, s e = 1 ∨ s e = -1)
    (hmod : ∀ e, (3 : ℤ) ∣ s e - (c (src e) - c (dst e))) :
    let dot : ℤ := ∑ e, z e * s e
    (3 : ℤ) ∣ dot ∧ ¬ (2 : ℤ) ∣ dot ∧ ∀ t : ℕ, (9 : ℤ)^t ≤ dot^(2*t) := by
  classical
  dsimp only
  let d : ℤ := ∑ e, z e * s e
  have hdiv : (3 : ℤ) ∣ d := by
    have he : (3 : ℤ) ∣ (∑ e, z e * (s e - (c (src e) - c (dst e)))) :=
      Finset.dvd_sum fun e _ => dvd_mul_of_dvd_right (hmod e) _
    have hp : (3 : ℤ) ∣ (∑ v, c v * divergence src dst z v) :=
      Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (hz v) _
    simp only [mul_sub, Finset.sum_sub_distrib] at he
    have pair : (∑ e, z e * c (src e)) - (∑ e, z e * c (dst e)) =
        ∑ v, c v * divergence src dst z v := by
      simpa only [mul_sub,Finset.sum_sub_distrib] using summationByParts src dst z c
    rw [pair] at he
    simpa [d] using dvd_add he hp
  have ho : ¬ (2 : ℤ) ∣ d := by
    intro hd
    have hdiff : (2 : ℤ) ∣ (∑ e, (z e * s e - z e)) := by
      apply Finset.dvd_sum
      intro e _
      rcases hsgn e with he | he
      · simp [he]
      · refine ⟨-z e, ?_⟩
        rw [he]
        ring
    apply hodd
    simp only [Finset.sum_sub_distrib] at hdiff
    convert dvd_sub hd hdiff using 1 <;> dsimp only [d] <;> ring
  refine ⟨hdiv, ho, ?_⟩
  have hsquare : (9 : ℤ) ≤ d^2 := by
    obtain ⟨q,hq⟩ := hdiv
    have hne : d ≠ 0 := by
      intro e
      apply ho
      simp [e]
    have sides : d ≤ -3 ∨ 3 ≤ d := by omega
    rcases sides with hs | hs
    · nlinarith [sq_nonneg (d+3)]
    · nlinarith [sq_nonneg (d-3)]
  intro t
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hsquare t

def sign (b : Bool) : ℚ := if b then 1 else -1

def flip {m : ℕ} (e : Fin m) (s : Fin m → Bool) : Fin m → Bool :=
  fun j => if j = e then !(s j) else s j

theorem flipInvolutive {m : ℕ} (e : Fin m) : Function.Involutive (flip e) := by
  intro s
  funext j
  by_cases h : j = e <;> simp [flip,h]

theorem signNeg (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

theorem signSq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem signOrthogonal {m : ℕ} (e f : Fin m) :
    (∑ s : Fin m → Bool, sign (s e) * sign (s f)) = if e = f then (2 : ℚ)^m else 0 := by
  classical
  by_cases h : e = f
  · subst f
    simp [signSq, Fintype.card_fun]
  · simp only [h, ite_false]
    let σ : Equiv.Perm (Fin m → Bool) := ⟨flip e,flip e,flipInvolutive e,flipInvolutive e⟩
    have hh := Equiv.sum_comp σ (fun s : Fin m → Bool => sign (s e) * sign (s f))
    change (∑ s : Fin m → Bool, sign (flip e s e) * sign (flip e s f)) = _ at hh
    have first (s : Fin m → Bool) : flip e s e = !(s e) := by simp [flip]
    have second (s : Fin m → Bool) : flip e s f = s f := by simp [flip, Ne.symm h]
    simp only [first, second, signNeg, neg_mul, Finset.sum_neg_distrib] at hh
    linarith

theorem averageSignSquare {m : ℕ} (a : Fin m → ℚ) :
    (∑ s : Fin m → Bool, (∑ e, a e * sign (s e))^2) =
      (2 : ℚ)^m * ∑ e, a e*a e := by
  classical
  calc
    _ = ∑ e : Fin m, ∑ f : Fin m, (a e*a f)*(∑ s : Fin m → Bool, sign (s e)*sign (s f)) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      simp_rw [signOrthogonal, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

def nextFin (k : ℕ) (i : Fin (k+1)) : Fin (k+1) :=
  ⟨(i.val+1) % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩

def noCycleOf {V : Type*} (A : V → V → Prop) (k : ℕ) : Prop :=
  ∀ (p : Fin (k+1) → V), Function.Injective p → ¬ ∀ i, A (p i) (p (nextFin k i))

theorem cycleIndices {V : Type*} {G : SimpleGraph V} {v : V} {walk : G.Walk v v}
    (hc : walk.IsCycle) (k : ℕ) (h : walk.length = k+1) :
    ∃ p : Fin (k+1) → V, Function.Injective p ∧ ∀ i, G.Adj (p i) (p (nextFin k i)) := by
  refine ⟨fun i => walk.getVert i.val, ?_, ?_⟩
  · intro a b hab
    apply Fin.ext
    have ha : a.val ≤ walk.length-1 := by have := a.isLt; omega
    have hb : b.val ≤ walk.length-1 := by have := b.isLt; omega
    exact hc.getVert_injOn' ha hb hab
  · intro i
    have hi : i.val < walk.length := by simpa [h] using i.isLt
    have edge := walk.adj_getVert_succ hi
    change G.Adj (walk.getVert i.val) (walk.getVert ((i.val+1)%(k+1)))
    by_cases small : i.val+1 < k+1
    · simpa [Nat.mod_eq_of_lt small] using edge
    · have eq : i.val+1 = k+1 := by have := i.isLt; omega
      rw [eq, Nat.mod_self]
      have hk : walk.getVert (k+1) = v := (congrArg walk.getVert h.symm).trans walk.getVert_length
      rw [eq, hk] at edge
      simpa using edge

def cycleOrChord (a b u v : Fin 6) : Prop :=
  v = nextFin 5 u ∨ u = nextFin 5 v ∨ (u=a ∧ v=b) ∨ (u=b ∧ v=a)

theorem shortChord : ∀ a b : Fin 6, a ≠ b → b ≠ nextFin 5 a → a ≠ nextFin 5 b →
    (∃ p : Fin 3 → Fin 6, Function.Injective p ∧ ∀ i, cycleOrChord a b (p i) (p (nextFin 2 i))) ∨
    (∃ p : Fin 4 → Fin 6, Function.Injective p ∧ ∀ i, cycleOrChord a b (p i) (p (nextFin 3 i))) := by
  unfold cycleOrChord
  decide +kernel

theorem cycleEdgesDistinct : ∀ a b : Fin 6,
    (a = b ∧ nextFin 5 a = nextFin 5 b) ∨ (a = nextFin 5 b ∧ nextFin 5 a = b) → a = b := by
  decide +kernel

open scoped Sym2 in
theorem noSeventhEdge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, 2 ≤ G.degree v) (bad3 : noCycleOf G.Adj 2) (bad4 : noCycleOf G.Adj 3)
    (p : Fin 6 → V) (hp : Function.Injective p)
    (hcy : ∀ i, G.Adj (p i) (p (nextFin 5 i))) : G.edgeFinset.card ≠ 7 := by
  classical
  intro seven
  let step : Fin 6 → Sym2 V := fun i => s(p i, p (nextFin 5 i))
  let cycle : Finset (Sym2 V) := Finset.univ.image step
  have stepInj : Function.Injective step := by
    intro a b h
    apply cycleEdgesDistinct a b
    change s(p a, p (nextFin 5 a)) = s(p b, p (nextFin 5 b)) at h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨hp h1,hp h2⟩
    · exact Or.inr ⟨hp h1,hp h2⟩
  have csix : cycle.card = 6 := by simp [cycle, Finset.card_image_of_injective _ stepInj]
  have sub : cycle ⊆ G.edgeFinset := by
    intro edge h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact SimpleGraph.mem_edgeFinset.mpr (hcy i)
  have restcard : (G.edgeFinset \ cycle).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub,seven,csix]
  obtain ⟨newEdge, hnew⟩ := Finset.card_eq_one.mp restcard
  have every (edge : Sym2 V) (hEdge : edge ∈ G.edgeFinset) (out : edge ∉ cycle) : edge = newEdge := by
    have mem : edge ∈ G.edgeFinset \ cycle := Finset.mem_sdiff.mpr ⟨hEdge,out⟩
    simpa [hnew] using mem
  have inside (v : V) : v ∈ Set.range p := by
    by_contra hv
    have many : 1 < (G.neighborFinset v).card := deg v
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp many
    have outside (w : V) : s(v,w) ∉ cycle := by
      intro hw
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hw
      change s(p i,p (nextFin 5 i)) = s(v,w) at hi
      rcases Sym2.eq_iff.mp hi with ⟨h1,_⟩ | ⟨_,h2⟩
      · exact hv ⟨i,h1⟩
      · exact hv ⟨nextFin 5 i,h2⟩
    have ea : s(v,a) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset v a).mp ha)
    have eb : s(v,b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((G.mem_neighborFinset v b).mp hb)
    rcases Sym2.eq_iff.mp ((every _ ea (outside a)).trans (every _ eb (outside b)).symm) with h | h
    · exact hab h.2
    · exact hab (h.2.trans h.1)
  have hEdge : newEdge ∈ G.edgeFinset \ cycle := by simp [hnew]
  revert hEdge
  refine Sym2.inductionOn newEdge ?_
  intro u v huv
  have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp huv).1
  have hOut : s(u,v) ∉ cycle := (Finset.mem_sdiff.mp huv).2
  obtain ⟨a,rfl⟩ := inside u
  obtain ⟨b,rfl⟩ := inside v
  have hne : a ≠ b := fun he => hadj.ne (congrArg p he)
  have hn1 : b ≠ nextFin 5 a := by
    intro h
    apply hOut
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _, by simp [step,h]⟩
  have hn2 : a ≠ nextFin 5 b := by
    intro h
    apply hOut
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _, by simp [step,h,Sym2.eq_swap]⟩
  have extend (x y : Fin 6) (h : cycleOrChord a b x y) : G.Adj (p x) (p y) := by
    rcases h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hcy x
    · exact (hcy y).symm
    · exact hadj
    · exact hadj.symm
  rcases shortChord a b hne hn1 hn2 with ⟨f,hf,hfAdj⟩ | ⟨f,hf,hfAdj⟩
  · exact bad3 (p ∘ f) (hp.comp hf) (fun i => extend _ _ (hfAdj i))
  · exact bad4 (p ∘ f) (hp.comp hf) (fun i => extend _ _ (hfAdj i))

theorem shortSupportBounds {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, 2 ≤ G.degree v)
    (h2 : noCycleOf G.Adj 2) (h3 : noCycleOf G.Adj 3) (h4 : noCycleOf G.Adj 4)
    (h6 : noCycleOf G.Adj 6) : 6 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≠ 7 := by
  classical
  have hsum : 2 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa [mul_comm] using Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hdeg v)
  have hcard : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
    omega
  obtain ⟨v,p,hp⟩ := G.exists_isCycle_of_card_le hcard
  have hl := hp.isTrail.length_le_card_edgeFinset
  have lo := hp.three_le_length
  have not3 : p.length ≠ 3 := fun h => by
    obtain ⟨f,hi,ha⟩ := cycleIndices hp 2 h
    exact h2 f hi ha
  have not4 : p.length ≠ 4 := fun h => by
    obtain ⟨f,hi,ha⟩ := cycleIndices hp 3 h
    exact h3 f hi ha
  have not5 : p.length ≠ 5 := fun h => by
    obtain ⟨f,hi,ha⟩ := cycleIndices hp 4 h
    exact h4 f hi ha
  have not7 : p.length ≠ 7 := fun h => by
    obtain ⟨f,hi,ha⟩ := cycleIndices hp 6 h
    exact h6 f hi ha
  refine ⟨by omega, ?_⟩
  intro seven
  obtain ⟨f,hi,ha⟩ := cycleIndices hp 5 (show p.length=6 by omega)
  exact noSeventhEdge G hdeg h2 h3 f hi ha seven

def activeGraph {n m : ℕ} (src dst : Fin m → Fin n) (hloop : ∀ e, src e ≠ dst e)
    (z : Fin m → ℤ) : SimpleGraph (Fin n) where
  Adj u v := ∃ e, z e ≠ 0 ∧ ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))
  symm := by
    constructor
    intro u v h
    obtain ⟨e,he,huv⟩ := h
    exact ⟨e,he,Or.comm.mp huv⟩
  loopless := by
    constructor
    intro v h
    obtain ⟨e,_,h | h⟩ := h
    all_goals exact hloop e (h.1.trans h.2.symm)

open scoped Sym2 in
theorem edgeCount {n m : ℕ} (src dst : Fin m → Fin n) (hloop : ∀ e, src e ≠ dst e)
    (unique : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
      (src e = dst f ∧ dst e = src f) → e = f)
    (z : Fin m → ℤ) :
    letI : DecidableRel (activeGraph src dst hloop z).Adj := Classical.decRel _
    (activeGraph src dst hloop z).edgeFinset.card = (Finset.univ.filter (fun e => z e ≠ 0)).card := by
  classical
  let G := activeGraph src dst hloop z
  let S := Finset.univ.filter (fun e => z e ≠ 0)
  let ends : Fin m → Sym2 (Fin n) := fun e => s(src e, dst e)
  have inj : Function.Injective ends := fun e f h => unique e f (Sym2.eq_iff.mp h)
  have eq : G.edgeFinset = S.image ends := by
    ext t
    refine Sym2.inductionOn t ?_
    intro u v
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
    change (∃ e, z e ≠ 0 ∧ ((src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))) ↔ _
    simp [S, ends, Sym2.eq_iff]
  change G.edgeFinset.card = S.card
  rw [eq, Finset.card_image_of_injective S inj]

theorem minimumDegree {n m : ℕ} (src dst : Fin m → Fin n) (hloop : ∀ e, src e ≠ dst e)
    (unique : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
      (src e = dst f ∧ dst e = src f) → e = f)
    (z : Fin m → ℤ) (small : ∀ e, -3 < z e ∧ z e < 3)
    (hdiv : ∀ v, (3 : ℤ) ∣ divergence src dst z v) :
    letI : DecidableRel (activeGraph src dst hloop z).Adj := Classical.decRel _
    ∀ v ∈ (activeGraph src dst hloop z).support, 2 ≤ (activeGraph src dst hloop z).degree v := by
  classical
  let G := activeGraph src dst hloop z
  change ∀ v ∈ G.support, 2 ≤ G.degree v
  intro v hv
  by_contra! h
  have pos := (G.degree_pos_iff_mem_support v).mpr hv
  have card : (G.neighborFinset v).card = 1 := by
    change (G.neighborFinset v).card < 2 at h
    change 0 < (G.neighborFinset v).card at pos
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp card
  have adj : G.Adj v w := (G.mem_neighborFinset v w).mp (by simp [hw])
  obtain ⟨e, he, hj⟩ := adj
  have uniq (f : Fin m) (hf : z f ≠ 0)
      (hfv : src f = v ∨ dst f = v) : f = e := by
    have hpair : (src f = v ∧ dst f = w) ∨ (src f = w ∧ dst f = v) := by
      rcases hfv with hfs | hfd
      · have fn : dst f ∈ G.neighborFinset v := (G.mem_neighborFinset v (dst f)).mpr
          ⟨f,hf,Or.inl ⟨hfs,rfl⟩⟩
        exact Or.inl ⟨hfs, by simpa [hw] using fn⟩
      · have fn : src f ∈ G.neighborFinset v := (G.mem_neighborFinset v (src f)).mpr
          ⟨f,hf,Or.inr ⟨rfl,hfd⟩⟩
        exact Or.inr ⟨by simpa [hw] using fn,hfd⟩
    apply unique f e
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hj with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · exact Or.inl ⟨ha.trans hc.symm,hb.trans hd.symm⟩
    · exact Or.inr ⟨ha.trans hd.symm,hb.trans hc.symm⟩
    · exact Or.inr ⟨ha.trans hd.symm,hb.trans hc.symm⟩
    · exact Or.inl ⟨ha.trans hc.symm,hb.trans hd.symm⟩
  let term (j : Fin m) := (if src j = v then z j else 0) - (if dst j = v then z j else 0)
  have drop : (∑ e, term e) = term e := by
    apply Finset.sum_eq_single e
    · intro f _ hne
      by_cases hz : z f = 0
      · simp [term,hz]
      · have hs : src f ≠ v := fun q => hne (uniq f hz (.inl q))
        have hd : dst f ≠ v := fun q => hne (uniq f hz (.inr q))
        simp [term,hs,hd]
    · simp
  have dvd : (3 : ℤ) ∣ term e := by
    rw [← drop]
    exact hdiv v
  have hdvd : (3 : ℤ) ∣ z e := by
    rcases hj with ⟨qs,_⟩ | ⟨_,qd⟩
    · have hnot : dst e ≠ v := fun q => hloop e (qs.trans q.symm)
      simpa [term,qs,hnot] using dvd
    · have hnot : src e ≠ v := fun q => hloop e (q.trans qd.symm)
      simpa [term,hnot,qd] using dvd
  have bound := small e
  omega

-- The original directed edge orientation is retained only for the divergence.
theorem squaredNorm {n m : ℕ} (src dst : Fin m → Fin n) (hloop : ∀ e, src e ≠ dst e)
    (unique : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
      (src e = dst f ∧ dst e = src f) → e = f)
    (bad3 : noCycleOf (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 2)
    (bad4 : noCycleOf (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 3)
    (bad5 : noCycleOf (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 4)
    (bad7 : noCycleOf (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) 6)
    (z : Fin m → ℤ) (hdiv : ∀ v, (3 : ℤ) ∣ divergence src dst z v)
    (hodd : ¬ ((2 : ℤ) ∣ ∑ e, z e)) : (9 : ℤ) ≤ ∑ e, (z e)^2 := by
  classical
  by_contra! hnorm
  let S := Finset.univ.filter (fun e => z e ≠ 0)
  have mem (e : Fin m) : e ∈ S ↔ z e ≠ 0 := by simp [S]
  have nonempty : S.Nonempty := by
    by_contra he
    have zz : ∀ e, z e = 0 := fun e => not_not.mp fun hz => he ⟨e,(mem e).mpr hz⟩
    exact hodd (by simp [zz])
  have small : ∀ e, -3 < z e ∧ z e < 3 := by
    intro e
    have le : z e ^ 2 ≤ ∑ f, z f ^ 2 :=
      Finset.single_le_sum (fun f _ => sq_nonneg (z f)) (Finset.mem_univ e)
    exact abs_lt_of_sq_lt_sq' (lt_of_le_of_lt le hnorm) (by decide : (0 : ℤ) ≤ 3)
  let G := activeGraph src dst hloop z
  let H := G.induce G.support
  letI : Nonempty G.support := by
    obtain ⟨e,he⟩ := nonempty
    exact ⟨⟨src e, (G.mem_support).mpr ⟨dst e,e,(mem e).mp he,.inl ⟨rfl,rfl⟩⟩⟩⟩
  have deg : ∀ v : G.support, 2 ≤ H.degree v := by
    intro v
    rw [SimpleGraph.degree_induce_support]
    exact minimumDegree src dst hloop unique z small hdiv v.val v.prop
  have inherit (k : ℕ)
      (h : noCycleOf (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) k) :
      noCycleOf H.Adj k := by
    intro f hi hf
    apply h (Subtype.val ∘ f) (Subtype.val_injective.comp hi)
    intro i
    obtain ⟨e,_,he⟩ := hf i
    exact ⟨e,he⟩
  have bounds := shortSupportBounds H deg (inherit 2 bad3) (inherit 3 bad4)
    (inherit 4 bad5) (inherit 6 bad7)
  rw [SimpleGraph.card_edgeFinset_induce_support] at bounds
  have hcount : G.edgeFinset.card = S.card := edgeCount src dst hloop unique z
  rw [hcount] at bounds
  have hsquares : (∑ e ∈ S, (z e)^2) = ∑ e, (z e)^2 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro e _ hn
    have zero := not_not.mp fun p => hn ((mem e).mpr p)
    simp [zero]
  have exclude (e : Fin m) (he : z e = 2 ∨ z e = -2) : False := by
    have yes : z e ≠ 0 := by rcases he with he | he <;> omega
    have larger : (S.card : ℤ)+3 ≤ ∑ e, (z e)^2 := by
      rw [← hsquares]
      calc
        _ = ∑ f ∈ S, ((1 : ℤ) + if f=e then 3 else 0) := by
          simp [Finset.sum_add_distrib,(mem e).mpr yes]
        _ ≤ _ := Finset.sum_le_sum fun f hf => by
          by_cases h : f=e
          · subst f
            rcases he with he | he <;> norm_num [he]
          · have positive := sq_pos_of_ne_zero ((mem f).mp hf)
            rw [if_neg h,add_zero]
            omega
    omega
  have big (e : Fin m) : z e ≠ 2 ∧ z e ≠ -2 :=
    ⟨fun h => exclude e (.inl h),fun h => exclude e (.inr h)⟩
  have normeq : (∑ e, (z e)^2) = (S.card : ℤ) := by
    rw [← hsquares]
    calc
      _ = ∑ e ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun e he => by
        have hb := small e
        have hbig := big e
        have hn := (mem e).mp he
        have sign : z e = 1 ∨ z e = -1 := by omega
        rcases sign with sg | sg <;> norm_num [sg]
      _ = _ := by simp
  have parity : (2 : ℤ) ∣ (∑ e, (z e)^2) - ∑ e, z e := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro e _
    have hp := Int.sq_emod_two (z e)
    omega
  omega

def momentMatrix {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of (fun e f => ∑ i, α i * (Z i e : ℚ) * (Z i f : ℚ))

def signEnergy {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ)
    (s : Fin m → Bool) : ℚ :=
  ∑ i, α i * (∑ e, (Z i e : ℚ) * sign (s e)) ^ (2 : ℕ)

theorem momentBounds {m k : ℕ} (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ)
    (hα : ∀ i, 0 ≤ α i) (hZ : ∀ i, (9 : ℤ) ≤ ∑ e, Z i e * Z i e) :
    let M := momentMatrix α Z
    let E := signEnergy α Z
    let t : ℚ := 9 * ∑ i, α i
    t ≤ (∑ e, M e e) ∧
    (∀ L : ℚ, (∀ x : Fin m → ℚ,
      (∑ e, ∑ f, x e * M e f * x f) ≤ L * (∑ e, x e * x e)) → t ≤ (m : ℚ) * L) ∧
    ((2 : ℚ)^m * t ≤ ∑ s, E s) ∧ (∃ s, t ≤ E s) := by
  classical
  let M := momentMatrix α Z
  let E := signEnergy α Z
  let t : ℚ := 9 * ∑ i, α i
  change t ≤ (∑ e, M e e) ∧ _
  have tr : t ≤ ∑ e, M e e := by
    change 9 * (∑ i, α i) ≤ ∑ e, ∑ i, α i * (Z i e : ℚ) * (Z i e : ℚ)
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have hn : (9 : ℚ) ≤ ∑ e, (Z i e : ℚ) * (Z i e : ℚ) := by exact_mod_cast hZ i
    calc
      9 * α i ≤ α i * (∑ e, (Z i e : ℚ) * (Z i e : ℚ)) := by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hn (hα i)
      _ = _ := by simp [Finset.mul_sum,mul_assoc]
  have avg : (∑ s, E s) = (2 : ℚ)^m * (∑ e, M e e) := by
    calc
      _ = ∑ i, α i * (∑ s : Fin m → Bool, (∑ e, (Z i e : ℚ)*sign (s e))^2) := by
        simp only [E, signEnergy, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ i, α i * ((2 : ℚ)^m * ∑ e, (Z i e : ℚ)*(Z i e : ℚ)) := by
        simp_rw [averageSignSquare]
      _ = _ := by
        simp only [M,momentMatrix,Matrix.of_apply]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro e _
        ring
  have scaled : (2 : ℚ)^m * t ≤ (∑ s, E s) := by
    rw [avg]
    exact mul_le_mul_of_nonneg_left tr (by positivity)
  refine ⟨tr, ?_, scaled, ?_⟩
  · intro L bound
    have d (e : Fin m) : M e e ≤ L := by
      let x : Fin m → ℚ := fun f => if f=e then 1 else 0
      have h := bound x
      simpa [x,ite_mul,mul_ite,Finset.sum_ite_eq'] using h
    have finish : (∑ e, M e e) ≤ ∑ _ : Fin m, L := Finset.sum_le_sum fun e _ => d e
    exact tr.trans (by simpa [nsmul_eq_mul] using finish)
  · by_contra! h
    have drop : (∑ s : Fin m → Bool, E s) < ∑ _ : Fin m → Bool, t :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => false,Finset.mem_univ _⟩ (fun s _ => h s)
    have right : (∑ _ : Fin m → Bool, t) = (2 : ℚ)^m * t := by
      simp [Fintype.card_fun, nsmul_eq_mul]
    rw [right] at drop
    exact (not_lt_of_ge scaled) drop

end PEqualNP.Outside.L_lib_7383_aux


open PEqualNP.Outside.L_lib_7383_aux in
theorem PEqualNP.Outside.L_lib_7383 :
  (∀ (n m : ℕ) (src dst : Fin m → Fin n) (z : Fin m → ℤ),
  (∀ v : Fin n, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
      (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) →
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e)) →
  ∀ (c : Fin n → ℤ) (s : Fin m → ℤ),
    (∀ e : Fin m, s e = (1 : ℤ) ∨ s e = (-1 : ℤ)) →
    (∀ e : Fin m, (3 : ℤ) ∣ (s e - (c (src e) - c (dst e)))) →
    let dot : ℤ := (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * s e)
    (3 : ℤ) ∣ dot ∧ ¬ ((2 : ℤ) ∣ dot) ∧
    (∀ t : ℕ, (9 : ℤ) ^ t ≤ dot ^ (2 * t))) ∧
(∀ (n m : ℕ) (src dst : Fin m → Fin n),
  (∀ e : Fin m, src e ≠ dst e) →
  (∀ e f : Fin m,
    (src e = src f ∧ dst e = dst f) ∨ (src e = dst f ∧ dst e = src f) → e = f) →
  let adj (u v : Fin n) : Prop :=
    ∃ e : Fin m, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  let noCyc (k : ℕ) : Prop :=
    ∀ (p : Fin (k + 1) → Fin n), Function.Injective p →
      ¬ (∀ i : Fin (k + 1),
        adj (p i) (p ⟨(i.val + 1) % (k + 1), Nat.mod_lt (i.val + 1) (Nat.succ_pos k)⟩))
  let isOddDual (z : Fin m → ℤ) : Prop :=
    (∀ v : Fin n, (3 : ℤ) ∣
      (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
        (if src e = v then z e else (0 : ℤ)) - (if dst e = v then z e else (0 : ℤ)))) ∧
    ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e))
  noCyc 2 → noCyc 3 → noCyc 4 → noCyc 6 →
  (∀ z : Fin m → ℤ, isOddDual z →
    (9 : ℤ) ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => z e * z e)) ∧
  (∀ (k : ℕ) (α : Fin k → ℚ) (Z : Fin k → Fin m → ℤ),
    (∀ i : Fin k, (0 : ℚ) ≤ α i) →
    (∀ i : Fin k, isOddDual (Z i)) →
    let sumA : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i : Fin k => α i)
    let M : Matrix (Fin m) (Fin m) ℚ :=
      Matrix.of (fun e f : Fin m =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * (Z i e : ℚ) * (Z i f : ℚ)))
    let sign (b : Bool) : ℚ := if b then (1 : ℚ) else (-1 : ℚ)
    (9 : ℚ) * sumA ≤ (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => M e e) ∧
    (∀ (L : ℚ),
      (∀ x : Fin m → ℚ,
        (Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
          (Finset.univ : Finset (Fin m)).sum (fun f : Fin m => x e * M e f * x f)) ≤
        L * (Finset.univ : Finset (Fin m)).sum (fun e : Fin m => x e * x e)) →
      (9 : ℚ) * sumA ≤ (m : ℚ) * L) ∧
    ((2 : ℚ) ^ m * ((9 : ℚ) * sumA) ≤
      (Finset.univ : Finset (Fin m → Bool)).sum (fun s : Fin m → Bool =>
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ)))) ∧
    (∃ s : Fin m → Bool,
      (9 : ℚ) * sumA ≤
        (Finset.univ : Finset (Fin k)).sum (fun i : Fin k =>
          α i * ((Finset.univ : Finset (Fin m)).sum (fun e : Fin m =>
            (Z i e : ℚ) * sign (s e))) ^ (2 : ℕ))))) ∧
(let src4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (0 : Fin 4)
    else if e.val = 1 then (2 : Fin 4)
    else if e.val = 2 then (2 : Fin 4)
    else (0 : Fin 4)
  let dst4 (e : Fin 4) : Fin 4 :=
    if e.val = 0 then (1 : Fin 4)
    else if e.val = 1 then (1 : Fin 4)
    else if e.val = 2 then (3 : Fin 4)
    else (3 : Fin 4)
  let z4 (e : Fin 4) : ℤ :=
    if e.val = 0 then (2 : ℤ)
    else if e.val = 1 then (1 : ℤ)
    else if e.val = 2 then (-1 : ℤ)
    else (1 : ℤ)
  (∀ v : Fin 4, (3 : ℤ) ∣
    (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 =>
      (if src4 e = v then z4 e else (0 : ℤ)) - (if dst4 e = v then z4 e else (0 : ℤ)))) ∧
  ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e)) ∧
  (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e * z4 e) = (7 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m src dst z hdiv hodd c s hsg hmod
    exact signedPairing src dst z hdiv hodd c s hsg hmod
  · intro n m src dst hloop unique
    dsimp only
    intro h3 h4 h5 h7
    have bound (z : Fin m → ℤ)
        (hdiv : ∀ v, (3 : ℤ) ∣ divergence src dst z v)
        (hodd : ¬ (2 : ℤ) ∣ (∑ e, z e)) : (9 : ℤ) ≤ ∑ e, z e*z e := by
      simpa only [pow_two] using squaredNorm src dst hloop unique h3 h4 h5 h7 z hdiv hodd
    constructor
    · intro z hz
      exact bound z hz.1 hz.2
    · intro k α Z hα hZ
      exact momentBounds α Z hα (fun i => bound (Z i) (hZ i).1 (hZ i).2)
  · decide +kernel
