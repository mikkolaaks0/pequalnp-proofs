import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup

set_option maxHeartbeats 4200000
set_option maxRecDepth 5200

-- Multiplicities are allowed. As soon as one row occurs at least three
-- times in at most four slots, any two slots missing that row agree.
private theorem uniqueMiss {α : Type} (P : List α) (p : α → Bool)
    (len : P.length ≤ 4) (hit : 3 ≤ P.countP p)
    {r s : α} (hr : r ∈ P) (hs : s ∈ P) (nr : ¬ p r) (ns : ¬ p s) : r = s := by
  by_contra ne
  have two : [r,s].Nodup := by simp [ne]
  have sub : [r,s] ⊆ P.filter (fun t => ¬ p t) := by
    intro x h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact List.mem_filter.mpr ⟨hr, decide_eq_true nr⟩
    · exact List.mem_filter.mpr ⟨hs, decide_eq_true ns⟩
  have h := two.length_le_of_subset sub
  rw [← List.countP_eq_length_filter] at h
  have split := List.length_eq_countP_add_countP (l := P) p
  simp only [List.length_cons, List.length_nil] at h
  omega

theorem OG.S2ac7378ed661937c7a8dc8f60bcb03cb : open Finset in
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let T := Finset (Fin 25) × Finset (Fin 30)
    let A : T := ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
    let B : T := (univ.filter fun i => z i 3,{3})
    let d := fun (L : List T) (i : Fin 25) => L.countP fun r => i ∈ r.1
    let a := fun K : List T => K.countP fun r => 3 ∉ r.2
    let good := fun L : List T =>
      (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧
      ∀ i, ¬z i 3 → 3 ≤ d L i ∧ ∀ j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2
    let maxl := fun r : T => r.1.Nonempty ∧ r.2.Nonempty ∧
      (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2
    (∀ K, good (A::B::K) → 5 ≤ a K) ∧
    ∃ K : List T, let L := A::B::K
      K.length = 12 ∧ a K = 5 ∧ (K.countP fun r => 3 ∈ r.2) = 7 ∧
      L.Nodup ∧ good L ∧ (∀ r ∈ L, maxl r) ∧
      (∀ i, 3 ≤ d L i ∧ (¬z i 3 → d L i = 3)) ∧
      ∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2) := by
  intro M z T A B d a good maxl
  constructor
  · intro K valid
    obtain ⟨sound, cover⟩ := valid
    let P := K.filter fun r => 3 ∉ r.2
    change 5 ≤ K.countP (fun r => 3 ∉ r.2)
    rw [List.countP_eq_length_filter]
    change 5 ≤ P.length
    by_contra small
    have plen : P.length ≤ 4 := by omega
    -- A cell outside the first two boxes forces a later slot. Since its
    -- row is on line 3 the entire slot necessarily avoids that line.
    have witness (i x : Fin 25) (j : Fin 30)
        (hx : ¬z x 3) (hz : z x j) (hj : j ∉ A.2) (hi : ¬z i j) :
        ∃ r ∈ P, i ∉ r.1 ∧ x ∈ r.1 := by
      obtain ⟨r, hr, hxr, hjr⟩ := (cover x hx).2 j hz
      have ok := sound r hr
      have no3 : (3 : Fin 30) ∉ r.2 := fun h => hx (ok x hxr 3 h)
      have late : r ∈ K := by
        rcases List.mem_cons.mp hr with e | e
        · exact (hj (e ▸ hjr)).elim
        rcases List.mem_cons.mp e with e | e
        · subst r
          exact (no3 (by decide +kernel)).elim
        exact e
      exact ⟨r, List.mem_filter.mpr ⟨late, decide_eq_true no3⟩,
        fun h => hi (ok i h j hjr), hxr⟩
    -- Rows 3, 8 and 18 do not occur in the first two boxes. For each,
    -- at most one slot of P can miss it, and that slot must contain
    -- every other point on line 3 separated by the indicated column.
    have forced (i : Fin 25) (j : Fin 30)
        (hi : ¬z i 3) (ha : i ∉ A.1) (hj : j ∉ A.2) (hn : ¬z i j)
        (h13 : z 13 j) :
        ∃ r ∈ P, i ∉ r.1 ∧ ∀ x, ¬z x 3 → z x j → x ∈ r.1 := by
      have hb : i ∉ B.1 := fun h => hi (Finset.mem_filter.mp h).2
      have deg := (cover i hi).1
      simp only [d, List.countP_cons, ha, hb, decide_eq_true_eq,
        ite_false, Nat.add_zero] at deg
      let test : T → Bool := fun r => i ∈ r.1
      have high : 3 ≤ P.countP test := by
        unfold P
        rw [List.countP_filter]
        have highK : 3 ≤ K.countP test := deg
        apply Nat.le_trans highK
        apply List.countP_mono_left
        intro r hr hr'
        have hir : i ∈ r.1 := of_decide_eq_true hr'
        have hno : (3 : Fin 30) ∉ r.2 := fun h =>
          hi (sound r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) i hir 3 h)
        exact Bool.and_eq_true_iff.mpr ⟨hr', decide_eq_true hno⟩
      obtain ⟨r, hr, nr, _⟩ := witness i 13 j (by decide +kernel) h13 hj hn
      refine ⟨r, hr, nr, ?_⟩
      intro x hx hz
      obtain ⟨s, hs, ns, hxs⟩ := witness i x j hx hz hj hn
      have eq := uniqueMiss P test plen high hr hs
        (fun h => nr (of_decide_eq_true h)) (fun h => ns (of_decide_eq_true h))
      exact eq.symm ▸ hxs
    obtain ⟨u, hu, nu, fu⟩ := forced 3 25 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨v, hv, nv, fv⟩ := forced 8 11 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨w, hw, nw, fw⟩ := forced 18 5 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨s, hs, ns, yes⟩ := witness 13 23 6 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨t, ht, nt, _⟩ := witness 23 13 9 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have sep {r r' : T} (i : Fin 25) (x : i ∈ r.1) (y : i ∉ r'.1) : r ≠ r' :=
      fun h => y (h ▸ x)
    have distinct : [u,v,w,s,t].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨sep 8 (fu 8 (by decide +kernel) (by decide +kernel)) nv,
        sep 18 (fu 18 (by decide +kernel) (by decide +kernel)) nw,
        sep 13 (fu 13 (by decide +kernel) (by decide +kernel)) ns,
        sep 23 (fu 23 (by decide +kernel) (by decide +kernel)) nt⟩,
        ⟨sep 18 (fv 18 (by decide +kernel) (by decide +kernel)) nw,
        sep 13 (fv 13 (by decide +kernel) (by decide +kernel)) ns,
        sep 23 (fv 23 (by decide +kernel) (by decide +kernel)) nt⟩,
        ⟨sep 13 (fw 13 (by decide +kernel) (by decide +kernel)) ns,
        sep 23 (fw 23 (by decide +kernel) (by decide +kernel)) nt⟩,
        sep 23 yes nt⟩
    apply small
    apply distinct.length_le_of_subset
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> assumption
  · -- Five slots avoid column 3 and the remaining seven contain it.
    refine ⟨[({3,8}, {0,1,2,4,5,6,9,10,12,14,16,17,19,20,21,22,27,28,29}),
       ({3,18}, {0,1,2,4,6,7,9,10,11,14,15,16,17,20,22,24,26,27,29}),
       ({8,13,18}, {0,1,2,4,8,9,10,13,16,18,22,23,25,29}),
       ({3,13,23}, {0,1,2,4,5,7,11,12,15,19,21,24,26,28}),
       ({8,18,23}, {0,1,2,4,6,8,13,14,17,18,20,23,25,27}),
       ({2,4,5,7,9,11,14,15,16,19,20,21,22}, {3,5,11}),
       ({0,1,2,4,6,7,9,10,11,14,15,16,17,20,22,24}, {3,13}),
       ({1,2,4,5,6,7,9,10,12,14,15,16,17,20,21,24}, {3,15}),
       ({0,1,2,4,5,7,9,10,11,12,15,16,19,21,22,24}, {3,18}),
       ({0,2,4,6,7,9,10,11,12,15,16,17,19,20,21,24}, {3,21}),
       ({5,6,7,9,10,11,12,14,15,16,17,19,20,21,22,24}, {3,25}),
       ({0,1,2,4,10,11,12,14,15,16,17,19,20,21,22,24}, {3,26})], ?_⟩
    intro L
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals decide +kernel
