import Mathlib

private theorem weighted_reproduction {N : ℕ} (q : Fin N → Fin 25 → ℝ)
    (x : Fin 25 → ℝ) (i : Fin 25) (h : ∀ k, (∑ j, q k j * x j) = q k i)
    (t : Fin N → ℤ) (d : ℕ) :
    let u := fun j => ∑ k, (t k : ℝ) * q k j
    2 * (d : ℝ) * u i - (∑ j, (u j)^2) ≤ (∑ j, x j * x j) * (d:ℝ)^2 := by
  intro u
  have he : (∑ j, u j * x j) = u i := by
    simp only [u, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h]
  rw [← he, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by nlinarith only [sq_nonneg ((d : ℝ) * x j - u j)]

private theorem price_large (S b m U V : ℝ) (hs : 38 ≤ S)
    (hb : 75 * (S + 6) ≤ 2 * b)
    (hu : 6 * U + 4075 * S ^ 2 ≤ 126750 * (7 * S - 144))
    (hi : S = V / 14)
    (hp : 2 * ((3600:ℕ):ℝ) * V - U ≤ m * ((3600:ℕ):ℝ)^2) :
    1820 ≤ b + 1000 * m := by
  norm_num only [Nat.cast_ofNat] at hp
  linarith only [hs, hb, hu, hi, hp, sq_nonneg (S - 38)]

private theorem price_small (b m v u : ℝ) (d : ℕ) (hd : 0 < d)
    (h : 1820 * (d:ℝ)^2 ≤ b * (d:ℝ)^2 + 1000 * (2 * (d:ℝ) * v - u))
    (hp : 2 * (d:ℝ) * v - u ≤ m * (d:ℝ)^2) :
    1820 ≤ b + 1000 * m := by
  apply (mul_le_mul_iff_left₀ (show 0 < (d:ℝ)^2 by positivity)).mp
  linarith only [hp, h]

private theorem combine_prices {N : ℕ} (u : (Fin N → ℤ) → Fin 25 → ℝ)
    (w : Fin N → ℤ) (i : Fin 25) (b m : ℝ)
    (bound : ∀ (t : Fin N → ℤ) (d : ℕ),
      2 * (d:ℝ) * u t i - (∑ x, (u t x)^2) ≤ m * (d:ℝ)^2)
    (hb : 75 * (u w i / 14 + 6) ≤ 2 * b)
    (hu : 6 * (∑ j, (u w j)^2) + 4075 * (u w i / 14)^2 ≤ 126750 * (7*(u w i / 14) - 144))
    (hw : u w i / 14 < 38 → ∃ (t : Fin N → ℤ) (d : ℕ), 0 < d ∧
      1820 * (d:ℝ)^2 ≤ b * (d:ℝ)^2 + 1000*(2 * (d:ℝ) * u t i - ∑ j, (u t j)^2)) :
    1820 ≤ b + 1000 * m := by
  rcases le_or_gt 38 (u w i / 14) with hs | hs
  · exact price_large (u w i / 14) b m (∑ x, (u w x)^2) (u w i) hs
      hb hu rfl (bound w 3600)
  · obtain ⟨t, d, hd, ht⟩ := hw hs
    exact price_small b m (u t i) (∑ x, (u t x)^2) d hd ht (bound t d)

set_option maxHeartbeats 650000 in

theorem OG.Split.S1d68c5e988b565675dcb40e372d77ba4 : (let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let a : Finset (Fin 25) × Finset (Fin 30) := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let s : Fin 6 → Fin 25 × Fin 30 := ![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))
let avoid := fun b : Finset (Fin 25) × Finset (Fin 30) => ∀ k, ¬((s k).1 ∈ b.1 ∧ (s k).2 ∈ b.2)
let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) =>
  let b := box B
  let L := a :: b :: List.ofFn (fun t => box (R t))
  B.card = 4 ∧ (B ∩ a.1).card = 2 ∧ 12 ≤ b.2.card ∧ avoid b ∧
  (∑ i ∈ B, 2^i.val : ℕ) = 2098210 ∧
  (∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2) ∧
  ((∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ∧
  (∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) ∧
  (∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)) ∧
  (∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2))
∀ B R, P B R →
let l := a::box B::List.ofFn (fun t => box (R t))
let q := fun (r : Finset (Fin 25) × Finset (Fin 30)) (i : Fin 25) => ∑ j ∈ r.2, if z i j then (14:ℝ) else -51
let u := fun (t : Fin l.length → ℤ) (j : Fin 25) => ∑ k, (t k : ℝ) * q (l.get k) j
∀ i : Fin 25, l.countP (fun x => i ∈ x.1) = 6 →
let w := fun k : Fin l.length => if i ∈ (l.get k).1 then (1:ℤ) else 0
let S := u w i / 14
let b := (l.map fun r => if i ∈ r.1 then (2250:ℝ)/r.1.card else 0).sum
75 * (S + 6) ≤ 2 * b) → (let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let a : Finset (Fin 25) × Finset (Fin 30) := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let s : Fin 6 → Fin 25 × Fin 30 := ![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))
let avoid := fun b : Finset (Fin 25) × Finset (Fin 30) => ∀ k, ¬((s k).1 ∈ b.1 ∧ (s k).2 ∈ b.2)
let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) =>
  let b := box B
  let L := a :: b :: List.ofFn (fun t => box (R t))
  B.card = 4 ∧ (B ∩ a.1).card = 2 ∧ 12 ≤ b.2.card ∧ avoid b ∧
  (∑ i ∈ B, 2^i.val : ℕ) = 2098210 ∧
  (∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2) ∧
  ((∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ∧
  (∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) ∧
  (∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)) ∧
  (∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2))
∀ B R, P B R →
let l := a::box B::List.ofFn (fun t => box (R t))
let q := fun (r : Finset (Fin 25) × Finset (Fin 30)) (i : Fin 25) => ∑ j ∈ r.2, if z i j then (14:ℝ) else -51
let u := fun (t : Fin l.length → ℤ) (j : Fin 25) => ∑ k, (t k : ℝ) * q (l.get k) j
∀ i : Fin 25, l.countP (fun x => i ∈ x.1) = 6 →
let w := fun k : Fin l.length => if i ∈ (l.get k).1 then (1:ℤ) else 0
let S := u w i / 14
6 * (∑ j, (u w j)^2) + 4075 * S^2 ≤ 126750 * (7*S - 144)) → (let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let a : Finset (Fin 25) × Finset (Fin 30) := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let s : Fin 6 → Fin 25 × Fin 30 := ![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))
let avoid := fun b : Finset (Fin 25) × Finset (Fin 30) => ∀ k, ¬((s k).1 ∈ b.1 ∧ (s k).2 ∈ b.2)
let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) =>
  let b := box B
  let L := a :: b :: List.ofFn (fun t => box (R t))
  B.card = 4 ∧ (B ∩ a.1).card = 2 ∧ 12 ≤ b.2.card ∧ avoid b ∧
  (∑ i ∈ B, 2^i.val : ℕ) = 2098210 ∧
  (∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2) ∧
  ((∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ∧
  (∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) ∧
  (∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)) ∧
  (∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2))
∀ B R, P B R →
let l := a::box B::List.ofFn (fun t => box (R t))
let q := fun (r : Finset (Fin 25) × Finset (Fin 30)) (i : Fin 25) => ∑ j ∈ r.2, if z i j then (14:ℝ) else -51
let u := fun (t : Fin l.length → ℤ) (j : Fin 25) => ∑ k, (t k : ℝ) * q (l.get k) j
∀ i : Fin 25, i ∉ B → l.countP (fun x => i ∈ x.1) = 6 → ∀ j : Fin 30, 4 ≤ l.countP (fun x => decide (i ∈ x.1 ∧ j ∈ x.2)) → 
let w := fun k : Fin l.length => if i ∈ (l.get k).1 then (1:ℤ) else 0
let S := u w i / 14
let b := (l.map fun r => if i ∈ r.1 then (2250:ℝ)/r.1.card else 0).sum
S < 38 → ∃ (t : Fin l.length → ℤ) (d : ℕ), 0 < d ∧
  1820 * (d:ℝ)^2 ≤ b * (d:ℝ)^2 + 1000*(2 * (d:ℝ) * u t i - ∑ j, (u t j)^2)) → (let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let a : Finset (Fin 25) × Finset (Fin 30) := ({0,1,5,6,13,23}, {2,4,7,8,12,19,23,24,28})
let s : Fin 6 → Fin 25 × Fin 30 := ![(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
let box := fun S : Finset (Fin 25) => (S, Finset.univ.filter (fun j => ∀ i ∈ S, z i j))
let avoid := fun b : Finset (Fin 25) × Finset (Fin 30) => ∀ k, ¬((s k).1 ∈ b.1 ∧ (s k).2 ∈ b.2)
let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) =>
  let b := box B
  let L := a :: b :: List.ofFn (fun t => box (R t))
  B.card = 4 ∧ (B ∩ a.1).card = 2 ∧ 12 ≤ b.2.card ∧ avoid b ∧
  (∑ i ∈ B, 2^i.val : ℕ) = 2098210 ∧
  (∀ k, let r := box (R (Fin.ofNat 12 k.val)); (s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2) ∧
  ((∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ ∀ i j, z i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) ∧
  (∀ r ∈ L, r.1.Nonempty ∧ r.2.Nonempty ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧ ∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2) ∧
  (∀ i : Fin 25, 3 ≤ L.countP (fun r => i ∈ r.1)) ∧
  (∀ j : Fin 30, 3 ≤ L.countP (fun r => j ∈ r.2))
∀ B R, P B R →
let l := a::box B::List.ofFn (fun t => box (R t))
∀ p : Fin 25 → Fin 25 → ℝ, (∀ r ∈ l,
  let q := fun i => ∑ j ∈ r.2, if z i j then (14:ℝ) else -51
  ∀ i, (∑ j, q j*p i j) = q i) →
let c := fun i => (l.map fun r => if i ∈ r.1 then (2250:ℝ)/r.1.card else 0).sum + 1000*(∑ j, p i j*p i j)
∀ i : Fin 25, i ∉ B → l.countP (fun x => i ∈ x.1) = 6 → ∀ j : Fin 30, 4 ≤ l.countP (fun x => decide (i ∈ x.1 ∧ j ∈ x.2)) → 1820 ≤ c i) := by
  intro hb hu hw M z a s box avoid P B R hP l p hp c i hi hc j hj
  let q := fun (r : Finset (Fin 25) × Finset (Fin 30)) (x : Fin 25) =>
    ∑ y ∈ r.2, if z x y then (14:ℝ) else -51
  let u := fun (t : Fin l.length → ℤ) (x : Fin 25) =>
    ∑ k, (t k : ℝ) * q (l.get k) x
  let w := fun k : Fin l.length => if i ∈ (l.get k).1 then (1:ℤ) else 0
  let b := (l.map fun r => if i ∈ r.1 then (2250:ℝ)/r.1.card else 0).sum
  let m := ∑ x, p i x * p i x
  have bound (t : Fin l.length → ℤ) (d : ℕ) :
      2 * (d:ℝ) * u t i - (∑ x, (u t x)^2) ≤ m * (d:ℝ)^2 :=
    weighted_reproduction (fun k : Fin l.length => q (l.get k)) (p i) i
      (fun k => hp (l.get k) (List.get_mem l k) i) t d
  exact combine_prices u w i b m bound (hb B R hP i hc)
    (hu B R hP i hc) (hw B R hP i hi hc j hj)
