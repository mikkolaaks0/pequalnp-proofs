import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Explicit witnesses for the four gain classes. The row masks provide a
left inverse to the enumeration. Closedness then separates their column
sets as well. The residual incidence masks are checked entry by entry.
-/

namespace Witness101

open Finset

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192


abbrev P := Fin 25
abbrev J := Fin 30
abbrev Row := Finset P
abbrev Col := Finset J

def table : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def free (i : P) (j : J) : Prop := (table.getD i.val 0).testBit j.val = false

instance (i : P) (j : J) : Decidable (free i j) := by
  unfold free
  infer_instance

def cols (s : Row) : Finset J := univ.filter (fun j => ∀ i ∈ s, free i j)

def A : Row := {0, 1, 5, 6, 13, 23}
def E : Col := {2, 4, 7, 8, 12, 19, 23, 24, 28}
def B : Row := {3,10}
def C : Row := {9,10,16,22}

def H : Finset (P × J) :=
  (univ.filter fun e => free e.1 e.2 ∧ e.1 ≠ 10) \
    (A.product E ∪ B.product (cols B) ∪ C.product (cols C))



def residual : List ℕ := [744974922,743892521,1035857787,138938369,1022868975,710265962,708030025,997718971,989820791,963300359,0,931098109,922673115,644197923,937163631,796835710,746182677,803993083,802680791,801071023,519827390,535289725,492510227,238479459,528349135]
def live (p : P) (j : J) : Bool := (residual.getD p.val 0).testBit j.val

theorem live_table : ∀ (p : P) (j : J), live p j = true ↔
    (free p j ∧ p ≠ 10) ∧ ¬
    ((p ∈ A ∧ j ∈ E ∨ p ∈ B ∧ j ∈ cols B) ∨ p ∈ C ∧ j ∈ cols C) := by
  decide +kernel

theorem in_product {p : P} {j : J} {X : Row} {Y : Col} :
    (p,j) ∈ X.product Y ↔ p ∈ X ∧ j ∈ Y := mem_product

theorem live_iff (p : P) (j : J) : live p j = true ↔ (p,j) ∈ H := by
  simp only [H, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, in_product]
  exact live_table p j

def hits (X : Row) (D : Col) : ℕ := ∑ p ∈ X, ∑ j ∈ D, if live p j then 1 else 0

theorem hits_eq (X : Row) (D : Col) : (H ∩ X.product D).card = hits X D := by
  have hh : H ∩ X.product D = (X ×ˢ D).filter (fun e => e ∈ H) := by
    ext e
    simp [and_comm]
  calc
    _ = ∑ _ ∈ (X ×ˢ D).filter (fun e => e ∈ H), (1 : ℕ) := by rw [hh]; simp
    _ = _ := by
      rw [sum_filter, sum_product]
      simp only [hits, live_iff]



def witnesses : List Row :=
  [{8,9,12,14,17,18}, {2,4,7,11,16,19}, {4,7,9,15,17,20}, {7,9,12,14,20,21},
   {4,7,11,14,20,22}, {7,8,15,18,20,22}, {12,14,15,19,20,22}, {11,12,15,18,21,22},
   {8,11,14,16,18,24}, {8,9,11,12,21,24}, {12,14,16,17,21,24}, {7,8,16,19,21,24},
   {2,4,8,18,22,24}, {1,7,9,11,14,17}, {7,8,11,13,16,17}, {0,4,8,9,15,18},
   {7,9,13,14,15,18}, {1,2,7,8,16,18}, {2,4,6,14,16,18}, {0,2,7,9,15,19},
   {2,6,7,15,16,20}, {5,7,16,17,20,21}, {6,9,15,19,20,21}, {0,2,16,19,20,21},
   {2,4,5,19,20,22}, {7,9,11,19,21,23}, {0,4,7,9,11,12}, {1,4,5,7,15,16},
   {0,2,11,12,15,16}, {5,7,11,12,16,18}, {2,8,9,12,13,19}, {1,2,12,14,16,19},
   {6,9,11,12,17,19}, {5,11,14,16,19,20}, {2,4,6,9,12,21}, {7,12,13,15,16,21},
   {1,8,9,18,19,21}, {13,14,16,18,20,21}, {1,11,15,17,20,22}, {0,4,17,18,20,22},
   {6,8,17,18,21,22}, {6,7,14,19,21,22}, {1,4,17,19,21,22}, {2,13,18,19,21,22},
   {2,4,7,9,13,23}, {8,9,17,19,20,23}, {2,12,16,18,21,23}, {4,12,18,19,22,23},
   {2,6,9,15,17,24}, {4,6,7,16,17,24}, {8,9,13,15,20,24}, {1,14,15,16,20,24},
   {5,9,12,17,20,24}, {0,11,16,17,20,24}, {1,2,7,9,21,24}, {0,4,15,16,21,24},
   {5,9,15,18,21,24}, {1,4,11,12,22,24}, {7,8,13,14,22,24}, {5,8,12,15,22,24},
   {11,13,17,18,22,24}, {1,2,15,19,22,24}, {7,9,17,18,23,24}, {11,12,16,19,23,24},
   {2,4,6,7,16}, {8,9,11,12,17}, {0,4,7,8,9,15,17}, {7,9,12,14,18},
   {4,5,9,12,13,15,18}, {2,4,6,7,14,16,18}, {4,11,14,16,18}, {7,9,14,17,18},
   {7,8,9,12,14,17,18}, {2,4,6,7,11,16,19}, {2,11,12,16,19}, {2,11,14,16,19},
   {2,8,9,17,19}, {8,9,12,17,19}, {7,8,16,17,21}, {4,9,15,20,21},
   {4,7,8,14,22}, {4,8,9,17,18,22}, {2,4,18,19,22}, {11,12,15,20,22},
   {8,9,15,17,20,22}, {12,15,18,20,22}, {0,4,7,8,9,15,17,18,20,22}, {4,18,19,20,22},
   {4,9,11,12,21,22}, {7,9,11,14,21,22}, {0,4,12,14,21,22}, {11,17,18,21,22},
   {11,12,15,18,20,21,22}, {4,16,17,21,24}, {7,16,17,21,24}, {7,8,16,17,19,21,24},
   {4,7,8,22,24}, {2,6,11,14,22,24}, {0,14,15,17,22,24}, {2,18,19,22,24},
   {2,4,8,18,19,22,24}]

def labels : List ℕ :=
  [414464, 592020, 1213072, 3166848, 5261456, 5538176, 5820416, 6592512, 17123584, 18881280,
   19091456, 19464576, 21233940, 150146, 207232, 295697, 320128, 328070, 344148, 557701,
   1147076, 3342496, 3703360, 3735557, 5767220, 11012736, 6801, 98482, 104453, 333984,
   537348, 610310, 662080, 1656864, 2101844, 2207872, 2884354, 3497984, 5408770, 5636113,
   6684992, 6832320, 6946834, 7086084, 8397460, 10093312, 10817540, 13373456, 16941636, 16974032,
   17867520, 17940482, 17961504, 18024449, 18875014, 18972689, 19169824, 20977682, 20996480, 21008672,
   21374976, 21528582, 25559680, 25761792, 65748, 137984, 164753, 283264, 307760, 344276,
   346128, 410240, 414592, 592084, 595972, 608260, 656132, 660224, 2294144, 3179024,
   4211088, 4588304, 4980756, 5281792, 5407488, 5541888, 5669777, 6029328, 6298128, 6310528,
   6311953, 6686720, 7641088, 19070992, 19071104, 19595648, 20971920, 20990020, 21151745, 21757956,
   21758228]

def row (k : Fin 101) := witnesses.getD k.val ∅
def findRow (X : Row) : ℕ := labels.idxOf (∑ i ∈ X, (2 : ℕ)^i.val)
def closure (D : Col) : Row := univ.filter (fun p => ∀ j ∈ D, free p j)

def quota (k : Fin 101) : ℕ :=
  if k.val < 13 then 51 else if k.val < 26 then 50 else if k.val < 64 then 49 else 48

def good (k : Fin 101) (X : Row) : Prop :=
  findRow X = k.val ∧ closure (cols X) = X ∧ 10 ∉ X ∧ 8 ∉ cols X ∧
  hits X (cols X) = quota k ∧ ∀ i ∈ X, hits (X.erase i) (cols X) < 48

instance (k : Fin 101) (X : Row) : Decidable (good k X) := by
  unfold good
  infer_instance

def verify (k : Fin 101) : Bool := decide (good k (row k))


def block0 : List (Fin 101) := [0,1,2,3,4,5,6,7,8,9]
theorem block0_ok : block0.all verify = true := by decide +kernel

def block1 : List (Fin 101) := [10,11,12,13,14,15,16,17,18,19]
theorem block1_ok : block1.all verify = true := by decide +kernel

def block2 : List (Fin 101) := [20,21,22,23,24,25,26,27,28,29]
theorem block2_ok : block2.all verify = true := by decide +kernel

def block3 : List (Fin 101) := [30,31,32,33,34,35,36,37,38,39]
theorem block3_ok : block3.all verify = true := by decide +kernel

def block4 : List (Fin 101) := [40,41,42,43,44,45,46,47,48,49]
theorem block4_ok : block4.all verify = true := by decide +kernel

def block5 : List (Fin 101) := [50,51,52,53,54,55,56,57,58,59]
theorem block5_ok : block5.all verify = true := by decide +kernel

def block6 : List (Fin 101) := [60,61,62,63,64,65,66,67,68,69]
theorem block6_ok : block6.all verify = true := by decide +kernel

def block7 : List (Fin 101) := [70,71,72,73,74,75,76,77,78,79]
theorem block7_ok : block7.all verify = true := by decide +kernel

def block8 : List (Fin 101) := [80,81,82,83,84,85,86,87,88,89]
theorem block8_ok : block8.all verify = true := by decide +kernel

def block9 : List (Fin 101) := [90,91,92,93,94,95,96,97,98,99]
theorem block9_ok : block9.all verify = true := by decide +kernel

def block10 : List (Fin 101) := [100]
theorem block10_ok : block10.all verify = true := by decide +kernel

def groups := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10

theorem groups_ok : groups.all verify = true := by
  simp only [groups, List.all_append, Bool.and_true, block0_ok,
    block1_ok,
    block2_ok,
    block3_ok,
    block4_ok,
    block5_ok,
    block6_ok,
    block7_ok,
    block8_ok,
    block9_ok,
    block10_ok]

theorem groups_full : ∀ i : Fin 101, i ∈ groups := by decide +kernel

theorem verified (k : Fin 101) : good k (row k) :=
  of_decide_eq_true ((List.all_eq_true.mp groups_ok) k (groups_full k))

theorem cols_inj : Function.Injective (fun k => cols (row k)) := by
  intro k l he
  change cols (row k) = cols (row l) at he
  have hk := verified k
  have hl := verified l
  have hr : row k = row l := by
    calc
      _ = closure (cols (row k)) := hk.2.1.symm
      _ = closure (cols (row l)) := congrArg closure he
      _ = row l := hl.2.1
  apply Fin.ext
  exact hk.1.symm.trans ((congrArg findRow hr).trans hl.1)


theorem solution :
    let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
    let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
    let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
    let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
    let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
    let gain := fun u => (rem ∩ rect u).card
    ∃ rows : Fin 101 → Finset (Fin 25), Function.Injective (fun k => cols (rows k)) ∧
      ∀ k, let u := rows k
        10 ∉ u ∧ 8 ∉ cols u ∧
        gain u = (if k.val < 13 then 51 else if k.val < 26 then 50 else if k.val < 64 then 49 else 48) ∧
        (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) ∧
        ∀ i ∈ u, (rem ∩ (u.erase i).product (cols u)).card < 48 := by

  intro m ok cols rect fixed rem gain
  refine ⟨row, cols_inj, ?_⟩
  intro k u
  obtain ⟨_,hcl,h₁,h₂,hg,hd⟩ := verified k
  refine ⟨h₁,h₂,(hits_eq _ _).trans hg,?_,?_⟩
  · intro p hp
    change p ∈ row k
    rw [← hcl]
    exact mem_filter.mpr ⟨mem_univ _,hp⟩
  · intro i hi
    exact (hits_eq _ _).trans_lt (hd i hi)

end Witness101

set_option maxHeartbeats 3200000 in
theorem OG.S5e2525fc02c235ff15898b1eaa36feb9 : let m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let ok := fun (i : Fin 25) (j : Fin 30) => (m.getD i.val 0).testBit j.val = false
let cols := fun (u : Finset (Fin 25)) => Finset.univ.filter fun j => ∀ i ∈ u, ok i j
let rect := fun (u : Finset (Fin 25)) => u.product (cols u)
let fixed := ({0,1,5,6,13,23} : Finset (Fin 25)).product ({2,4,7,8,12,19,23,24,28} : Finset (Fin 30))
let rem := (Finset.univ.filter fun e : Fin 25 × Fin 30 => ok e.1 e.2 ∧ e.1 ≠ 10) \ (fixed ∪ rect {3,10} ∪ rect {9,10,16,22})
let gain := fun u => (rem ∩ rect u).card
∃ rows : Fin 101 → Finset (Fin 25), Function.Injective (fun k => cols (rows k)) ∧
  ∀ k, let u := rows k
    10 ∉ u ∧ 8 ∉ cols u ∧
    gain u = (if k.val < 13 then 51 else if k.val < 26 then 50 else if k.val < 64 then 49 else 48) ∧
    (∀ i, (∀ j ∈ cols u, ok i j) → i ∈ u) ∧
    ∀ i ∈ u, (rem ∩ (u.erase i).product (cols u)).card < 48 := by
  exact Witness101.solution
