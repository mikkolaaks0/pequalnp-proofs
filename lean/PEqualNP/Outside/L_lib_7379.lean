import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7379_aux

def Balanced (m : ℕ) : Prop :=
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)

def color (m : ℕ) (rows : List (List (Fin 3))) (t : ℕ) (i : ZMod m) : Fin 3 :=
  (rows.getD (t / m) []).getD ((t % m + i.val) % m) 0

def row9_0 : List (Fin 3) := [0, 1, 0, 2, 0, 2, 1, 2, 1]
def row9_1 : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 2, 1]
def row9_2 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 0, 2, 1]
def row9_3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 0, 2, 1]
def row9_4 : List (Fin 3) := [0, 1, 0, 1, 0, 1, 0, 2, 1]
def rows9 : List (List (Fin 3)) := [row9_0, row9_1, row9_1, row9_1, row9_2, row9_2, row9_2, row9_3, row9_3, row9_3, row9_3, row9_3, row9_3, row9_4, row9_4, row9_4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced9 : Balanced 9 := by
  refine ⟨144, (fun k => color 9 rows9 k.val), ?_, ?_, ?_, ?_⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

def row10_0 : List (Fin 3) := [0, 1, 2, 0, 1, 0, 1, 0, 2, 1]
def row10_1 : List (Fin 3) := [0, 1, 2, 0, 2, 0, 1, 0, 2, 1]
def row10_2 : List (Fin 3) := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
def row10_3 : List (Fin 3) := [0, 1, 2, 1, 2, 1, 2, 0, 2, 1]
def rows10 : List (List (Fin 3)) := [row10_0, row10_0, row10_0, row10_0, row10_0, row10_1, row10_1, row10_1, row10_1, row10_1, row10_2, row10_3, row10_3, row10_3, row10_3, row10_3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced10 : Balanced 10 := by
  refine ⟨160, (fun k => color 10 rows10 k.val), ?_, ?_, ?_, ?_⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

def row11_0 : List (Fin 3) := [0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 1]
def row11_1 : List (Fin 3) := [0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 1]
def row11_2 : List (Fin 3) := [0, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1]
def row11_3 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 2, 1, 0, 2, 1]
def row11_4 : List (Fin 3) := [0, 1, 2, 1, 0, 1, 0, 2, 0, 2, 1]
def rows11 : List (List (Fin 3)) := [row11_0, row11_1, row11_2, row11_2, row11_2, row11_3, row11_4, row11_4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem balanced11 : Balanced 11 := by
  refine ⟨88, (fun k => color 11 rows11 k.val), ?_, ?_, ?_, ?_⟩
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_lib_7379_aux

theorem PEqualNP.Outside.L_lib_7379 :
    let balanced := fun (m : ℕ) =>
      ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
        0 < n ∧
        (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
        (∀ i : ZMod m,
          (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
        (∀ i j : ZMod m, i ≠ j →
          (Finset.univ : Finset (Fin n)).sum (fun k =>
            (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
            (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
    balanced 9 ∧ balanced 10 ∧ balanced 11 := by
  exact ⟨PEqualNP.Outside.L_lib_7379_aux.balanced9,
    PEqualNP.Outside.L_lib_7379_aux.balanced10, PEqualNP.Outside.L_lib_7379_aux.balanced11⟩
