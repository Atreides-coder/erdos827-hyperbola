module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace E827Hard
abbrev Vars := Fin 35 → ℝ
def pairSlot : Fin 7 → Fin 7 → Fin 35 :=
  ![![0, 1, 2, 3, 4, 5, 6],
    ![1, 7, 8, 9, 10, 11, 12],
    ![2, 8, 13, 14, 15, 16, 17],
    ![3, 9, 14, 18, 19, 20, 21],
    ![4, 10, 15, 19, 22, 23, 24],
    ![5, 11, 16, 20, 23, 25, 26],
    ![6, 12, 17, 21, 24, 26, 27]]

def W (v : Vars) (i j : Fin 7) : ℝ := v (pairSlot i j)
def L (v : Vars) (i : Fin 7) : ℝ := v (Fin.ofNat 35 (28+i.val))
def S (v : Vars) (i j k : Fin 7) : ℝ := W v i j + W v i k + W v j k
end E827Hard
