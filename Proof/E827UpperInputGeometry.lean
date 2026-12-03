module

public import Proof.E827UpperRealCollision
public import Proof.E827UpperSignPatterns

@[expose] public section

/-! Real interpretations of the inputs used by the finite real-linear certificates. -/

namespace E827Hard

def Matches (x : Fin 7 → ℝ) (m : ℕ) : Prop :=
  ∀ i j k l : Fin 7, i < j → j < k → k < l →
    if m.testBit (E827.SignPatterns.quads.idxOf (i,j,k,l)) then
      0 < Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l)
    else Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) < 0

end E827Hard
