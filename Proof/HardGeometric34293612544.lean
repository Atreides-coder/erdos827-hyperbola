module

public import Proof.HardKernel34293612544
public import Proof.HardRealInputs34293612544
public import Proof.HardWindows34293612544

@[expose] public section

/-! Transfer the linear impossibility certificate to the actual seven points. -/

namespace E827Hard.M34293612544

theorem chamber_good : ChamberGood 34293612544 := by
  intro x hp ord matched
  by_contra ng
  exact no_inputs (realVars x) (all_inputs x hp ord matched (all_windows x hp ord matched ng))

end E827Hard.M34293612544
