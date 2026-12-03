module

public import Proof.HardKernel34327199744
public import Proof.HardRealInputs34327199744
public import Proof.HardWindows34327199744

@[expose] public section

/-! Transfer the linear impossibility certificate to the actual seven points. -/

namespace E827Hard.M34327199744

theorem chamber_good : ChamberGood 34327199744 := by
  intro x hp ord matched
  by_contra ng
  exact no_inputs (realVars x) (all_inputs x hp ord matched (all_windows x hp ord matched ng))

end E827Hard.M34327199744
