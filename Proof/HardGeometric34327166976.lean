module

public import Proof.HardKernel34327166976
public import Proof.HardRealInputs34327166976
public import Proof.HardWindows34327166976

@[expose] public section

/-! Transfer the linear impossibility certificate to the actual seven points. -/

namespace E827Hard.M34327166976

theorem chamber_good : ChamberGood 34327166976 := by
  intro x hp ord matched
  by_contra ng
  exact no_inputs (realVars x) (all_inputs x hp ord matched (all_windows x hp ord matched ng))

end E827Hard.M34327166976
