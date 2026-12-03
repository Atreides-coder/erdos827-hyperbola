module

public import Proof.HardKernel34343976960
public import Proof.HardRealInputs34343976960
public import Proof.HardWindows34343976960

@[expose] public section

/-! Transfer the linear impossibility certificate to the actual seven points. -/

namespace E827Hard.M34343976960

theorem chamber_good : ChamberGood 34343976960 := by
  intro x hp ord matched
  by_contra ng
  exact no_inputs (realVars x) (all_inputs x hp ord matched (all_windows x hp ord matched ng))

end E827Hard.M34343976960
