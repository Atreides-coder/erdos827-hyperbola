module

public import Proof.E827UpperOrderGlobalRUP

@[expose] public section

/-! Unsatisfiability by replay of the LRAT unit-propagation hints. -/
namespace E827Upper.Ordinary
open Std.Sat
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem no_assignment : cnf.Unsat := RUP.no_assignment_natural
end E827Upper.Ordinary
