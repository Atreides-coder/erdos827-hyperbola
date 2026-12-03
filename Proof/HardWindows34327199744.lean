module

public import Proof.E827UpperPackedWindows
public import Proof.HardInput34327199744

@[expose] public section

namespace E827Hard.M34327199744

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem all_windows (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x)
    (matched : Matches x 34327199744) (ng : ¬Good x) :
    ∀ k : Fin 21, Input (realVars x) (2162 + k.val) := by
  intro k
  fin_cases k
  · exact packed_window x hp ord matched ng ![0, 1, 2, 3, 4] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 2, 3, 5] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 2, 3, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 2, 4, 5] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 2, 4, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 2, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 3, 4, 5] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 3, 4, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 3, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 1, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 2, 3, 4, 5] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 2, 3, 4, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 2, 3, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 2, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![0, 3, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![1, 2, 3, 4, 5] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![1, 2, 3, 4, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![1, 2, 3, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![1, 2, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![1, 3, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))
  · exact packed_window x hp ord matched ng ![2, 3, 4, 5, 6] (Fin.strictMono_iff_lt_succ.mpr (by decide))

end E827Hard.M34327199744
