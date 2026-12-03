module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge960 (v : Vars) : ((L v 2 + L v 6) < (L v 4 + L v 5)) ↔ sem3463 v := by
  change ((v 30 + v 34) < (v 32 + v 33)) ↔ ((v 30 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge961 (v : Vars) : (S v 2 4 6 = S v 3 4 5) ↔ sem8510 v := by
  change ((v 15 + v 17 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge962 (v : Vars) : (S v 0 3 5 < S v 0 2 6) ↔ sem3402 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge963 (v : Vars) : (S v 2 5 6 = S v 3 4 5) ↔ sem8512 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge964 (v : Vars) : (S v 0 3 4 < S v 0 2 6) ↔ sem3290 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge965 (v : Vars) : (S v 2 5 6 = S v 3 4 6) ↔ sem8514 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge966 (v : Vars) : (S v 0 3 4 < S v 0 2 5) ↔ sem3146 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
