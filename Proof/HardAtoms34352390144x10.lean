module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1200 (v : Vars) : (S v 3 3 5 < S v 1 3 6) ↔ sem3120 v := by
  change ((v 18 + v 20 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1201 (v : Vars) : (S v 1 5 6 < S v 3 5 5) ↔ sem3123 v := by
  change ((v 11 + v 12 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 11 + v 12 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1202 (v : Vars) : (S v 1 6 6 < S v 3 5 6) ↔ sem3125 v := by
  change ((v 12 + v 12 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 12 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1203 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 5)) ↔ sem3127 v := by
  change ((v 29 + v 34) < (v 31 + v 33)) ↔ ((v 29 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1204 (v : Vars) : (S v 1 5 6 = S v 3 4 5) ↔ sem8501 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1205 (v : Vars) : (S v 0 3 4 < S v 0 1 6) ↔ sem2986 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1206 (v : Vars) : (S v 1 5 6 = S v 3 4 6) ↔ sem8503 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1207 (v : Vars) : (S v 0 3 4 < S v 0 1 5) ↔ sem2826 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1208 (v : Vars) : (S v 2 3 6 = S v 2 4 5) ↔ sem8506 v := by
  change ((v 14 + v 17 + v 21) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 - v 15 - v 16 + v 17 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1209 (v : Vars) : (S v 1 4 5 < S v 1 3 6) ↔ sem3532 v := by
  change ((v 10 + v 11 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1210 (v : Vars) : (S v 2 3 6 = S v 3 4 5) ↔ sem8508 v := by
  change ((v 14 + v 17 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1211 (v : Vars) : (S v 1 4 5 < S v 1 2 6) ↔ sem3516 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1212 (v : Vars) : (S v 2 4 5 < S v 2 2 6) ↔ sem3518 v := by
  change ((v 15 + v 16 + v 23) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 15 - v 16 + 2 * v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1213 (v : Vars) : (S v 2 4 6 = S v 3 4 5) ↔ sem8510 v := by
  change ((v 15 + v 17 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1214 (v : Vars) : (S v 0 3 5 < S v 0 2 6) ↔ sem3498 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1215 (v : Vars) : (S v 2 5 6 = S v 3 4 5) ↔ sem8512 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1216 (v : Vars) : (S v 0 3 4 < S v 0 2 6) ↔ sem3418 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1217 (v : Vars) : (S v 2 5 6 = S v 3 4 6) ↔ sem8514 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1218 (v : Vars) : (S v 0 3 4 < S v 0 2 5) ↔ sem3306 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
