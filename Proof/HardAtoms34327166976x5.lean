module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge600 (v : Vars) : (S v 0 5 6 < S v 1 3 5) ↔ sem2243 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 11 + v 20)) ↔ ((v 5 + v 6 - v 9 - v 11 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge601 (v : Vars) : (S v 0 6 6 < S v 1 3 6) ↔ sem2245 v := by
  change ((v 6 + v 6 + v 27) < (v 9 + v 12 + v 21)) ↔ ((2 * v 6 - v 9 - v 12 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge602 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 3)) ↔ sem2247 v := by
  change ((v 28 + v 34) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge603 (v : Vars) : (S v 0 2 6 < S v 1 2 3) ↔ sem2233 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 6 - v 8 - v 9 - v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge604 (v : Vars) : (S v 0 3 6 < S v 1 3 3) ↔ sem2239 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 6 - 2 * v 9 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge605 (v : Vars) : (S v 0 1 6 = S v 3 4 6) ↔ sem8116 v := by
  change ((v 1 + v 6 + v 12) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge606 (v : Vars) : (S v 3 4 5 < S v 0 1 5) ↔ sem2730 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge607 (v : Vars) : (S v 0 3 6 = S v 1 4 6) ↔ sem8118 v := by
  change ((v 3 + v 6 + v 21) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 10 - v 12 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge608 (v : Vars) : (S v 1 4 5 < S v 0 3 5) ↔ sem2746 v := by
  change ((v 10 + v 11 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge609 (v : Vars) : (S v 0 4 6 = S v 1 3 6) ↔ sem8120 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge610 (v : Vars) : (S v 0 4 5 < S v 1 3 5) ↔ sem2099 v := by
  change ((v 4 + v 5 + v 23) < (v 9 + v 11 + v 20)) ↔ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge611 (v : Vars) : (S v 0 2 3 = S v 0 4 5) ↔ sem8196 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 + v 3 - v 4 - v 5 + v 14 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 5 + v 14 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge612 (v : Vars) : (S v 1 2 3 < S v 1 4 5) ↔ sem3115 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 11 + v 23)) ↔ ((v 8 + v 9 - v 10 - v 11 + v 14 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge613 (v : Vars) : (S v 2 2 3 < S v 2 4 5) ↔ sem3117 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 13 + 2 * v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge614 (v : Vars) : (S v 2 3 3 < S v 3 4 5) ↔ sem3119 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 14 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge615 (v : Vars) : (S v 2 3 4 < S v 4 4 5) ↔ sem3121 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge616 (v : Vars) : (S v 2 3 5 < S v 4 5 5) ↔ sem3123 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 14 + v 16 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge617 (v : Vars) : (S v 2 3 6 < S v 4 5 6) ↔ sem3125 v := by
  change ((v 14 + v 17 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 17 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge618 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 5)) ↔ sem3127 v := by
  change ((v 30 + v 31) < (v 32 + v 33)) ↔ ((v 30 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge619 (v : Vars) : (S v 0 2 4 = S v 0 3 5) ↔ sem8198 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 + v 4 - v 5 + v 15 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 5 + v 15 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge620 (v : Vars) : (S v 1 2 4 < S v 1 3 5) ↔ sem3131 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 + v 10 - v 11 + v 15 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge621 (v : Vars) : (S v 2 2 4 < S v 2 3 5) ↔ sem3133 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 + 2 * v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge622 (v : Vars) : (S v 2 3 4 < S v 3 3 5) ↔ sem3135 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge623 (v : Vars) : (S v 2 4 4 < S v 3 4 5) ↔ sem3137 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 15 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge624 (v : Vars) : (S v 2 4 5 < S v 3 5 5) ↔ sem3139 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 15 + v 16 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge625 (v : Vars) : (S v 2 4 6 < S v 3 5 6) ↔ sem3141 v := by
  change ((v 15 + v 17 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 17 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge626 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 5)) ↔ sem3143 v := by
  change ((v 30 + v 32) < (v 31 + v 33)) ↔ ((v 30 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge627 (v : Vars) : (S v 0 2 5 = S v 0 3 4) ↔ sem8200 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 5 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge628 (v : Vars) : (S v 1 2 5 < S v 1 3 4) ↔ sem3147 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 11 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge629 (v : Vars) : (S v 2 2 5 < S v 2 3 4) ↔ sem3149 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge630 (v : Vars) : (S v 2 3 5 < S v 3 3 4) ↔ sem3151 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 16 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge631 (v : Vars) : (S v 2 4 5 < S v 3 4 4) ↔ sem3153 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 16 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge632 (v : Vars) : (S v 2 5 5 < S v 3 4 5) ↔ sem3155 v := by
  change ((v 16 + v 16 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 16 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge633 (v : Vars) : (S v 2 5 6 < S v 3 4 6) ↔ sem3157 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge634 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 4)) ↔ sem3159 v := by
  change ((v 30 + v 33) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge635 (v : Vars) : (S v 1 3 4 < S v 1 2 5) ↔ sem3148 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 9 - v 10 + v 11 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge636 (v : Vars) : (S v 2 3 4 < S v 2 2 5) ↔ sem3150 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 16 + v 16)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge637 (v : Vars) : (S v 3 3 4 < S v 2 3 5) ↔ sem3152 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 16 + v 20)) ↔ (0 < (v 14 + v 16 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge638 (v : Vars) : (S v 3 4 4 < S v 2 4 5) ↔ sem3154 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 16 + v 23)) ↔ (0 < (v 15 + v 16 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge639 (v : Vars) : (S v 3 4 5 < S v 2 5 5) ↔ sem3156 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 16 + v 25)) ↔ (0 < (2 * v 16 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge640 (v : Vars) : (S v 3 4 6 < S v 2 5 6) ↔ sem3158 v := by
  change ((v 19 + v 21 + v 24) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge641 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 5)) ↔ sem3160 v := by
  change ((v 31 + v 32) < (v 30 + v 33)) ↔ (0 < (v 30 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge642 (v : Vars) : (S v 0 2 3 = S v 2 4 5) ↔ sem8203 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge643 (v : Vars) : (S v 1 4 5 < S v 0 1 3) ↔ sem2618 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge644 (v : Vars) : (S v 0 2 4 = S v 2 3 5) ↔ sem8205 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 16 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge645 (v : Vars) : (S v 1 3 5 < S v 0 1 4) ↔ sem2634 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge646 (v : Vars) : (S v 0 2 5 = S v 2 3 4) ↔ sem8207 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge647 (v : Vars) : (S v 1 3 4 < S v 0 1 5) ↔ sem2650 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge648 (v : Vars) : (S v 0 1 5 < S v 1 3 4) ↔ sem2649 v := by
  change ((v 1 + v 5 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge649 (v : Vars) : (S v 0 2 3 = S v 3 4 5) ↔ sem8210 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge650 (v : Vars) : (S v 0 4 5 < S v 0 0 2) ↔ sem3164 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge651 (v : Vars) : (S v 1 4 5 < S v 0 1 2) ↔ sem3166 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge652 (v : Vars) : (S v 2 4 5 < S v 0 2 2) ↔ sem3168 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge653 (v : Vars) : (S v 0 2 4 < S v 4 4 5) ↔ sem3169 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 23 + v 23)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge654 (v : Vars) : (S v 0 2 5 < S v 4 5 5) ↔ sem3171 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 23 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge655 (v : Vars) : (S v 0 2 6 < S v 4 5 6) ↔ sem3173 v := by
  change ((v 2 + v 6 + v 17) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge656 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 5)) ↔ sem3175 v := by
  change ((v 28 + v 30) < (v 32 + v 33)) ↔ ((v 28 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge657 (v : Vars) : (S v 0 3 4 = S v 2 3 5) ↔ sem8212 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 4 - v 14 - v 16 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 16 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge658 (v : Vars) : (S v 0 2 5 < S v 0 0 4) ↔ sem3180 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge659 (v : Vars) : (S v 1 2 5 < S v 0 1 4) ↔ sem3182 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge660 (v : Vars) : (S v 2 2 5 < S v 0 2 4) ↔ sem3184 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge661 (v : Vars) : (S v 0 4 4 < S v 2 4 5) ↔ sem3185 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 16 + v 23)) ↔ ((2 * v 4 - v 15 - v 16 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge662 (v : Vars) : (S v 0 4 5 < S v 2 5 5) ↔ sem3187 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 16 + v 25)) ↔ ((v 4 + v 5 - 2 * v 16 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge663 (v : Vars) : (S v 0 4 6 < S v 2 5 6) ↔ sem3189 v := by
  change ((v 4 + v 6 + v 24) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 6 - v 16 - v 17 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge664 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 5)) ↔ sem3191 v := by
  change ((v 28 + v 32) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge665 (v : Vars) : (S v 0 3 5 = S v 2 3 4) ↔ sem8214 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge666 (v : Vars) : (S v 0 2 4 < S v 0 0 5) ↔ sem2284 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 5 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge667 (v : Vars) : (S v 1 2 4 < S v 0 1 5) ↔ sem2282 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge668 (v : Vars) : (S v 0 4 5 < S v 2 4 4) ↔ sem2289 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 5 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge669 (v : Vars) : (S v 0 5 5 < S v 2 4 5) ↔ sem2291 v := by
  change ((v 5 + v 5 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 5 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge670 (v : Vars) : (S v 0 5 6 < S v 2 4 6) ↔ sem2293 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 17 + v 24)) ↔ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge671 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 4)) ↔ sem2295 v := by
  change ((v 28 + v 33) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge672 (v : Vars) : (S v 0 1 5 < S v 1 2 4) ↔ sem2281 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge673 (v : Vars) : (S v 0 2 5 < S v 2 2 4) ↔ sem2285 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 5 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge674 (v : Vars) : (S v 0 2 4 = S v 3 4 5) ↔ sem8217 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge675 (v : Vars) : (S v 0 3 5 < S v 0 0 2) ↔ sem3196 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge676 (v : Vars) : (S v 1 3 5 < S v 0 1 2) ↔ sem3198 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge677 (v : Vars) : (S v 2 3 5 < S v 0 2 2) ↔ sem3200 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge678 (v : Vars) : (S v 3 3 5 < S v 0 2 3) ↔ sem3202 v := by
  change ((v 18 + v 20 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge679 (v : Vars) : (S v 0 2 5 < S v 3 5 5) ↔ sem3203 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 20 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge680 (v : Vars) : (S v 0 2 6 < S v 3 5 6) ↔ sem3205 v := by
  change ((v 2 + v 6 + v 17) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge681 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 5)) ↔ sem3207 v := by
  change ((v 28 + v 30) < (v 31 + v 33)) ↔ ((v 28 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge682 (v : Vars) : (S v 0 3 4 = S v 2 4 5) ↔ sem8219 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 4 - v 15 - v 16 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge683 (v : Vars) : (S v 0 2 5 < S v 0 0 3) ↔ sem3212 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge684 (v : Vars) : (S v 1 2 5 < S v 0 1 3) ↔ sem3214 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge685 (v : Vars) : (S v 2 2 5 < S v 0 2 3) ↔ sem3216 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge686 (v : Vars) : (S v 2 3 5 < S v 0 3 3) ↔ sem3218 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge687 (v : Vars) : (S v 0 3 5 < S v 2 5 5) ↔ sem3219 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 16 + v 25)) ↔ ((v 3 + v 5 - 2 * v 16 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge688 (v : Vars) : (S v 0 3 6 < S v 2 5 6) ↔ sem3221 v := by
  change ((v 3 + v 6 + v 21) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge689 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 5)) ↔ sem3223 v := by
  change ((v 28 + v 31) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge690 (v : Vars) : (S v 0 4 5 = S v 2 3 4) ↔ sem8221 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge691 (v : Vars) : (S v 0 2 3 < S v 0 0 5) ↔ sem2156 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 5 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge692 (v : Vars) : (S v 1 2 3 < S v 0 1 5) ↔ sem2154 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge693 (v : Vars) : (S v 0 5 5 < S v 2 3 5) ↔ sem2163 v := by
  change ((v 5 + v 5 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 5 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge694 (v : Vars) : (S v 0 5 6 < S v 2 3 6) ↔ sem2165 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 17 + v 21)) ↔ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge695 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 3)) ↔ sem2167 v := by
  change ((v 28 + v 33) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge696 (v : Vars) : (S v 0 1 5 < S v 1 2 3) ↔ sem2153 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge697 (v : Vars) : (S v 0 2 5 < S v 2 2 3) ↔ sem2157 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 5 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge698 (v : Vars) : (S v 0 3 5 < S v 2 3 3) ↔ sem2159 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 5 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge699 (v : Vars) : (S v 0 2 5 = S v 3 4 5) ↔ sem8224 v := by
  change ((v 2 + v 5 + v 16) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 5 + v 16 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge700 (v : Vars) : (S v 0 3 4 < S v 0 0 2) ↔ sem3228 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge701 (v : Vars) : (S v 1 3 4 < S v 0 1 2) ↔ sem3230 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge702 (v : Vars) : (S v 2 3 4 < S v 0 2 2) ↔ sem3232 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge703 (v : Vars) : (S v 3 3 4 < S v 0 2 3) ↔ sem3234 v := by
  change ((v 18 + v 19 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge704 (v : Vars) : (S v 3 4 4 < S v 0 2 4) ↔ sem3236 v := by
  change ((v 19 + v 19 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge705 (v : Vars) : (S v 0 2 6 < S v 3 4 6) ↔ sem3237 v := by
  change ((v 2 + v 6 + v 17) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge706 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 4)) ↔ sem3239 v := by
  change ((v 28 + v 30) < (v 31 + v 32)) ↔ ((v 28 + v 30 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge707 (v : Vars) : (S v 0 3 5 = S v 2 4 5) ↔ sem8226 v := by
  change ((v 3 + v 5 + v 20) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 5 - v 15 - v 16 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge708 (v : Vars) : (S v 0 2 4 < S v 0 0 3) ↔ sem3244 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge709 (v : Vars) : (S v 1 2 4 < S v 0 1 3) ↔ sem3246 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge710 (v : Vars) : (S v 2 2 4 < S v 0 2 3) ↔ sem3248 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge711 (v : Vars) : (S v 2 3 4 < S v 0 3 3) ↔ sem3250 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge712 (v : Vars) : (S v 2 4 4 < S v 0 3 4) ↔ sem3252 v := by
  change ((v 15 + v 15 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge713 (v : Vars) : (S v 0 3 6 < S v 2 4 6) ↔ sem3253 v := by
  change ((v 3 + v 6 + v 21) < (v 15 + v 17 + v 24)) ↔ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge714 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 4)) ↔ sem3255 v := by
  change ((v 28 + v 31) < (v 30 + v 32)) ↔ ((v 28 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge715 (v : Vars) : (S v 0 4 5 = S v 2 3 5) ↔ sem8228 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge716 (v : Vars) : (S v 0 2 3 < S v 0 0 4) ↔ sem2076 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 4 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge717 (v : Vars) : (S v 1 2 3 < S v 0 1 4) ↔ sem2074 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge718 (v : Vars) : (S v 0 4 6 < S v 2 3 6) ↔ sem2085 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 17 + v 21)) ↔ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge719 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 3)) ↔ sem2087 v := by
  change ((v 28 + v 32) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
