module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge600 (v : Vars) : (S v 0 5 6 < S v 2 4 6) ↔ sem2293 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 17 + v 24)) ↔ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge601 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 4)) ↔ sem2295 v := by
  change ((v 28 + v 33) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge602 (v : Vars) : (S v 0 1 5 < S v 1 2 4) ↔ sem2281 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge603 (v : Vars) : (S v 0 2 5 < S v 2 2 4) ↔ sem2285 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 5 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge604 (v : Vars) : (S v 0 2 4 = S v 3 4 5) ↔ sem8128 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge605 (v : Vars) : (S v 0 3 5 < S v 0 0 2) ↔ sem3068 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge606 (v : Vars) : (S v 1 3 5 < S v 0 1 2) ↔ sem3070 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge607 (v : Vars) : (S v 2 3 5 < S v 0 2 2) ↔ sem3072 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge608 (v : Vars) : (S v 3 3 5 < S v 0 2 3) ↔ sem3074 v := by
  change ((v 18 + v 20 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge609 (v : Vars) : (S v 0 2 5 < S v 3 5 5) ↔ sem3075 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 20 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge610 (v : Vars) : (S v 0 2 6 < S v 3 5 6) ↔ sem3077 v := by
  change ((v 2 + v 6 + v 17) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge611 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 5)) ↔ sem3079 v := by
  change ((v 28 + v 30) < (v 31 + v 33)) ↔ ((v 28 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge612 (v : Vars) : (S v 0 3 4 = S v 2 4 5) ↔ sem8130 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 4 - v 15 - v 16 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge613 (v : Vars) : (S v 0 2 5 < S v 0 0 3) ↔ sem3084 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge614 (v : Vars) : (S v 1 2 5 < S v 0 1 3) ↔ sem3086 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge615 (v : Vars) : (S v 2 2 5 < S v 0 2 3) ↔ sem3088 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge616 (v : Vars) : (S v 2 3 5 < S v 0 3 3) ↔ sem3090 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge617 (v : Vars) : (S v 0 3 5 < S v 2 5 5) ↔ sem3091 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 16 + v 25)) ↔ ((v 3 + v 5 - 2 * v 16 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge618 (v : Vars) : (S v 0 3 6 < S v 2 5 6) ↔ sem3093 v := by
  change ((v 3 + v 6 + v 21) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge619 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 5)) ↔ sem3095 v := by
  change ((v 28 + v 31) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge620 (v : Vars) : (S v 0 4 5 = S v 2 3 4) ↔ sem8132 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge621 (v : Vars) : (S v 0 2 3 < S v 0 0 5) ↔ sem2156 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 5 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge622 (v : Vars) : (S v 1 2 3 < S v 0 1 5) ↔ sem2154 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge623 (v : Vars) : (S v 2 2 3 < S v 0 2 5) ↔ sem2158 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge624 (v : Vars) : (S v 2 3 3 < S v 0 3 5) ↔ sem2160 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge625 (v : Vars) : (S v 0 5 5 < S v 2 3 5) ↔ sem2163 v := by
  change ((v 5 + v 5 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 5 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge626 (v : Vars) : (S v 0 5 6 < S v 2 3 6) ↔ sem2165 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 17 + v 21)) ↔ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge627 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 3)) ↔ sem2167 v := by
  change ((v 28 + v 33) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge628 (v : Vars) : (S v 0 0 5 < S v 0 2 3) ↔ sem2155 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 5 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge629 (v : Vars) : (S v 0 1 5 < S v 1 2 3) ↔ sem2153 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge630 (v : Vars) : (S v 0 2 5 < S v 2 2 3) ↔ sem2157 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 5 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge631 (v : Vars) : (S v 0 3 5 < S v 2 3 3) ↔ sem2159 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 5 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge632 (v : Vars) : (S v 2 3 5 < S v 0 5 5) ↔ sem2164 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge633 (v : Vars) : (S v 2 3 6 < S v 0 5 6) ↔ sem2166 v := by
  change ((v 14 + v 17 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge634 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 5)) ↔ sem2168 v := by
  change ((v 30 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge635 (v : Vars) : (S v 0 2 5 = S v 3 4 5) ↔ sem8135 v := by
  change ((v 2 + v 5 + v 16) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 5 + v 16 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge636 (v : Vars) : (S v 0 3 4 < S v 0 0 2) ↔ sem3100 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge637 (v : Vars) : (S v 1 3 4 < S v 0 1 2) ↔ sem3102 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge638 (v : Vars) : (S v 2 3 4 < S v 0 2 2) ↔ sem3104 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge639 (v : Vars) : (S v 3 3 4 < S v 0 2 3) ↔ sem3106 v := by
  change ((v 18 + v 19 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge640 (v : Vars) : (S v 3 4 4 < S v 0 2 4) ↔ sem3108 v := by
  change ((v 19 + v 19 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge641 (v : Vars) : (S v 0 2 6 < S v 3 4 6) ↔ sem3109 v := by
  change ((v 2 + v 6 + v 17) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge642 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 4)) ↔ sem3111 v := by
  change ((v 28 + v 30) < (v 31 + v 32)) ↔ ((v 28 + v 30 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge643 (v : Vars) : (S v 0 3 5 = S v 2 4 5) ↔ sem8137 v := by
  change ((v 3 + v 5 + v 20) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 5 - v 15 - v 16 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge644 (v : Vars) : (S v 0 2 4 < S v 0 0 3) ↔ sem3116 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge645 (v : Vars) : (S v 1 2 4 < S v 0 1 3) ↔ sem3118 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge646 (v : Vars) : (S v 2 2 4 < S v 0 2 3) ↔ sem3120 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge647 (v : Vars) : (S v 2 3 4 < S v 0 3 3) ↔ sem3122 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge648 (v : Vars) : (S v 2 4 4 < S v 0 3 4) ↔ sem3124 v := by
  change ((v 15 + v 15 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge649 (v : Vars) : (S v 0 3 6 < S v 2 4 6) ↔ sem3125 v := by
  change ((v 3 + v 6 + v 21) < (v 15 + v 17 + v 24)) ↔ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge650 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 4)) ↔ sem3127 v := by
  change ((v 28 + v 31) < (v 30 + v 32)) ↔ ((v 28 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge651 (v : Vars) : (S v 0 4 5 = S v 2 3 5) ↔ sem8139 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge652 (v : Vars) : (S v 0 2 3 < S v 0 0 4) ↔ sem2076 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 4 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge653 (v : Vars) : (S v 1 2 3 < S v 0 1 4) ↔ sem2074 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge654 (v : Vars) : (S v 2 2 3 < S v 0 2 4) ↔ sem2078 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge655 (v : Vars) : (S v 2 3 3 < S v 0 3 4) ↔ sem2080 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge656 (v : Vars) : (S v 2 3 4 < S v 0 4 4) ↔ sem2082 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge657 (v : Vars) : (S v 0 4 6 < S v 2 3 6) ↔ sem2085 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 17 + v 21)) ↔ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge658 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 3)) ↔ sem2087 v := by
  change ((v 28 + v 32) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge659 (v : Vars) : (S v 0 0 4 < S v 0 2 3) ↔ sem2075 v := by
  change ((v 0 + v 4 + v 4) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 4 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge660 (v : Vars) : (S v 0 1 4 < S v 1 2 3) ↔ sem2073 v := by
  change ((v 1 + v 4 + v 10) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge661 (v : Vars) : (S v 0 2 4 < S v 2 2 3) ↔ sem2077 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 4 - v 13 - 2 * v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge662 (v : Vars) : (S v 0 3 4 < S v 2 3 3) ↔ sem2079 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 4 - 2 * v 14 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge663 (v : Vars) : (S v 0 4 4 < S v 2 3 4) ↔ sem2081 v := by
  change ((v 4 + v 4 + v 22) < (v 14 + v 15 + v 19)) ↔ ((2 * v 4 - v 14 - v 15 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge664 (v : Vars) : (S v 2 3 6 < S v 0 4 6) ↔ sem2086 v := by
  change ((v 14 + v 17 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge665 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 4)) ↔ sem2088 v := by
  change ((v 30 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge666 (v : Vars) : (S v 0 2 3 = S v 0 4 6) ↔ sem8143 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 2 + v 3 - v 4 - v 6 + v 14 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 6 + v 14 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge667 (v : Vars) : (S v 1 2 3 < S v 1 4 6) ↔ sem3131 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 12 + v 24)) ↔ ((v 8 + v 9 - v 10 - v 12 + v 14 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge668 (v : Vars) : (S v 2 2 3 < S v 2 4 6) ↔ sem3133 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 13 + 2 * v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge669 (v : Vars) : (S v 2 3 3 < S v 3 4 6) ↔ sem3135 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 14 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge670 (v : Vars) : (S v 2 3 4 < S v 4 4 6) ↔ sem3137 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge671 (v : Vars) : (S v 2 3 5 < S v 4 5 6) ↔ sem3139 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge672 (v : Vars) : (S v 2 3 6 < S v 4 6 6) ↔ sem3141 v := by
  change ((v 14 + v 17 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge673 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 6)) ↔ sem3143 v := by
  change ((v 30 + v 31) < (v 32 + v 34)) ↔ ((v 30 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge674 (v : Vars) : (S v 0 2 4 = S v 0 3 6) ↔ sem8145 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 4 - v 6 + v 15 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 6 + v 15 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge675 (v : Vars) : (S v 1 2 4 < S v 1 3 6) ↔ sem3147 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 10 - v 12 + v 15 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge676 (v : Vars) : (S v 2 2 4 < S v 2 3 6) ↔ sem3149 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge677 (v : Vars) : (S v 2 3 4 < S v 3 3 6) ↔ sem3151 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge678 (v : Vars) : (S v 2 4 4 < S v 3 4 6) ↔ sem3153 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 15 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge679 (v : Vars) : (S v 2 4 5 < S v 3 5 6) ↔ sem3155 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 16 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge680 (v : Vars) : (S v 2 4 6 < S v 3 6 6) ↔ sem3157 v := by
  change ((v 15 + v 17 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 15 + v 17 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge681 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 6)) ↔ sem3159 v := by
  change ((v 30 + v 32) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge682 (v : Vars) : (S v 0 2 6 = S v 0 3 4) ↔ sem8147 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 6 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge683 (v : Vars) : (S v 1 2 6 < S v 1 3 4) ↔ sem3163 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 12 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge684 (v : Vars) : (S v 2 2 6 < S v 2 3 4) ↔ sem3165 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge685 (v : Vars) : (S v 2 3 6 < S v 3 3 4) ↔ sem3167 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 17 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge686 (v : Vars) : (S v 2 4 6 < S v 3 4 4) ↔ sem3169 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 17 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge687 (v : Vars) : (S v 2 5 6 < S v 3 4 5) ↔ sem3171 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge688 (v : Vars) : (S v 2 6 6 < S v 3 4 6) ↔ sem3173 v := by
  change ((v 17 + v 17 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 17 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge689 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 4)) ↔ sem3175 v := by
  change ((v 30 + v 34) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge690 (v : Vars) : (S v 1 3 4 < S v 1 2 6) ↔ sem3164 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 10 + v 12 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge691 (v : Vars) : (S v 2 3 4 < S v 2 2 6) ↔ sem3166 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge692 (v : Vars) : (S v 3 3 4 < S v 2 3 6) ↔ sem3168 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge693 (v : Vars) : (S v 3 4 4 < S v 2 4 6) ↔ sem3170 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge694 (v : Vars) : (S v 3 4 5 < S v 2 5 6) ↔ sem3172 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge695 (v : Vars) : (S v 3 4 6 < S v 2 6 6) ↔ sem3174 v := by
  change ((v 19 + v 21 + v 24) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge696 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 6)) ↔ sem3176 v := by
  change ((v 31 + v 32) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge697 (v : Vars) : (S v 0 2 3 = S v 2 4 6) ↔ sem8150 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge698 (v : Vars) : (S v 1 4 6 < S v 0 1 3) ↔ sem2650 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge699 (v : Vars) : (S v 0 2 4 = S v 2 3 6) ↔ sem8152 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge700 (v : Vars) : (S v 1 3 6 < S v 0 1 4) ↔ sem2666 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge701 (v : Vars) : (S v 0 2 6 = S v 2 3 4) ↔ sem8154 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge702 (v : Vars) : (S v 1 3 4 < S v 0 1 6) ↔ sem2682 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge703 (v : Vars) : (S v 0 1 6 < S v 1 3 4) ↔ sem2681 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge704 (v : Vars) : (S v 0 2 3 = S v 3 4 6) ↔ sem8157 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge705 (v : Vars) : (S v 0 4 6 < S v 0 0 2) ↔ sem3180 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge706 (v : Vars) : (S v 1 4 6 < S v 0 1 2) ↔ sem3182 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge707 (v : Vars) : (S v 2 4 6 < S v 0 2 2) ↔ sem3184 v := by
  change ((v 15 + v 17 + v 24) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge708 (v : Vars) : (S v 0 2 4 < S v 4 4 6) ↔ sem3185 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge709 (v : Vars) : (S v 0 2 5 < S v 4 5 6) ↔ sem3187 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge710 (v : Vars) : (S v 0 2 6 < S v 4 6 6) ↔ sem3189 v := by
  change ((v 2 + v 6 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge711 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 6)) ↔ sem3191 v := by
  change ((v 28 + v 30) < (v 32 + v 34)) ↔ ((v 28 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge712 (v : Vars) : (S v 0 3 4 = S v 2 3 6) ↔ sem8159 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 4 - v 14 - v 17 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 17 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge713 (v : Vars) : (S v 0 2 6 < S v 0 0 4) ↔ sem3196 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge714 (v : Vars) : (S v 1 2 6 < S v 0 1 4) ↔ sem3198 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge715 (v : Vars) : (S v 2 2 6 < S v 0 2 4) ↔ sem3200 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge716 (v : Vars) : (S v 0 4 4 < S v 2 4 6) ↔ sem3201 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 4 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge717 (v : Vars) : (S v 0 4 5 < S v 2 5 6) ↔ sem3203 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 5 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge718 (v : Vars) : (S v 0 4 6 < S v 2 6 6) ↔ sem3205 v := by
  change ((v 4 + v 6 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 4 + v 6 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge719 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 6)) ↔ sem3207 v := by
  change ((v 28 + v 32) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
