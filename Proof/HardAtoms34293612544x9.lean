module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1080 (v : Vars) : (S v 1 4 6 < S v 1 1 2) ↔ sem3486 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1081 (v : Vars) : (S v 2 4 6 < S v 1 2 2) ↔ sem3488 v := by
  change ((v 15 + v 17 + v 24) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1082 (v : Vars) : (S v 1 2 4 < S v 4 4 6) ↔ sem3489 v := by
  change ((v 8 + v 10 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 8 + v 10 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1083 (v : Vars) : (S v 1 2 5 < S v 4 5 6) ↔ sem3491 v := by
  change ((v 8 + v 11 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1084 (v : Vars) : (S v 1 2 6 < S v 4 6 6) ↔ sem3493 v := by
  change ((v 8 + v 12 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1085 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 6)) ↔ sem3495 v := by
  change ((v 29 + v 30) < (v 32 + v 34)) ↔ ((v 29 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1086 (v : Vars) : (S v 1 3 4 = S v 2 3 6) ↔ sem8314 v := by
  change ((v 9 + v 10 + v 19) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 9 + v 10 - v 14 - v 17 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 9 + v 10 - v 14 - v 17 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1087 (v : Vars) : (S v 0 2 6 < S v 0 1 4) ↔ sem3500 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 + v 4 - v 6 + v 10 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1088 (v : Vars) : (S v 1 2 6 < S v 1 1 4) ↔ sem3502 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 + 2 * v 10 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1089 (v : Vars) : (S v 2 2 6 < S v 1 2 4) ↔ sem3504 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 + v 15 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1090 (v : Vars) : (S v 1 4 4 < S v 2 4 6) ↔ sem3505 v := by
  change ((v 10 + v 10 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 10 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1091 (v : Vars) : (S v 1 4 5 < S v 2 5 6) ↔ sem3507 v := by
  change ((v 10 + v 11 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1092 (v : Vars) : (S v 1 4 6 < S v 2 6 6) ↔ sem3509 v := by
  change ((v 10 + v 12 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 10 + v 12 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1093 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 6)) ↔ sem3511 v := by
  change ((v 29 + v 32) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1094 (v : Vars) : (S v 1 3 6 = S v 2 3 4) ↔ sem8316 v := by
  change ((v 9 + v 12 + v 21) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 9 + v 12 - v 14 - v 15 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 14 - v 15 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1095 (v : Vars) : (S v 0 2 4 < S v 0 1 6) ↔ sem2314 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1096 (v : Vars) : (S v 1 2 4 < S v 1 1 6) ↔ sem2316 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1097 (v : Vars) : (S v 2 2 4 < S v 1 2 6) ↔ sem2318 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1098 (v : Vars) : (S v 1 4 6 < S v 2 4 4) ↔ sem2321 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 12 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1099 (v : Vars) : (S v 1 5 6 < S v 2 4 5) ↔ sem2323 v := by
  change ((v 11 + v 12 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1100 (v : Vars) : (S v 1 6 6 < S v 2 4 6) ↔ sem2325 v := by
  change ((v 12 + v 12 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 12 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1101 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 4)) ↔ sem2327 v := by
  change ((v 29 + v 34) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1102 (v : Vars) : (S v 0 1 6 < S v 0 2 4) ↔ sem2313 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 4 + v 15)) ↔ ((v 1 - v 2 - v 4 + v 6 + v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1103 (v : Vars) : (S v 1 1 6 < S v 1 2 4) ↔ sem2315 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1104 (v : Vars) : (S v 1 2 6 < S v 2 2 4) ↔ sem2317 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 12 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1105 (v : Vars) : (S v 2 4 4 < S v 1 4 6) ↔ sem2322 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1106 (v : Vars) : (S v 2 4 5 < S v 1 5 6) ↔ sem2324 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1107 (v : Vars) : (S v 2 4 6 < S v 1 6 6) ↔ sem2326 v := by
  change ((v 15 + v 17 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1108 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 6)) ↔ sem2328 v := by
  change ((v 30 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1109 (v : Vars) : (S v 1 2 4 = S v 3 4 6) ↔ sem8319 v := by
  change ((v 8 + v 10 + v 15) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 8 + v 10 + v 15 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1110 (v : Vars) : (S v 0 3 6 < S v 0 1 2) ↔ sem3516 v := by
  change ((v 3 + v 6 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 3 - v 6 + v 8 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1111 (v : Vars) : (S v 1 3 6 < S v 1 1 2) ↔ sem3518 v := by
  change ((v 9 + v 12 + v 21) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1112 (v : Vars) : (S v 2 3 6 < S v 1 2 2) ↔ sem3520 v := by
  change ((v 14 + v 17 + v 21) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1113 (v : Vars) : (S v 3 3 6 < S v 1 2 3) ↔ sem3522 v := by
  change ((v 18 + v 21 + v 21) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1114 (v : Vars) : (S v 1 2 5 < S v 3 5 6) ↔ sem3523 v := by
  change ((v 8 + v 11 + v 16) < (v 20 + v 21 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1115 (v : Vars) : (S v 1 2 6 < S v 3 6 6) ↔ sem3525 v := by
  change ((v 8 + v 12 + v 17) < (v 21 + v 21 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1116 (v : Vars) : ((L v 1 + L v 2) < (L v 3 + L v 6)) ↔ sem3527 v := by
  change ((v 29 + v 30) < (v 31 + v 34)) ↔ ((v 29 + v 30 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1117 (v : Vars) : (S v 1 3 4 = S v 2 4 6) ↔ sem8321 v := by
  change ((v 9 + v 10 + v 19) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 9 + v 10 - v 15 - v 17 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 9 + v 10 - v 15 - v 17 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1118 (v : Vars) : (S v 0 2 6 < S v 0 1 3) ↔ sem3532 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 - v 2 + v 3 - v 6 + v 9 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1119 (v : Vars) : (S v 1 2 6 < S v 1 1 3) ↔ sem3534 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 - v 8 + 2 * v 9 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1120 (v : Vars) : (S v 2 2 6 < S v 1 2 3) ↔ sem3536 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 - v 13 + v 14 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1121 (v : Vars) : (S v 2 3 6 < S v 1 3 3) ↔ sem3538 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 9 + v 18)) ↔ (0 < (2 * v 9 - v 14 - v 17 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1122 (v : Vars) : (S v 1 3 5 < S v 2 5 6) ↔ sem3539 v := by
  change ((v 9 + v 11 + v 20) < (v 16 + v 17 + v 26)) ↔ ((v 9 + v 11 - v 16 - v 17 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1123 (v : Vars) : (S v 1 3 6 < S v 2 6 6) ↔ sem3541 v := by
  change ((v 9 + v 12 + v 21) < (v 17 + v 17 + v 27)) ↔ ((v 9 + v 12 - 2 * v 17 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1124 (v : Vars) : ((L v 1 + L v 3) < (L v 2 + L v 6)) ↔ sem3543 v := by
  change ((v 29 + v 31) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1125 (v : Vars) : (S v 1 4 6 = S v 2 3 4) ↔ sem8323 v := by
  change ((v 10 + v 12 + v 24) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 10 + v 12 - v 14 - v 15 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 14 - v 15 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1126 (v : Vars) : (S v 0 2 3 < S v 0 1 6) ↔ sem2202 v := by
  change ((v 2 + v 3 + v 14) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 3 + v 6 + v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1127 (v : Vars) : (S v 1 2 3 < S v 1 1 6) ↔ sem2204 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1128 (v : Vars) : (S v 2 2 3 < S v 1 2 6) ↔ sem2206 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1129 (v : Vars) : (S v 2 3 3 < S v 1 3 6) ↔ sem2208 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1130 (v : Vars) : (S v 1 5 6 < S v 2 3 5) ↔ sem2211 v := by
  change ((v 11 + v 12 + v 26) < (v 14 + v 16 + v 20)) ↔ ((v 11 + v 12 - v 14 - v 16 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1131 (v : Vars) : (S v 1 6 6 < S v 2 3 6) ↔ sem2213 v := by
  change ((v 12 + v 12 + v 27) < (v 14 + v 17 + v 21)) ↔ ((2 * v 12 - v 14 - v 17 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1132 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 3)) ↔ sem2215 v := by
  change ((v 29 + v 34) < (v 30 + v 31)) ↔ ((v 29 - v 30 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1133 (v : Vars) : (S v 0 1 6 < S v 0 2 3) ↔ sem2201 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 3 + v 14)) ↔ ((v 1 - v 2 - v 3 + v 6 + v 12 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1134 (v : Vars) : (S v 1 1 6 < S v 1 2 3) ↔ sem2203 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 9 + v 14)) ↔ ((v 7 - v 8 - v 9 + 2 * v 12 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1135 (v : Vars) : (S v 1 2 6 < S v 2 2 3) ↔ sem2205 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 14 + v 14)) ↔ ((v 8 + v 12 - v 13 - 2 * v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1136 (v : Vars) : (S v 1 3 6 < S v 2 3 3) ↔ sem2207 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 14 + v 18)) ↔ ((v 9 + v 12 - 2 * v 14 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1137 (v : Vars) : (S v 2 3 5 < S v 1 5 6) ↔ sem2212 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1138 (v : Vars) : (S v 2 3 6 < S v 1 6 6) ↔ sem2214 v := by
  change ((v 14 + v 17 + v 21) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1139 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 6)) ↔ sem2216 v := by
  change ((v 30 + v 31) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1140 (v : Vars) : (S v 1 2 6 = S v 3 4 6) ↔ sem8326 v := by
  change ((v 8 + v 12 + v 17) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 8 + v 12 + v 17 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1141 (v : Vars) : (S v 3 4 5 < S v 1 2 5) ↔ sem3450 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1142 (v : Vars) : (S v 1 3 6 = S v 2 4 6) ↔ sem8328 v := by
  change ((v 9 + v 12 + v 21) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 9 + v 12 - v 15 - v 17 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 15 - v 17 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1143 (v : Vars) : (S v 2 4 5 < S v 1 3 5) ↔ sem3466 v := by
  change ((v 15 + v 16 + v 23) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 15 - v 16 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1144 (v : Vars) : (S v 1 4 6 = S v 2 3 6) ↔ sem8330 v := by
  change ((v 10 + v 12 + v 24) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 10 + v 12 - v 14 - v 17 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1145 (v : Vars) : (S v 2 3 5 < S v 1 4 5) ↔ sem2068 v := by
  change ((v 14 + v 16 + v 20) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1146 (v : Vars) : (S v 1 4 5 < S v 2 3 5) ↔ sem2067 v := by
  change ((v 10 + v 11 + v 23) < (v 14 + v 16 + v 20)) ↔ ((v 10 + v 11 - v 14 - v 16 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1147 (v : Vars) : (S v 1 2 3 = S v 1 5 6) ↔ sem8334 v := by
  change ((v 8 + v 9 + v 14) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 8 + v 9 - v 11 - v 12 + v 14 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 - v 11 - v 12 + v 14 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1148 (v : Vars) : (S v 0 5 6 < S v 0 2 3) ↔ sem3242 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 5 - v 6 + v 14 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1149 (v : Vars) : (S v 1 2 5 = S v 1 3 6) ↔ sem8336 v := by
  change ((v 8 + v 11 + v 16) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 8 - v 9 + v 11 - v 12 + v 16 - v 21) < 0) ∧ ¬ (0 < (v 8 - v 9 + v 11 - v 12 + v 16 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1150 (v : Vars) : (S v 0 3 6 < S v 0 2 5) ↔ sem3258 v := by
  change ((v 3 + v 6 + v 21) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 + v 5 - v 6 + v 16 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1151 (v : Vars) : (S v 1 2 6 = S v 1 3 5) ↔ sem8338 v := by
  change ((v 8 + v 12 + v 17) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1152 (v : Vars) : (S v 0 3 5 < S v 0 2 6) ↔ sem3274 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1153 (v : Vars) : (S v 0 2 6 < S v 0 3 5) ↔ sem3273 v := by
  change ((v 2 + v 6 + v 17) < (v 3 + v 5 + v 20)) ↔ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1154 (v : Vars) : (S v 1 2 3 = S v 2 5 6) ↔ sem8341 v := by
  change ((v 8 + v 9 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 8 + v 9 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1155 (v : Vars) : (S v 0 5 6 < S v 0 1 3) ↔ sem2762 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 5 - v 6 + v 9 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1156 (v : Vars) : (S v 1 5 6 < S v 1 1 3) ↔ sem2764 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 + 2 * v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1157 (v : Vars) : (S v 1 3 3 < S v 3 5 6) ↔ sem2767 v := by
  change ((v 9 + v 9 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 9 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1158 (v : Vars) : (S v 1 3 4 < S v 4 5 6) ↔ sem2769 v := by
  change ((v 9 + v 10 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 10 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1159 (v : Vars) : (S v 1 3 5 < S v 5 5 6) ↔ sem2771 v := by
  change ((v 9 + v 11 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 9 + v 11 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1160 (v : Vars) : (S v 1 3 6 < S v 5 6 6) ↔ sem2773 v := by
  change ((v 9 + v 12 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 9 + v 12 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1161 (v : Vars) : ((L v 1 + L v 3) < (L v 5 + L v 6)) ↔ sem2775 v := by
  change ((v 29 + v 31) < (v 33 + v 34)) ↔ ((v 29 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1162 (v : Vars) : (S v 1 2 5 = S v 2 3 6) ↔ sem8343 v := by
  change ((v 8 + v 11 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 8 + v 11 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1163 (v : Vars) : (S v 0 3 6 < S v 0 1 5) ↔ sem2778 v := by
  change ((v 3 + v 6 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 + v 5 - v 6 + v 11 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1164 (v : Vars) : (S v 1 3 6 < S v 1 1 5) ↔ sem2780 v := by
  change ((v 9 + v 12 + v 21) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 + 2 * v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1165 (v : Vars) : (S v 1 3 5 < S v 3 3 6) ↔ sem2783 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 9 + v 11 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1166 (v : Vars) : (S v 1 4 5 < S v 3 4 6) ↔ sem2785 v := by
  change ((v 10 + v 11 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 10 + v 11 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1167 (v : Vars) : (S v 1 5 5 < S v 3 5 6) ↔ sem2787 v := by
  change ((v 11 + v 11 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 11 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1168 (v : Vars) : (S v 1 5 6 < S v 3 6 6) ↔ sem2789 v := by
  change ((v 11 + v 12 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 11 + v 12 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1169 (v : Vars) : ((L v 1 + L v 5) < (L v 3 + L v 6)) ↔ sem2791 v := by
  change ((v 29 + v 33) < (v 31 + v 34)) ↔ ((v 29 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1170 (v : Vars) : (S v 1 2 6 = S v 2 3 5) ↔ sem8345 v := by
  change ((v 8 + v 12 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 8 + v 12 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1171 (v : Vars) : (S v 0 3 5 < S v 0 1 6) ↔ sem2794 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 5 + v 6 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1172 (v : Vars) : (S v 1 3 5 < S v 1 1 6) ↔ sem2796 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 11 + 2 * v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1173 (v : Vars) : (S v 1 3 6 < S v 3 3 5) ↔ sem2799 v := by
  change ((v 9 + v 12 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 12 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1174 (v : Vars) : (S v 1 4 6 < S v 3 4 5) ↔ sem2801 v := by
  change ((v 10 + v 12 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 10 + v 12 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1175 (v : Vars) : (S v 1 5 6 < S v 3 5 5) ↔ sem2803 v := by
  change ((v 11 + v 12 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 11 + v 12 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1176 (v : Vars) : (S v 1 6 6 < S v 3 5 6) ↔ sem2805 v := by
  change ((v 12 + v 12 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 12 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1177 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 5)) ↔ sem2807 v := by
  change ((v 29 + v 34) < (v 31 + v 33)) ↔ ((v 29 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1178 (v : Vars) : (S v 0 1 6 < S v 0 3 5) ↔ sem2793 v := by
  change ((v 1 + v 6 + v 12) < (v 3 + v 5 + v 20)) ↔ ((v 1 - v 3 - v 5 + v 6 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1179 (v : Vars) : (S v 1 1 6 < S v 1 3 5) ↔ sem2795 v := by
  change ((v 7 + v 12 + v 12) < (v 9 + v 11 + v 20)) ↔ ((v 7 - v 9 - v 11 + 2 * v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1180 (v : Vars) : (S v 3 3 5 < S v 1 3 6) ↔ sem2800 v := by
  change ((v 18 + v 20 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1181 (v : Vars) : (S v 3 4 5 < S v 1 4 6) ↔ sem2802 v := by
  change ((v 19 + v 20 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1182 (v : Vars) : (S v 3 5 5 < S v 1 5 6) ↔ sem2804 v := by
  change ((v 20 + v 20 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1183 (v : Vars) : (S v 3 5 6 < S v 1 6 6) ↔ sem2806 v := by
  change ((v 20 + v 21 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1184 (v : Vars) : ((L v 3 + L v 5) < (L v 1 + L v 6)) ↔ sem2808 v := by
  change ((v 31 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1185 (v : Vars) : (S v 1 2 3 = S v 3 5 6) ↔ sem8348 v := by
  change ((v 8 + v 9 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 9 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1186 (v : Vars) : (S v 0 5 6 < S v 0 1 2) ↔ sem3548 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 5 - v 6 + v 8 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1187 (v : Vars) : (S v 1 5 6 < S v 1 1 2) ↔ sem3550 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1188 (v : Vars) : (S v 2 5 6 < S v 1 2 2) ↔ sem3552 v := by
  change ((v 16 + v 17 + v 26) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1189 (v : Vars) : (S v 1 2 4 < S v 4 5 6) ↔ sem3553 v := by
  change ((v 8 + v 10 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1190 (v : Vars) : (S v 1 2 5 < S v 5 5 6) ↔ sem3555 v := by
  change ((v 8 + v 11 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1191 (v : Vars) : (S v 1 2 6 < S v 5 6 6) ↔ sem3557 v := by
  change ((v 8 + v 12 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1192 (v : Vars) : ((L v 1 + L v 2) < (L v 5 + L v 6)) ↔ sem3559 v := by
  change ((v 29 + v 30) < (v 33 + v 34)) ↔ ((v 29 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1193 (v : Vars) : (S v 1 3 5 = S v 2 3 6) ↔ sem8350 v := by
  change ((v 9 + v 11 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 9 + v 11 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1194 (v : Vars) : (S v 0 2 6 < S v 0 1 5) ↔ sem3564 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 + v 5 - v 6 + v 11 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1195 (v : Vars) : (S v 1 2 6 < S v 1 1 5) ↔ sem3566 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 + 2 * v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1196 (v : Vars) : (S v 2 2 6 < S v 1 2 5) ↔ sem3568 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1197 (v : Vars) : (S v 1 4 5 < S v 2 4 6) ↔ sem3569 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1198 (v : Vars) : (S v 1 5 5 < S v 2 5 6) ↔ sem3571 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 11 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1199 (v : Vars) : (S v 1 5 6 < S v 2 6 6) ↔ sem3573 v := by
  change ((v 11 + v 12 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 11 + v 12 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
