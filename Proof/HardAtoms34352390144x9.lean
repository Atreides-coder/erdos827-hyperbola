module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1080 (v : Vars) : (S v 0 2 5 = S v 0 3 6) ↔ sem8320 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 5 - v 6 + v 16 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 5 - v 6 + v 16 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1081 (v : Vars) : (S v 1 2 5 < S v 1 3 6) ↔ sem3483 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 11 - v 12 + v 16 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1082 (v : Vars) : (S v 2 2 5 < S v 2 3 6) ↔ sem3485 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 16 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1083 (v : Vars) : (S v 2 3 5 < S v 3 3 6) ↔ sem3487 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 16 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1084 (v : Vars) : (S v 2 4 5 < S v 3 4 6) ↔ sem3489 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 15 + v 16 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1085 (v : Vars) : (S v 2 5 5 < S v 3 5 6) ↔ sem3491 v := by
  change ((v 16 + v 16 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 16 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1086 (v : Vars) : (S v 2 5 6 < S v 3 6 6) ↔ sem3493 v := by
  change ((v 16 + v 17 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 16 + v 17 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1087 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 6)) ↔ sem3495 v := by
  change ((v 30 + v 33) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1088 (v : Vars) : (S v 0 2 6 = S v 0 3 5) ↔ sem8322 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1089 (v : Vars) : (S v 1 2 6 < S v 1 3 5) ↔ sem3499 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1090 (v : Vars) : (S v 2 2 6 < S v 2 3 5) ↔ sem3501 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 - v 16 + 2 * v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1091 (v : Vars) : (S v 2 3 6 < S v 3 3 5) ↔ sem3503 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 17 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1092 (v : Vars) : (S v 2 4 6 < S v 3 4 5) ↔ sem3505 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1093 (v : Vars) : (S v 2 5 6 < S v 3 5 5) ↔ sem3507 v := by
  change ((v 16 + v 17 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 16 + v 17 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1094 (v : Vars) : (S v 2 6 6 < S v 3 5 6) ↔ sem3509 v := by
  change ((v 17 + v 17 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 17 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1095 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 5)) ↔ sem3511 v := by
  change ((v 30 + v 34) < (v 31 + v 33)) ↔ ((v 30 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1096 (v : Vars) : (S v 1 3 5 < S v 1 2 6) ↔ sem3500 v := by
  change ((v 9 + v 11 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1097 (v : Vars) : (S v 2 3 5 < S v 2 2 6) ↔ sem3502 v := by
  change ((v 14 + v 16 + v 20) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 16 + 2 * v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1098 (v : Vars) : (S v 3 3 5 < S v 2 3 6) ↔ sem3504 v := by
  change ((v 18 + v 20 + v 20) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1099 (v : Vars) : (S v 3 4 5 < S v 2 4 6) ↔ sem3506 v := by
  change ((v 19 + v 20 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1100 (v : Vars) : (S v 3 5 5 < S v 2 5 6) ↔ sem3508 v := by
  change ((v 20 + v 20 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1101 (v : Vars) : (S v 3 5 6 < S v 2 6 6) ↔ sem3510 v := by
  change ((v 20 + v 21 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1102 (v : Vars) : ((L v 3 + L v 5) < (L v 2 + L v 6)) ↔ sem3512 v := by
  change ((v 31 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1103 (v : Vars) : (S v 0 2 3 = S v 2 5 6) ↔ sem8325 v := by
  change ((v 2 + v 3 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1104 (v : Vars) : (S v 0 5 6 < S v 0 0 3) ↔ sem3132 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1105 (v : Vars) : (S v 1 5 6 < S v 0 1 3) ↔ sem3130 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1106 (v : Vars) : (S v 0 3 3 < S v 3 5 6) ↔ sem3135 v := by
  change ((v 3 + v 3 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 3 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1107 (v : Vars) : (S v 0 3 4 < S v 4 5 6) ↔ sem3137 v := by
  change ((v 3 + v 4 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1108 (v : Vars) : (S v 0 3 5 < S v 5 5 6) ↔ sem3139 v := by
  change ((v 3 + v 5 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1109 (v : Vars) : (S v 0 3 6 < S v 5 6 6) ↔ sem3141 v := by
  change ((v 3 + v 6 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1110 (v : Vars) : ((L v 0 + L v 3) < (L v 5 + L v 6)) ↔ sem3143 v := by
  change ((v 28 + v 31) < (v 33 + v 34)) ↔ ((v 28 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1111 (v : Vars) : (S v 0 2 5 = S v 2 3 6) ↔ sem8327 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 5 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1112 (v : Vars) : (S v 0 3 6 < S v 0 0 5) ↔ sem3148 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 + 2 * v 5 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1113 (v : Vars) : (S v 1 3 6 < S v 0 1 5) ↔ sem3146 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 + v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1114 (v : Vars) : (S v 0 3 5 < S v 3 3 6) ↔ sem3151 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 5 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1115 (v : Vars) : (S v 0 4 5 < S v 3 4 6) ↔ sem3153 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 4 + v 5 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1116 (v : Vars) : (S v 0 5 5 < S v 3 5 6) ↔ sem3155 v := by
  change ((v 5 + v 5 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 5 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1117 (v : Vars) : (S v 0 5 6 < S v 3 6 6) ↔ sem3157 v := by
  change ((v 5 + v 6 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 5 + v 6 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1118 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 6)) ↔ sem3159 v := by
  change ((v 28 + v 33) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1119 (v : Vars) : (S v 0 2 6 = S v 2 3 5) ↔ sem8329 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 6 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1120 (v : Vars) : (S v 0 3 5 < S v 0 0 6) ↔ sem3164 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 5 + 2 * v 6 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1121 (v : Vars) : (S v 1 3 5 < S v 0 1 6) ↔ sem3162 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 11 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1122 (v : Vars) : (S v 0 3 6 < S v 3 3 5) ↔ sem3167 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 6 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1123 (v : Vars) : (S v 0 4 6 < S v 3 4 5) ↔ sem3169 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1124 (v : Vars) : (S v 0 5 6 < S v 3 5 5) ↔ sem3171 v := by
  change ((v 5 + v 6 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 5 + v 6 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1125 (v : Vars) : (S v 0 6 6 < S v 3 5 6) ↔ sem3173 v := by
  change ((v 6 + v 6 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 6 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1126 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 5)) ↔ sem3175 v := by
  change ((v 28 + v 34) < (v 31 + v 33)) ↔ ((v 28 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1127 (v : Vars) : (S v 0 0 6 < S v 0 3 5) ↔ sem3163 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 5 + v 20)) ↔ ((v 0 - v 3 - v 5 + 2 * v 6 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1128 (v : Vars) : (S v 0 1 6 < S v 1 3 5) ↔ sem3161 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 11 + v 20)) ↔ ((v 1 + v 6 - v 9 - v 11 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1129 (v : Vars) : (S v 3 3 5 < S v 0 3 6) ↔ sem3168 v := by
  change ((v 18 + v 20 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1130 (v : Vars) : (S v 3 4 5 < S v 0 4 6) ↔ sem3170 v := by
  change ((v 19 + v 20 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1131 (v : Vars) : (S v 3 5 5 < S v 0 5 6) ↔ sem3172 v := by
  change ((v 20 + v 20 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1132 (v : Vars) : (S v 3 5 6 < S v 0 6 6) ↔ sem3174 v := by
  change ((v 20 + v 21 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1133 (v : Vars) : ((L v 3 + L v 5) < (L v 0 + L v 6)) ↔ sem3176 v := by
  change ((v 31 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1134 (v : Vars) : (S v 0 2 3 = S v 3 5 6) ↔ sem8332 v := by
  change ((v 2 + v 3 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1135 (v : Vars) : (S v 1 5 6 < S v 0 1 2) ↔ sem2698 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1136 (v : Vars) : (S v 2 5 6 < S v 0 2 2) ↔ sem2702 v := by
  change ((v 16 + v 17 + v 26) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1137 (v : Vars) : (S v 0 3 5 = S v 2 3 6) ↔ sem8334 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1138 (v : Vars) : (S v 1 2 6 < S v 0 1 5) ↔ sem2714 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1139 (v : Vars) : (S v 2 2 6 < S v 0 2 5) ↔ sem2718 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1140 (v : Vars) : (S v 0 3 6 = S v 2 3 5) ↔ sem8336 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1141 (v : Vars) : (S v 1 2 5 < S v 0 1 6) ↔ sem2730 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1142 (v : Vars) : (S v 0 1 6 < S v 1 2 5) ↔ sem2729 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1143 (v : Vars) : (S v 0 2 5 = S v 3 5 6) ↔ sem8339 v := by
  change ((v 2 + v 5 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1144 (v : Vars) : (S v 3 4 6 < S v 0 2 4) ↔ sem3434 v := by
  change ((v 19 + v 21 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1145 (v : Vars) : (S v 0 3 5 = S v 2 5 6) ↔ sem8341 v := by
  change ((v 3 + v 5 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1146 (v : Vars) : (S v 2 4 6 < S v 0 3 4) ↔ sem3450 v := by
  change ((v 15 + v 17 + v 24) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1147 (v : Vars) : (S v 0 5 6 = S v 2 3 5) ↔ sem8343 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1148 (v : Vars) : (S v 0 4 6 < S v 2 3 4) ↔ sem2225 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1149 (v : Vars) : (S v 0 2 6 = S v 3 5 6) ↔ sem8346 v := by
  change ((v 2 + v 6 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1150 (v : Vars) : (S v 3 4 5 < S v 0 2 4) ↔ sem3322 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1151 (v : Vars) : (S v 3 5 5 < S v 0 2 5) ↔ sem3332 v := by
  change ((v 20 + v 20 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1152 (v : Vars) : (S v 0 3 6 = S v 2 5 6) ↔ sem8348 v := by
  change ((v 3 + v 6 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1153 (v : Vars) : (S v 2 4 5 < S v 0 3 4) ↔ sem3338 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1154 (v : Vars) : (S v 2 5 5 < S v 0 3 5) ↔ sem3348 v := by
  change ((v 16 + v 16 + v 25) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1155 (v : Vars) : (S v 0 5 6 = S v 2 3 6) ↔ sem8350 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1156 (v : Vars) : (S v 0 4 5 < S v 2 3 4) ↔ sem2161 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1157 (v : Vars) : (S v 0 2 6 = S v 0 4 5) ↔ sem8354 v := by
  change ((v 2 + v 6 + v 17) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1158 (v : Vars) : (S v 1 2 6 < S v 1 4 5) ↔ sem3515 v := by
  change ((v 8 + v 12 + v 17) < (v 10 + v 11 + v 23)) ↔ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1159 (v : Vars) : (S v 2 2 6 < S v 2 4 5) ↔ sem3517 v := by
  change ((v 13 + v 17 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 13 - v 15 - v 16 + 2 * v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1160 (v : Vars) : (S v 2 3 6 < S v 3 4 5) ↔ sem3519 v := by
  change ((v 14 + v 17 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1161 (v : Vars) : (S v 2 4 6 < S v 4 4 5) ↔ sem3521 v := by
  change ((v 15 + v 17 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 15 + v 17 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1162 (v : Vars) : (S v 2 5 6 < S v 4 5 5) ↔ sem3523 v := by
  change ((v 16 + v 17 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 16 + v 17 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1163 (v : Vars) : (S v 2 6 6 < S v 4 5 6) ↔ sem3525 v := by
  change ((v 17 + v 17 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 17 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1164 (v : Vars) : ((L v 2 + L v 6) < (L v 4 + L v 5)) ↔ sem3527 v := by
  change ((v 30 + v 34) < (v 32 + v 33)) ↔ ((v 30 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1165 (v : Vars) : (S v 0 2 6 = S v 2 4 5) ↔ sem8356 v := by
  change ((v 2 + v 6 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1166 (v : Vars) : (S v 1 4 5 < S v 0 1 6) ↔ sem3258 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1167 (v : Vars) : (S v 0 4 6 = S v 2 4 5) ↔ sem8358 v := by
  change ((v 4 + v 6 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1168 (v : Vars) : (S v 0 5 6 = S v 2 4 5) ↔ sem8360 v := by
  change ((v 5 + v 6 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1169 (v : Vars) : (S v 0 5 6 = S v 2 4 6) ↔ sem8362 v := by
  change ((v 5 + v 6 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1170 (v : Vars) : (S v 0 3 6 = S v 0 4 5) ↔ sem8365 v := by
  change ((v 3 + v 6 + v 21) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 3 - v 4 - v 5 + v 6 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1171 (v : Vars) : (S v 1 3 6 < S v 1 4 5) ↔ sem3531 v := by
  change ((v 9 + v 12 + v 21) < (v 10 + v 11 + v 23)) ↔ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1172 (v : Vars) : (S v 2 3 6 < S v 2 4 5) ↔ sem3533 v := by
  change ((v 14 + v 17 + v 21) < (v 15 + v 16 + v 23)) ↔ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1173 (v : Vars) : (S v 3 3 6 < S v 3 4 5) ↔ sem3535 v := by
  change ((v 18 + v 21 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 18 - v 19 - v 20 + 2 * v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1174 (v : Vars) : (S v 3 4 6 < S v 4 4 5) ↔ sem3537 v := by
  change ((v 19 + v 21 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 19 + v 21 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1175 (v : Vars) : (S v 3 5 6 < S v 4 5 5) ↔ sem3539 v := by
  change ((v 20 + v 21 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 20 + v 21 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1176 (v : Vars) : (S v 3 6 6 < S v 4 5 6) ↔ sem3541 v := by
  change ((v 21 + v 21 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 21 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1177 (v : Vars) : ((L v 3 + L v 6) < (L v 4 + L v 5)) ↔ sem3543 v := by
  change ((v 31 + v 34) < (v 32 + v 33)) ↔ ((v 31 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1178 (v : Vars) : (S v 0 3 6 = S v 3 4 5) ↔ sem8367 v := by
  change ((v 3 + v 6 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1179 (v : Vars) : (S v 0 4 6 = S v 3 4 5) ↔ sem8369 v := by
  change ((v 4 + v 6 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1180 (v : Vars) : (S v 2 3 5 < S v 0 2 6) ↔ sem3166 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1181 (v : Vars) : (S v 0 5 6 = S v 3 4 5) ↔ sem8371 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1182 (v : Vars) : (S v 0 5 6 = S v 3 4 6) ↔ sem8373 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1183 (v : Vars) : (S v 1 2 6 = S v 1 4 5) ↔ sem8484 v := by
  change ((v 8 + v 12 + v 17) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1184 (v : Vars) : (S v 0 4 5 < S v 0 2 6) ↔ sem3514 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1185 (v : Vars) : (S v 1 2 6 = S v 2 4 5) ↔ sem8486 v := by
  change ((v 8 + v 12 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1186 (v : Vars) : (S v 0 4 5 < S v 0 1 6) ↔ sem3210 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1187 (v : Vars) : (S v 1 4 6 = S v 2 4 5) ↔ sem8488 v := by
  change ((v 10 + v 12 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1188 (v : Vars) : (S v 0 2 5 < S v 0 1 6) ↔ sem2682 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1189 (v : Vars) : (S v 1 5 6 = S v 2 4 5) ↔ sem8490 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1190 (v : Vars) : (S v 0 2 4 < S v 0 1 6) ↔ sem2506 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1191 (v : Vars) : (S v 1 5 6 = S v 2 4 6) ↔ sem8492 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 11 + v 12 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1192 (v : Vars) : (S v 0 2 4 < S v 0 1 5) ↔ sem2298 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1193 (v : Vars) : (S v 1 3 6 = S v 1 4 5) ↔ sem8495 v := by
  change ((v 9 + v 12 + v 21) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1194 (v : Vars) : (S v 0 4 5 < S v 0 3 6) ↔ sem3530 v := by
  change ((v 4 + v 5 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1195 (v : Vars) : (S v 1 3 6 = S v 3 4 5) ↔ sem8497 v := by
  change ((v 9 + v 12 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1196 (v : Vars) : (S v 1 4 6 = S v 3 4 5) ↔ sem8499 v := by
  change ((v 10 + v 12 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 10 + v 12 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1197 (v : Vars) : (S v 0 3 5 < S v 0 1 6) ↔ sem3114 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 5 + v 6 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1198 (v : Vars) : (S v 1 3 5 < S v 1 1 6) ↔ sem3116 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 11 + 2 * v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1199 (v : Vars) : (S v 2 3 5 < S v 1 2 6) ↔ sem3118 v := by
  change ((v 14 + v 16 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
