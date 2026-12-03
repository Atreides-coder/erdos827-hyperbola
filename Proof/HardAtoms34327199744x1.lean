module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge120 (v : Vars) : (S v 0 3 4 < S v 0 4 4) ↔ sem1953 v := by
  change ((v 3 + v 4 + v 19) < (v 4 + v 4 + v 22)) ↔ ((v 3 - v 4 + v 19 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge121 (v : Vars) : (0 < (L v 4 + L v 3 + L v 0 + L v 4)) ↔ sem1652 v := by
  change (0 < (v 32 + v 31 + v 28 + v 32)) ↔ (0 < (v 28 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge122 (v : Vars) : (S v 1 3 3 < S v 1 3 4) ↔ sem1955 v := by
  change ((v 9 + v 9 + v 18) < (v 9 + v 10 + v 19)) ↔ ((v 9 - v 10 + v 18 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge123 (v : Vars) : (0 < (L v 4 + L v 3 + L v 1 + L v 3)) ↔ sem1758 v := by
  change (0 < (v 32 + v 31 + v 29 + v 31)) ↔ (0 < (v 29 + 2 * v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge124 (v : Vars) : (S v 1 3 3 = S v 1 3 4) ↔ sem6820 v := by
  change ((v 9 + v 9 + v 18) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 9 - v 10 + v 18 - v 19) < 0) ∧ ¬ (0 < (v 9 - v 10 + v 18 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge125 (v : Vars) : ((L v 4 + L v 3 + L v 1 + L v 3) = 0) ↔ sem5261 v := by
  change ((v 32 + v 31 + v 29 + v 31) = 0) ↔ ¬ ((v 29 + 2 * v 31 + v 32) < 0) ∧ ¬ (0 < (v 29 + 2 * v 31 + v 32))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge126 (v : Vars) : (S v 1 3 4 < S v 1 4 4) ↔ sem1957 v := by
  change ((v 9 + v 10 + v 19) < (v 10 + v 10 + v 22)) ↔ ((v 9 - v 10 + v 19 - v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge127 (v : Vars) : (0 < (L v 4 + L v 3 + L v 1 + L v 4)) ↔ sem1770 v := by
  change (0 < (v 32 + v 31 + v 29 + v 32)) ↔ (0 < (v 29 + v 31 + 2 * v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge128 (v : Vars) : (S v 1 3 4 = S v 1 4 4) ↔ sem6827 v := by
  change ((v 9 + v 10 + v 19) = (v 10 + v 10 + v 22)) ↔ ¬ ((v 9 - v 10 + v 19 - v 22) < 0) ∧ ¬ (0 < (v 9 - v 10 + v 19 - v 22))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge129 (v : Vars) : ((L v 4 + L v 3 + L v 1 + L v 4) = 0) ↔ sem5285 v := by
  change ((v 32 + v 31 + v 29 + v 32) = 0) ↔ ¬ ((v 29 + v 31 + 2 * v 32) < 0) ∧ ¬ (0 < (v 29 + v 31 + 2 * v 32))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge130 (v : Vars) : (S v 2 2 3 < S v 2 2 4) ↔ sem1959 v := by
  change ((v 13 + v 14 + v 14) < (v 13 + v 15 + v 15)) ↔ ((v 14 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge131 (v : Vars) : (0 < (L v 4 + L v 3 + L v 2 + L v 2)) ↔ sem1844 v := by
  change (0 < (v 32 + v 31 + v 30 + v 30)) ↔ (0 < (2 * v 30 + v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge132 (v : Vars) : (S v 0 3 3 < S v 0 3 5) ↔ sem1989 v := by
  change ((v 3 + v 3 + v 18) < (v 3 + v 5 + v 20)) ↔ ((v 3 - v 5 + v 18 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge133 (v : Vars) : (0 < (L v 5 + L v 3 + L v 0 + L v 3)) ↔ sem1644 v := by
  change (0 < (v 33 + v 31 + v 28 + v 31)) ↔ (0 < (v 28 + 2 * v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge134 (v : Vars) : (S v 0 3 3 = S v 0 3 5) ↔ sem6984 v := by
  change ((v 3 + v 3 + v 18) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 3 - v 5 + v 18 - v 20) < 0) ∧ ¬ (0 < (v 3 - v 5 + v 18 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge135 (v : Vars) : ((L v 5 + L v 3 + L v 0 + L v 3) = 0) ↔ sem4234 v := by
  change ((v 33 + v 31 + v 28 + v 31) = 0) ↔ ¬ ((v 28 + 2 * v 31 + v 33) < 0) ∧ ¬ (0 < (v 28 + 2 * v 31 + v 33))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge136 (v : Vars) : (S v 1 3 3 < S v 1 3 5) ↔ sem1991 v := by
  change ((v 9 + v 9 + v 18) < (v 9 + v 11 + v 20)) ↔ ((v 9 - v 11 + v 18 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge137 (v : Vars) : (0 < (L v 5 + L v 3 + L v 1 + L v 3)) ↔ sem1762 v := by
  change (0 < (v 33 + v 31 + v 29 + v 31)) ↔ (0 < (v 29 + 2 * v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge138 (v : Vars) : (S v 2 2 3 < S v 2 2 5) ↔ sem1993 v := by
  change ((v 13 + v 14 + v 14) < (v 13 + v 16 + v 16)) ↔ ((v 14 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge139 (v : Vars) : (0 < (L v 5 + L v 3 + L v 2 + L v 2)) ↔ sem1848 v := by
  change (0 < (v 33 + v 31 + v 30 + v 30)) ↔ (0 < (2 * v 30 + v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge140 (v : Vars) : (S v 1 1 5 < S v 1 1 6) ↔ sem2049 v := by
  change ((v 7 + v 11 + v 11) < (v 7 + v 12 + v 12)) ↔ ((v 11 - v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge141 (v : Vars) : (0 < (L v 6 + L v 5 + L v 1 + L v 1)) ↔ sem1808 v := by
  change (0 < (v 34 + v 33 + v 29 + v 29)) ↔ (0 < (2 * v 29 + v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge142 (v : Vars) : (S v 1 1 5 = S v 1 1 6) ↔ sem7814 v := by
  change ((v 7 + v 11 + v 11) = (v 7 + v 12 + v 12)) ↔ ¬ ((v 11 - v 12) < 0) ∧ ¬ (0 < (v 11 - v 12))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge143 (v : Vars) : ((L v 6 + L v 5 + L v 1 + L v 1) = 0) ↔ sem5625 v := by
  change ((v 34 + v 33 + v 29 + v 29) = 0) ↔ ¬ ((2 * v 29 + v 33 + v 34) < 0) ∧ ¬ (0 < (2 * v 29 + v 33 + v 34))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge144 (v : Vars) : (S v 0 1 4 = S v 0 2 3) ↔ sem7961 v := by
  change ((v 1 + v 4 + v 10) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 4 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 4 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge145 (v : Vars) : (S v 1 2 3 < S v 1 1 4) ↔ sem2060 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge146 (v : Vars) : (S v 2 2 3 < S v 1 2 4) ↔ sem2062 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge147 (v : Vars) : (S v 2 3 3 < S v 1 3 4) ↔ sem2064 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge148 (v : Vars) : (S v 2 3 4 < S v 1 4 4) ↔ sem2066 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge149 (v : Vars) : (S v 2 3 5 < S v 1 4 5) ↔ sem2068 v := by
  change ((v 14 + v 16 + v 20) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge150 (v : Vars) : (S v 2 3 6 < S v 1 4 6) ↔ sem2070 v := by
  change ((v 14 + v 17 + v 21) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge151 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 4)) ↔ sem2072 v := by
  change ((v 30 + v 31) < (v 29 + v 32)) ↔ (0 < (v 29 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge152 (v : Vars) : (S v 0 1 4 = S v 1 2 3) ↔ sem7963 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge153 (v : Vars) : (S v 0 0 4 < S v 0 2 3) ↔ sem2075 v := by
  change ((v 0 + v 4 + v 4) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 4 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge154 (v : Vars) : (S v 2 2 3 < S v 0 2 4) ↔ sem2078 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge155 (v : Vars) : (S v 2 3 3 < S v 0 3 4) ↔ sem2080 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge156 (v : Vars) : (S v 2 3 4 < S v 0 4 4) ↔ sem2082 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge157 (v : Vars) : (S v 2 3 5 < S v 0 4 5) ↔ sem2084 v := by
  change ((v 14 + v 16 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge158 (v : Vars) : (S v 2 3 6 < S v 0 4 6) ↔ sem2086 v := by
  change ((v 14 + v 17 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge159 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 4)) ↔ sem2088 v := by
  change ((v 30 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge160 (v : Vars) : (S v 0 2 4 = S v 1 2 3) ↔ sem7965 v := by
  change ((v 2 + v 4 + v 15) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 4 - v 8 - v 9 - v 14 + v 15) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 8 - v 9 - v 14 + v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge161 (v : Vars) : (S v 0 0 4 < S v 0 1 3) ↔ sem2091 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 4 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge162 (v : Vars) : (S v 0 1 4 < S v 1 1 3) ↔ sem2093 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 4 - v 7 - 2 * v 9 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge163 (v : Vars) : (S v 1 3 3 < S v 0 3 4) ↔ sem2096 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 9 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge164 (v : Vars) : (S v 1 3 4 < S v 0 4 4) ↔ sem2098 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 9 - v 10 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge165 (v : Vars) : (S v 1 3 5 < S v 0 4 5) ↔ sem2100 v := by
  change ((v 9 + v 11 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge166 (v : Vars) : (S v 1 3 6 < S v 0 4 6) ↔ sem2102 v := by
  change ((v 9 + v 12 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge167 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 4)) ↔ sem2104 v := by
  change ((v 29 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge168 (v : Vars) : (S v 0 3 4 = S v 1 2 3) ↔ sem7967 v := by
  change ((v 3 + v 4 + v 19) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 8 - v 9 - v 14 + v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge169 (v : Vars) : (S v 0 0 4 < S v 0 1 2) ↔ sem2107 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 4 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge170 (v : Vars) : (S v 0 1 4 < S v 1 1 2) ↔ sem2109 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 4 - v 7 - 2 * v 8 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge171 (v : Vars) : (S v 0 2 4 < S v 1 2 2) ↔ sem2111 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 4 - 2 * v 8 - v 13 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge172 (v : Vars) : (S v 1 2 4 < S v 0 4 4) ↔ sem2114 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 8 - v 10 - v 15 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge173 (v : Vars) : (S v 1 2 5 < S v 0 4 5) ↔ sem2116 v := by
  change ((v 8 + v 11 + v 16) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge174 (v : Vars) : (S v 1 2 6 < S v 0 4 6) ↔ sem2118 v := by
  change ((v 8 + v 12 + v 17) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge175 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 4)) ↔ sem2120 v := by
  change ((v 29 + v 30) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 30 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge176 (v : Vars) : (S v 0 3 4 = S v 1 2 4) ↔ sem7969 v := by
  change ((v 3 + v 4 + v 19) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 3 + v 4 - v 8 - v 10 - v 15 + v 19) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 8 - v 10 - v 15 + v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge177 (v : Vars) : (S v 0 0 3 < S v 0 1 2) ↔ sem2123 v := by
  change ((v 0 + v 3 + v 3) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 3 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge178 (v : Vars) : (S v 0 1 3 < S v 1 1 2) ↔ sem2125 v := by
  change ((v 1 + v 3 + v 9) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 3 - v 7 - 2 * v 8 + v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge179 (v : Vars) : (S v 0 2 3 < S v 1 2 2) ↔ sem2127 v := by
  change ((v 2 + v 3 + v 14) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 3 - 2 * v 8 - v 13 + v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge180 (v : Vars) : (S v 0 3 3 < S v 1 2 3) ↔ sem2129 v := by
  change ((v 3 + v 3 + v 18) < (v 8 + v 9 + v 14)) ↔ ((2 * v 3 - v 8 - v 9 - v 14 + v 18) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge181 (v : Vars) : (S v 1 2 5 < S v 0 3 5) ↔ sem2132 v := by
  change ((v 8 + v 11 + v 16) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 8 - v 11 - v 16 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge182 (v : Vars) : (S v 1 2 6 < S v 0 3 6) ↔ sem2134 v := by
  change ((v 8 + v 12 + v 17) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 8 - v 12 - v 17 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge183 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 3)) ↔ sem2136 v := by
  change ((v 29 + v 30) < (v 28 + v 31)) ↔ (0 < (v 28 - v 29 - v 30 + v 31))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge184 (v : Vars) : (S v 0 1 5 = S v 0 2 3) ↔ sem7972 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 5 + v 11 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 5 + v 11 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge185 (v : Vars) : (S v 1 2 3 < S v 1 1 5) ↔ sem2140 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge186 (v : Vars) : (S v 2 2 3 < S v 1 2 5) ↔ sem2142 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge187 (v : Vars) : (S v 2 3 3 < S v 1 3 5) ↔ sem2144 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge188 (v : Vars) : (S v 2 3 4 < S v 1 4 5) ↔ sem2146 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge189 (v : Vars) : (S v 2 3 5 < S v 1 5 5) ↔ sem2148 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge190 (v : Vars) : (S v 2 3 6 < S v 1 5 6) ↔ sem2150 v := by
  change ((v 14 + v 17 + v 21) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge191 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 5)) ↔ sem2152 v := by
  change ((v 30 + v 31) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge192 (v : Vars) : (S v 0 1 5 = S v 1 2 3) ↔ sem7974 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge193 (v : Vars) : (S v 0 0 5 < S v 0 2 3) ↔ sem2155 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 5 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge194 (v : Vars) : (S v 2 2 3 < S v 0 2 5) ↔ sem2158 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge195 (v : Vars) : (S v 2 3 3 < S v 0 3 5) ↔ sem2160 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge196 (v : Vars) : (S v 2 3 4 < S v 0 4 5) ↔ sem2162 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge197 (v : Vars) : (S v 2 3 5 < S v 0 5 5) ↔ sem2164 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge198 (v : Vars) : (S v 2 3 6 < S v 0 5 6) ↔ sem2166 v := by
  change ((v 14 + v 17 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge199 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 5)) ↔ sem2168 v := by
  change ((v 30 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge200 (v : Vars) : (S v 0 2 5 = S v 1 2 3) ↔ sem7976 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 5 - v 8 - v 9 - v 14 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 9 - v 14 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge201 (v : Vars) : (S v 0 0 5 < S v 0 1 3) ↔ sem2171 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 5 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge202 (v : Vars) : (S v 0 1 5 < S v 1 1 3) ↔ sem2173 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 5 - v 7 - 2 * v 9 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge203 (v : Vars) : (S v 1 3 3 < S v 0 3 5) ↔ sem2176 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 9 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge204 (v : Vars) : (S v 1 3 4 < S v 0 4 5) ↔ sem2178 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 9 - v 10 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge205 (v : Vars) : (S v 1 3 5 < S v 0 5 5) ↔ sem2180 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 9 - v 11 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge206 (v : Vars) : (S v 1 3 6 < S v 0 5 6) ↔ sem2182 v := by
  change ((v 9 + v 12 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 12 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge207 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 5)) ↔ sem2184 v := by
  change ((v 29 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge208 (v : Vars) : (S v 0 3 5 = S v 1 2 3) ↔ sem7978 v := by
  change ((v 3 + v 5 + v 20) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 8 - v 9 - v 14 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge209 (v : Vars) : (S v 0 0 5 < S v 0 1 2) ↔ sem2187 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 5 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge210 (v : Vars) : (S v 0 1 5 < S v 1 1 2) ↔ sem2189 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 5 - v 7 - 2 * v 8 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge211 (v : Vars) : (S v 0 2 5 < S v 1 2 2) ↔ sem2191 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 5 - 2 * v 8 - v 13 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge212 (v : Vars) : (S v 1 2 4 < S v 0 4 5) ↔ sem2194 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge213 (v : Vars) : (S v 1 2 5 < S v 0 5 5) ↔ sem2196 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 8 - v 11 - v 16 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge214 (v : Vars) : (S v 1 2 6 < S v 0 5 6) ↔ sem2198 v := by
  change ((v 8 + v 12 + v 17) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge215 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 5)) ↔ sem2200 v := by
  change ((v 29 + v 30) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 30 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge216 (v : Vars) : (S v 0 3 5 = S v 1 2 5) ↔ sem7980 v := by
  change ((v 3 + v 5 + v 20) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 3 + v 5 - v 8 - v 11 - v 16 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 8 - v 11 - v 16 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge217 (v : Vars) : (S v 0 3 4 < S v 1 2 4) ↔ sem2121 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 10 + v 15)) ↔ ((v 3 + v 4 - v 8 - v 10 - v 15 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge218 (v : Vars) : (S v 0 1 6 = S v 0 2 3) ↔ sem7983 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 6 + v 12 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 6 + v 12 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge219 (v : Vars) : (S v 1 2 3 < S v 1 1 6) ↔ sem2204 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge220 (v : Vars) : (S v 2 2 3 < S v 1 2 6) ↔ sem2206 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge221 (v : Vars) : (S v 2 3 3 < S v 1 3 6) ↔ sem2208 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge222 (v : Vars) : (S v 2 3 4 < S v 1 4 6) ↔ sem2210 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge223 (v : Vars) : (S v 2 3 5 < S v 1 5 6) ↔ sem2212 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge224 (v : Vars) : (S v 2 3 6 < S v 1 6 6) ↔ sem2214 v := by
  change ((v 14 + v 17 + v 21) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge225 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 6)) ↔ sem2216 v := by
  change ((v 30 + v 31) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge226 (v : Vars) : (S v 0 1 6 = S v 1 2 3) ↔ sem7985 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 6 - v 8 - v 9 + v 12 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 9 + v 12 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge227 (v : Vars) : (S v 0 0 6 < S v 0 2 3) ↔ sem2219 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 6 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge228 (v : Vars) : (S v 2 2 3 < S v 0 2 6) ↔ sem2222 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge229 (v : Vars) : (S v 2 3 3 < S v 0 3 6) ↔ sem2224 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge230 (v : Vars) : (S v 2 3 4 < S v 0 4 6) ↔ sem2226 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge231 (v : Vars) : (S v 2 3 5 < S v 0 5 6) ↔ sem2228 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge232 (v : Vars) : (S v 2 3 6 < S v 0 6 6) ↔ sem2230 v := by
  change ((v 14 + v 17 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge233 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 6)) ↔ sem2232 v := by
  change ((v 30 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge234 (v : Vars) : (S v 0 2 6 = S v 1 2 3) ↔ sem7987 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 6 - v 8 - v 9 - v 14 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 9 - v 14 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge235 (v : Vars) : (S v 0 0 6 < S v 0 1 3) ↔ sem2235 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 6 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge236 (v : Vars) : (S v 0 1 6 < S v 1 1 3) ↔ sem2237 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 6 - v 7 - 2 * v 9 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge237 (v : Vars) : (S v 1 3 3 < S v 0 3 6) ↔ sem2240 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 9 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge238 (v : Vars) : (S v 1 3 4 < S v 0 4 6) ↔ sem2242 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 9 - v 10 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge239 (v : Vars) : (S v 1 3 5 < S v 0 5 6) ↔ sem2244 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 11 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
