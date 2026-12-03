module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge120 (v : Vars) : (S v 0 0 5 < S v 0 2 3) ↔ sem2155 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 5 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge121 (v : Vars) : (S v 2 2 3 < S v 0 2 5) ↔ sem2158 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge122 (v : Vars) : (S v 2 3 3 < S v 0 3 5) ↔ sem2160 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge123 (v : Vars) : (S v 2 3 4 < S v 0 4 5) ↔ sem2162 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge124 (v : Vars) : (S v 2 3 5 < S v 0 5 5) ↔ sem2164 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge125 (v : Vars) : (S v 2 3 6 < S v 0 5 6) ↔ sem2166 v := by
  change ((v 14 + v 17 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge126 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 5)) ↔ sem2168 v := by
  change ((v 30 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge127 (v : Vars) : (S v 0 2 5 = S v 1 2 3) ↔ sem7976 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 5 - v 8 - v 9 - v 14 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 9 - v 14 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge128 (v : Vars) : (S v 0 0 5 < S v 0 1 3) ↔ sem2171 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 5 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge129 (v : Vars) : (S v 0 1 5 < S v 1 1 3) ↔ sem2173 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 5 - v 7 - 2 * v 9 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge130 (v : Vars) : (S v 1 3 3 < S v 0 3 5) ↔ sem2176 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 9 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge131 (v : Vars) : (S v 1 3 4 < S v 0 4 5) ↔ sem2178 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 9 - v 10 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge132 (v : Vars) : (S v 1 3 5 < S v 0 5 5) ↔ sem2180 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 9 - v 11 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge133 (v : Vars) : (S v 1 3 6 < S v 0 5 6) ↔ sem2182 v := by
  change ((v 9 + v 12 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 12 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge134 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 5)) ↔ sem2184 v := by
  change ((v 29 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge135 (v : Vars) : (S v 0 3 5 = S v 1 2 3) ↔ sem7978 v := by
  change ((v 3 + v 5 + v 20) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 8 - v 9 - v 14 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge136 (v : Vars) : (S v 0 0 5 < S v 0 1 2) ↔ sem2187 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 5 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge137 (v : Vars) : (S v 0 1 5 < S v 1 1 2) ↔ sem2189 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 5 - v 7 - 2 * v 8 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge138 (v : Vars) : (S v 0 2 5 < S v 1 2 2) ↔ sem2191 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 5 - 2 * v 8 - v 13 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge139 (v : Vars) : (S v 1 2 4 < S v 0 4 5) ↔ sem2194 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge140 (v : Vars) : (S v 1 2 5 < S v 0 5 5) ↔ sem2196 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 8 - v 11 - v 16 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge141 (v : Vars) : (S v 1 2 6 < S v 0 5 6) ↔ sem2198 v := by
  change ((v 8 + v 12 + v 17) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge142 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 5)) ↔ sem2200 v := by
  change ((v 29 + v 30) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 30 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge143 (v : Vars) : (S v 0 3 5 = S v 1 2 5) ↔ sem7980 v := by
  change ((v 3 + v 5 + v 20) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 3 + v 5 - v 8 - v 11 - v 16 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 8 - v 11 - v 16 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge144 (v : Vars) : (S v 0 3 4 < S v 1 2 4) ↔ sem2121 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 10 + v 15)) ↔ ((v 3 + v 4 - v 8 - v 10 - v 15 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge145 (v : Vars) : (S v 0 1 6 = S v 0 2 3) ↔ sem7983 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 3 + v 14)) ↔ ¬ ((v 1 - v 2 - v 3 + v 6 + v 12 - v 14) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 3 + v 6 + v 12 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge146 (v : Vars) : (S v 1 2 3 < S v 1 1 6) ↔ sem2204 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge147 (v : Vars) : (S v 2 2 3 < S v 1 2 6) ↔ sem2206 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge148 (v : Vars) : (S v 2 3 3 < S v 1 3 6) ↔ sem2208 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge149 (v : Vars) : (S v 2 3 4 < S v 1 4 6) ↔ sem2210 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge150 (v : Vars) : (S v 2 3 5 < S v 1 5 6) ↔ sem2212 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge151 (v : Vars) : (S v 2 3 6 < S v 1 6 6) ↔ sem2214 v := by
  change ((v 14 + v 17 + v 21) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge152 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 6)) ↔ sem2216 v := by
  change ((v 30 + v 31) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge153 (v : Vars) : (S v 0 1 6 = S v 1 2 3) ↔ sem7985 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 1 + v 6 - v 8 - v 9 + v 12 - v 14) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 9 + v 12 - v 14))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge154 (v : Vars) : (S v 0 0 6 < S v 0 2 3) ↔ sem2219 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 6 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge155 (v : Vars) : (S v 2 2 3 < S v 0 2 6) ↔ sem2222 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge156 (v : Vars) : (S v 2 3 3 < S v 0 3 6) ↔ sem2224 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge157 (v : Vars) : (S v 2 3 4 < S v 0 4 6) ↔ sem2226 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge158 (v : Vars) : (S v 2 3 5 < S v 0 5 6) ↔ sem2228 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge159 (v : Vars) : (S v 2 3 6 < S v 0 6 6) ↔ sem2230 v := by
  change ((v 14 + v 17 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge160 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 6)) ↔ sem2232 v := by
  change ((v 30 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge161 (v : Vars) : (S v 0 2 6 = S v 1 2 3) ↔ sem7987 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 2 + v 6 - v 8 - v 9 - v 14 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 9 - v 14 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge162 (v : Vars) : (S v 0 0 6 < S v 0 1 3) ↔ sem2235 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 6 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge163 (v : Vars) : (S v 0 1 6 < S v 1 1 3) ↔ sem2237 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 6 - v 7 - 2 * v 9 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge164 (v : Vars) : (S v 1 3 3 < S v 0 3 6) ↔ sem2240 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 9 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge165 (v : Vars) : (S v 1 3 4 < S v 0 4 6) ↔ sem2242 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 9 - v 10 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge166 (v : Vars) : (S v 1 3 5 < S v 0 5 6) ↔ sem2244 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 11 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge167 (v : Vars) : (S v 1 3 6 < S v 0 6 6) ↔ sem2246 v := by
  change ((v 9 + v 12 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 9 - v 12 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge168 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 6)) ↔ sem2248 v := by
  change ((v 29 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge169 (v : Vars) : (S v 0 3 6 = S v 1 2 3) ↔ sem7989 v := by
  change ((v 3 + v 6 + v 21) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 8 - v 9 - v 14 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge170 (v : Vars) : (S v 0 0 6 < S v 0 1 2) ↔ sem2251 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 6 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge171 (v : Vars) : (S v 0 1 6 < S v 1 1 2) ↔ sem2253 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 6 - v 7 - 2 * v 8 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge172 (v : Vars) : (S v 0 2 6 < S v 1 2 2) ↔ sem2255 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 6 - 2 * v 8 - v 13 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge173 (v : Vars) : (S v 1 2 4 < S v 0 4 6) ↔ sem2258 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 10 - v 15 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge174 (v : Vars) : (S v 1 2 5 < S v 0 5 6) ↔ sem2260 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 11 - v 16 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge175 (v : Vars) : (S v 1 2 6 < S v 0 6 6) ↔ sem2262 v := by
  change ((v 8 + v 12 + v 17) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 8 - v 12 - v 17 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge176 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 6)) ↔ sem2264 v := by
  change ((v 29 + v 30) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 30 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge177 (v : Vars) : (S v 0 3 6 = S v 1 2 6) ↔ sem7991 v := by
  change ((v 3 + v 6 + v 21) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 3 + v 6 - v 8 - v 12 - v 17 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 8 - v 12 - v 17 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge178 (v : Vars) : (S v 0 3 5 < S v 1 2 5) ↔ sem2131 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 11 + v 16)) ↔ ((v 3 + v 5 - v 8 - v 11 - v 16 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge179 (v : Vars) : (S v 0 1 5 = S v 0 2 4) ↔ sem7994 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge180 (v : Vars) : (S v 1 2 4 < S v 1 1 5) ↔ sem2268 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge181 (v : Vars) : (S v 2 2 4 < S v 1 2 5) ↔ sem2270 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge182 (v : Vars) : (S v 2 3 4 < S v 1 3 5) ↔ sem2272 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge183 (v : Vars) : (S v 2 4 4 < S v 1 4 5) ↔ sem2274 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge184 (v : Vars) : (S v 2 4 5 < S v 1 5 5) ↔ sem2276 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge185 (v : Vars) : (S v 2 4 6 < S v 1 5 6) ↔ sem2278 v := by
  change ((v 15 + v 17 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge186 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 5)) ↔ sem2280 v := by
  change ((v 30 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge187 (v : Vars) : (S v 0 1 5 = S v 1 2 4) ↔ sem7996 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge188 (v : Vars) : (S v 0 0 5 < S v 0 2 4) ↔ sem2283 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 5 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge189 (v : Vars) : (S v 2 2 4 < S v 0 2 5) ↔ sem2286 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge190 (v : Vars) : (S v 2 3 4 < S v 0 3 5) ↔ sem2288 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge191 (v : Vars) : (S v 2 4 4 < S v 0 4 5) ↔ sem2290 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge192 (v : Vars) : (S v 2 4 5 < S v 0 5 5) ↔ sem2292 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge193 (v : Vars) : (S v 2 4 6 < S v 0 5 6) ↔ sem2294 v := by
  change ((v 15 + v 17 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge194 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 5)) ↔ sem2296 v := by
  change ((v 30 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge195 (v : Vars) : (S v 0 2 5 = S v 1 2 4) ↔ sem7998 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge196 (v : Vars) : (S v 0 0 5 < S v 0 1 4) ↔ sem2299 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 5 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge197 (v : Vars) : (S v 0 1 5 < S v 1 1 4) ↔ sem2301 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 5 - v 7 - 2 * v 10 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge198 (v : Vars) : (S v 1 3 4 < S v 0 3 5) ↔ sem2304 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge199 (v : Vars) : (S v 1 4 4 < S v 0 4 5) ↔ sem2306 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 10 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge200 (v : Vars) : (S v 1 4 5 < S v 0 5 5) ↔ sem2308 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 10 - v 11 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge201 (v : Vars) : (S v 1 4 6 < S v 0 5 6) ↔ sem2310 v := by
  change ((v 10 + v 12 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge202 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 5)) ↔ sem2312 v := by
  change ((v 29 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge203 (v : Vars) : (S v 0 4 5 = S v 1 2 4) ↔ sem8000 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge204 (v : Vars) : (S v 0 3 5 < S v 1 2 3) ↔ sem2185 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge205 (v : Vars) : (S v 0 4 5 = S v 1 2 5) ↔ sem8002 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge206 (v : Vars) : (S v 0 3 4 < S v 1 2 3) ↔ sem2105 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge207 (v : Vars) : (S v 0 4 4 < S v 1 2 4) ↔ sem2113 v := by
  change ((v 4 + v 4 + v 22) < (v 8 + v 10 + v 15)) ↔ ((2 * v 4 - v 8 - v 10 - v 15 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge208 (v : Vars) : (S v 0 1 2 = S v 0 5 6) ↔ sem8016 v := by
  change ((v 1 + v 2 + v 8) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 2 - v 5 - v 6 + v 8 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 - v 5 - v 6 + v 8 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge209 (v : Vars) : (S v 1 1 2 < S v 1 5 6) ↔ sem2363 v := by
  change ((v 7 + v 8 + v 8) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 8 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge210 (v : Vars) : (S v 1 2 2 < S v 2 5 6) ↔ sem2365 v := by
  change ((v 8 + v 8 + v 13) < (v 16 + v 17 + v 26)) ↔ ((2 * v 8 + v 13 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge211 (v : Vars) : (S v 1 2 3 < S v 3 5 6) ↔ sem2367 v := by
  change ((v 8 + v 9 + v 14) < (v 20 + v 21 + v 26)) ↔ ((v 8 + v 9 + v 14 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge212 (v : Vars) : (S v 1 2 4 < S v 4 5 6) ↔ sem2369 v := by
  change ((v 8 + v 10 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge213 (v : Vars) : (S v 1 2 5 < S v 5 5 6) ↔ sem2371 v := by
  change ((v 8 + v 11 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge214 (v : Vars) : (S v 1 2 6 < S v 5 6 6) ↔ sem2373 v := by
  change ((v 8 + v 12 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge215 (v : Vars) : ((L v 1 + L v 2) < (L v 5 + L v 6)) ↔ sem2375 v := by
  change ((v 29 + v 30) < (v 33 + v 34)) ↔ ((v 29 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge216 (v : Vars) : (S v 0 1 5 = S v 0 2 6) ↔ sem8018 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 6 + v 17)) ↔ ¬ ((v 1 - v 2 + v 5 - v 6 + v 11 - v 17) < 0) ∧ ¬ (0 < (v 1 - v 2 + v 5 - v 6 + v 11 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge217 (v : Vars) : (S v 1 1 5 < S v 1 2 6) ↔ sem2379 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 12 + v 17)) ↔ ((v 7 - v 8 + 2 * v 11 - v 12 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge218 (v : Vars) : (S v 1 2 5 < S v 2 2 6) ↔ sem2381 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 17 + v 17)) ↔ ((v 8 + v 11 - v 13 + v 16 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge219 (v : Vars) : (S v 1 3 5 < S v 2 3 6) ↔ sem2383 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 17 + v 21)) ↔ ((v 9 + v 11 - v 14 - v 17 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge220 (v : Vars) : (S v 1 4 5 < S v 2 4 6) ↔ sem2385 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge221 (v : Vars) : (S v 1 5 5 < S v 2 5 6) ↔ sem2387 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 11 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge222 (v : Vars) : (S v 1 5 6 < S v 2 6 6) ↔ sem2389 v := by
  change ((v 11 + v 12 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 11 + v 12 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge223 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 6)) ↔ sem2391 v := by
  change ((v 29 + v 33) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge224 (v : Vars) : (S v 0 1 6 = S v 0 2 5) ↔ sem8020 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 5 + v 16)) ↔ ¬ ((v 1 - v 2 - v 5 + v 6 + v 12 - v 16) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge225 (v : Vars) : (S v 1 1 6 < S v 1 2 5) ↔ sem2395 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 7 - v 8 - v 11 + 2 * v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge226 (v : Vars) : (S v 1 2 6 < S v 2 2 5) ↔ sem2397 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 8 + v 12 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge227 (v : Vars) : (S v 1 3 6 < S v 2 3 5) ↔ sem2399 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge228 (v : Vars) : (S v 1 4 6 < S v 2 4 5) ↔ sem2401 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge229 (v : Vars) : (S v 1 5 6 < S v 2 5 5) ↔ sem2403 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 11 + v 12 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge230 (v : Vars) : (S v 1 6 6 < S v 2 5 6) ↔ sem2405 v := by
  change ((v 12 + v 12 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 12 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge231 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 5)) ↔ sem2407 v := by
  change ((v 29 + v 34) < (v 30 + v 33)) ↔ ((v 29 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge232 (v : Vars) : (S v 1 2 5 < S v 1 1 6) ↔ sem2396 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 11 + 2 * v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge233 (v : Vars) : (S v 2 2 5 < S v 1 2 6) ↔ sem2398 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge234 (v : Vars) : (S v 2 3 5 < S v 1 3 6) ↔ sem2400 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge235 (v : Vars) : (S v 2 4 5 < S v 1 4 6) ↔ sem2402 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge236 (v : Vars) : (S v 2 5 5 < S v 1 5 6) ↔ sem2404 v := by
  change ((v 16 + v 16 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge237 (v : Vars) : (S v 2 5 6 < S v 1 6 6) ↔ sem2406 v := by
  change ((v 16 + v 17 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge238 (v : Vars) : ((L v 2 + L v 5) < (L v 1 + L v 6)) ↔ sem2408 v := by
  change ((v 30 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge239 (v : Vars) : (S v 0 1 2 = S v 1 5 6) ↔ sem8023 v := by
  change ((v 1 + v 2 + v 8) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 2 + v 8 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34327166976
