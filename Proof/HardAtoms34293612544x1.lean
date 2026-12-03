module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge120 (v : Vars) : (S v 2 3 4 < S v 0 3 5) ↔ sem2288 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge121 (v : Vars) : (S v 2 4 4 < S v 0 4 5) ↔ sem2290 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge122 (v : Vars) : (S v 2 4 5 < S v 0 5 5) ↔ sem2292 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge123 (v : Vars) : (S v 2 4 6 < S v 0 5 6) ↔ sem2294 v := by
  change ((v 15 + v 17 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge124 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 5)) ↔ sem2296 v := by
  change ((v 30 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge125 (v : Vars) : (S v 0 2 5 = S v 1 2 4) ↔ sem7934 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge126 (v : Vars) : (S v 0 0 5 < S v 0 1 4) ↔ sem2299 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 5 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge127 (v : Vars) : (S v 0 1 5 < S v 1 1 4) ↔ sem2301 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 5 - v 7 - 2 * v 10 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge128 (v : Vars) : (S v 1 3 4 < S v 0 3 5) ↔ sem2304 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge129 (v : Vars) : (S v 1 4 4 < S v 0 4 5) ↔ sem2306 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 10 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge130 (v : Vars) : (S v 1 4 5 < S v 0 5 5) ↔ sem2308 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 10 - v 11 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge131 (v : Vars) : (S v 1 4 6 < S v 0 5 6) ↔ sem2310 v := by
  change ((v 10 + v 12 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge132 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 5)) ↔ sem2312 v := by
  change ((v 29 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge133 (v : Vars) : (S v 0 4 5 = S v 1 2 4) ↔ sem7936 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge134 (v : Vars) : (S v 0 0 5 < S v 0 1 2) ↔ sem2187 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 5 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge135 (v : Vars) : (S v 0 1 5 < S v 1 1 2) ↔ sem2189 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 5 - v 7 - 2 * v 8 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge136 (v : Vars) : (S v 0 2 5 < S v 1 2 2) ↔ sem2191 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 5 - 2 * v 8 - v 13 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge137 (v : Vars) : (S v 0 3 5 < S v 1 2 3) ↔ sem2185 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge138 (v : Vars) : (S v 1 2 5 < S v 0 5 5) ↔ sem2196 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 8 - v 11 - v 16 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge139 (v : Vars) : (S v 1 2 6 < S v 0 5 6) ↔ sem2198 v := by
  change ((v 8 + v 12 + v 17) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge140 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 5)) ↔ sem2200 v := by
  change ((v 29 + v 30) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 30 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge141 (v : Vars) : (S v 0 4 5 = S v 1 2 5) ↔ sem7938 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge142 (v : Vars) : (S v 0 0 4 < S v 0 1 2) ↔ sem2107 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 4 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge143 (v : Vars) : (S v 0 1 4 < S v 1 1 2) ↔ sem2109 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 4 - v 7 - 2 * v 8 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge144 (v : Vars) : (S v 0 2 4 < S v 1 2 2) ↔ sem2111 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 4 - 2 * v 8 - v 13 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge145 (v : Vars) : (S v 0 3 4 < S v 1 2 3) ↔ sem2105 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge146 (v : Vars) : (S v 0 4 4 < S v 1 2 4) ↔ sem2113 v := by
  change ((v 4 + v 4 + v 22) < (v 8 + v 10 + v 15)) ↔ ((2 * v 4 - v 8 - v 10 - v 15 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge147 (v : Vars) : (S v 1 2 6 < S v 0 4 6) ↔ sem2118 v := by
  change ((v 8 + v 12 + v 17) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge148 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 4)) ↔ sem2120 v := by
  change ((v 29 + v 30) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 30 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge149 (v : Vars) : (S v 0 1 3 = S v 0 4 5) ↔ sem7963 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 + v 3 - v 4 - v 5 + v 9 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 5 + v 9 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge150 (v : Vars) : (S v 1 1 3 < S v 1 4 5) ↔ sem2411 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 11 + v 23)) ↔ ((v 7 + 2 * v 9 - v 10 - v 11 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge151 (v : Vars) : (S v 1 2 3 < S v 2 4 5) ↔ sem2413 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge152 (v : Vars) : (S v 1 3 3 < S v 3 4 5) ↔ sem2415 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 9 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge153 (v : Vars) : (S v 1 3 4 < S v 4 4 5) ↔ sem2417 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge154 (v : Vars) : (S v 1 3 5 < S v 4 5 5) ↔ sem2419 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 9 + v 11 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge155 (v : Vars) : (S v 1 3 6 < S v 4 5 6) ↔ sem2421 v := by
  change ((v 9 + v 12 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 12 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge156 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 5)) ↔ sem2423 v := by
  change ((v 29 + v 31) < (v 32 + v 33)) ↔ ((v 29 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge157 (v : Vars) : (S v 0 1 4 = S v 0 3 5) ↔ sem7965 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 1 - v 3 + v 4 - v 5 + v 10 - v 20) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 5 + v 10 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge158 (v : Vars) : (S v 1 1 4 < S v 1 3 5) ↔ sem2427 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 11 + v 20)) ↔ ((v 7 - v 9 + 2 * v 10 - v 11 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge159 (v : Vars) : (S v 1 2 4 < S v 2 3 5) ↔ sem2429 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge160 (v : Vars) : (S v 1 3 4 < S v 3 3 5) ↔ sem2431 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge161 (v : Vars) : (S v 1 4 4 < S v 3 4 5) ↔ sem2433 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 10 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge162 (v : Vars) : (S v 1 4 5 < S v 3 5 5) ↔ sem2435 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 10 + v 11 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge163 (v : Vars) : (S v 1 4 6 < S v 3 5 6) ↔ sem2437 v := by
  change ((v 10 + v 12 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 12 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge164 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 5)) ↔ sem2439 v := by
  change ((v 29 + v 32) < (v 31 + v 33)) ↔ ((v 29 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge165 (v : Vars) : (S v 0 1 5 = S v 0 3 4) ↔ sem7967 v := by
  change ((v 1 + v 5 + v 11) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 5 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge166 (v : Vars) : (S v 1 1 5 < S v 1 3 4) ↔ sem2443 v := by
  change ((v 7 + v 11 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge167 (v : Vars) : (S v 1 2 5 < S v 2 3 4) ↔ sem2445 v := by
  change ((v 8 + v 11 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 11 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge168 (v : Vars) : (S v 1 3 5 < S v 3 3 4) ↔ sem2447 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 11 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge169 (v : Vars) : (S v 1 4 5 < S v 3 4 4) ↔ sem2449 v := by
  change ((v 10 + v 11 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 11 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge170 (v : Vars) : (S v 1 5 5 < S v 3 4 5) ↔ sem2451 v := by
  change ((v 11 + v 11 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 11 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge171 (v : Vars) : (S v 1 5 6 < S v 3 4 6) ↔ sem2453 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge172 (v : Vars) : ((L v 1 + L v 5) < (L v 3 + L v 4)) ↔ sem2455 v := by
  change ((v 29 + v 33) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge173 (v : Vars) : (S v 1 3 4 < S v 1 1 5) ↔ sem2444 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge174 (v : Vars) : (S v 2 3 4 < S v 1 2 5) ↔ sem2446 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge175 (v : Vars) : (S v 3 3 4 < S v 1 3 5) ↔ sem2448 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge176 (v : Vars) : (S v 3 4 4 < S v 1 4 5) ↔ sem2450 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge177 (v : Vars) : (S v 3 4 5 < S v 1 5 5) ↔ sem2452 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge178 (v : Vars) : (S v 3 4 6 < S v 1 5 6) ↔ sem2454 v := by
  change ((v 19 + v 21 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge179 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 5)) ↔ sem2456 v := by
  change ((v 31 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge180 (v : Vars) : (S v 0 1 3 = S v 1 4 5) ↔ sem7970 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 11 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge181 (v : Vars) : (S v 0 4 5 < S v 0 0 3) ↔ sem2460 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge182 (v : Vars) : (S v 0 2 3 < S v 2 4 5) ↔ sem2461 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge183 (v : Vars) : (S v 0 3 3 < S v 3 4 5) ↔ sem2463 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 3 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge184 (v : Vars) : (S v 0 3 4 < S v 4 4 5) ↔ sem2465 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge185 (v : Vars) : (S v 0 3 5 < S v 4 5 5) ↔ sem2467 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 3 + v 5 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge186 (v : Vars) : (S v 0 3 6 < S v 4 5 6) ↔ sem2469 v := by
  change ((v 3 + v 6 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 6 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge187 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 5)) ↔ sem2471 v := by
  change ((v 28 + v 31) < (v 32 + v 33)) ↔ ((v 28 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge188 (v : Vars) : (S v 0 1 4 = S v 1 3 5) ↔ sem7972 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 11 - v 20) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge189 (v : Vars) : (S v 0 3 5 < S v 0 0 4) ↔ sem2476 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge190 (v : Vars) : (S v 0 2 4 < S v 2 3 5) ↔ sem2477 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge191 (v : Vars) : (S v 0 3 4 < S v 3 3 5) ↔ sem2479 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge192 (v : Vars) : (S v 0 4 4 < S v 3 4 5) ↔ sem2481 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 4 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge193 (v : Vars) : (S v 0 4 5 < S v 3 5 5) ↔ sem2483 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 4 + v 5 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge194 (v : Vars) : (S v 0 4 6 < S v 3 5 6) ↔ sem2485 v := by
  change ((v 4 + v 6 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 6 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge195 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 5)) ↔ sem2487 v := by
  change ((v 28 + v 32) < (v 31 + v 33)) ↔ ((v 28 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge196 (v : Vars) : (S v 0 1 5 = S v 1 3 4) ↔ sem7974 v := by
  change ((v 1 + v 5 + v 11) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge197 (v : Vars) : (S v 0 3 4 < S v 0 0 5) ↔ sem2492 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 5 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge198 (v : Vars) : (S v 0 2 5 < S v 2 3 4) ↔ sem2493 v := by
  change ((v 2 + v 5 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge199 (v : Vars) : (S v 0 3 5 < S v 3 3 4) ↔ sem2495 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 5 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge200 (v : Vars) : (S v 0 4 5 < S v 3 4 4) ↔ sem2497 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 5 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge201 (v : Vars) : (S v 0 5 5 < S v 3 4 5) ↔ sem2499 v := by
  change ((v 5 + v 5 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 5 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge202 (v : Vars) : (S v 0 5 6 < S v 3 4 6) ↔ sem2501 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge203 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 4)) ↔ sem2503 v := by
  change ((v 28 + v 33) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge204 (v : Vars) : (S v 0 0 5 < S v 0 3 4) ↔ sem2491 v := by
  change ((v 0 + v 5 + v 5) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 5 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge205 (v : Vars) : (S v 2 3 4 < S v 0 2 5) ↔ sem2494 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge206 (v : Vars) : (S v 3 3 4 < S v 0 3 5) ↔ sem2496 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge207 (v : Vars) : (S v 3 4 4 < S v 0 4 5) ↔ sem2498 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge208 (v : Vars) : (S v 3 4 5 < S v 0 5 5) ↔ sem2500 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge209 (v : Vars) : (S v 3 4 6 < S v 0 5 6) ↔ sem2502 v := by
  change ((v 19 + v 21 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge210 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 5)) ↔ sem2504 v := by
  change ((v 31 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge211 (v : Vars) : (S v 0 1 3 = S v 3 4 5) ↔ sem7977 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge212 (v : Vars) : (S v 0 4 5 < S v 0 0 1) ↔ sem2508 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge213 (v : Vars) : (S v 1 4 5 < S v 0 1 1) ↔ sem2510 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge214 (v : Vars) : (S v 2 4 5 < S v 0 1 2) ↔ sem2512 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge215 (v : Vars) : (S v 0 1 4 < S v 4 4 5) ↔ sem2513 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 23 + v 23)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge216 (v : Vars) : (S v 0 1 5 < S v 4 5 5) ↔ sem2515 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 23 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge217 (v : Vars) : (S v 0 1 6 < S v 4 5 6) ↔ sem2517 v := by
  change ((v 1 + v 6 + v 12) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge218 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 5)) ↔ sem2519 v := by
  change ((v 28 + v 29) < (v 32 + v 33)) ↔ ((v 28 + v 29 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge219 (v : Vars) : (S v 0 3 4 = S v 1 3 5) ↔ sem7979 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 3 + v 4 - v 9 - v 11 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge220 (v : Vars) : (S v 0 1 5 < S v 0 0 4) ↔ sem2524 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge221 (v : Vars) : (S v 1 1 5 < S v 0 1 4) ↔ sem2526 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge222 (v : Vars) : (S v 1 2 5 < S v 0 2 4) ↔ sem2528 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 11 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge223 (v : Vars) : (S v 0 4 4 < S v 1 4 5) ↔ sem2529 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 11 + v 23)) ↔ ((2 * v 4 - v 10 - v 11 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge224 (v : Vars) : (S v 0 4 5 < S v 1 5 5) ↔ sem2531 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 11 + v 25)) ↔ ((v 4 + v 5 - 2 * v 11 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge225 (v : Vars) : (S v 0 4 6 < S v 1 5 6) ↔ sem2533 v := by
  change ((v 4 + v 6 + v 24) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge226 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 5)) ↔ sem2535 v := by
  change ((v 28 + v 32) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge227 (v : Vars) : (S v 0 3 5 = S v 1 3 4) ↔ sem7981 v := by
  change ((v 3 + v 5 + v 20) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge228 (v : Vars) : (S v 0 1 4 < S v 0 0 5) ↔ sem2300 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 5 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge229 (v : Vars) : (S v 1 1 4 < S v 0 1 5) ↔ sem2302 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge230 (v : Vars) : (S v 1 2 4 < S v 0 2 5) ↔ sem2298 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge231 (v : Vars) : (S v 0 4 5 < S v 1 4 4) ↔ sem2305 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 5 - 2 * v 10 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge232 (v : Vars) : (S v 0 5 5 < S v 1 4 5) ↔ sem2307 v := by
  change ((v 5 + v 5 + v 25) < (v 10 + v 11 + v 23)) ↔ ((2 * v 5 - v 10 - v 11 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge233 (v : Vars) : (S v 0 5 6 < S v 1 4 6) ↔ sem2309 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 12 + v 24)) ↔ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge234 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 4)) ↔ sem2311 v := by
  change ((v 28 + v 33) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge235 (v : Vars) : (S v 0 2 5 < S v 1 2 4) ↔ sem2297 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge236 (v : Vars) : (S v 0 1 4 = S v 3 4 5) ↔ sem7984 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge237 (v : Vars) : (S v 0 3 5 < S v 0 0 1) ↔ sem2540 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge238 (v : Vars) : (S v 1 3 5 < S v 0 1 1) ↔ sem2542 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge239 (v : Vars) : (S v 2 3 5 < S v 0 1 2) ↔ sem2544 v := by
  change ((v 14 + v 16 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
