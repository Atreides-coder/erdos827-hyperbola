module

public import Proof.HardSem34343976960
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34343976960
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge120 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 6)) ↔ sem2360 v := by
  change ((v 30 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge121 (v : Vars) : (S v 0 1 2 = S v 1 4 6) ↔ sem8044 v := by
  change ((v 1 + v 2 + v 8) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 2 + v 8 - v 10 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 10 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge122 (v : Vars) : (S v 0 4 6 < S v 0 0 2) ↔ sem2364 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge123 (v : Vars) : (S v 0 2 2 < S v 2 4 6) ↔ sem2365 v := by
  change ((v 2 + v 2 + v 13) < (v 15 + v 17 + v 24)) ↔ ((2 * v 2 + v 13 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge124 (v : Vars) : (S v 0 2 3 < S v 3 4 6) ↔ sem2367 v := by
  change ((v 2 + v 3 + v 14) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 3 + v 14 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge125 (v : Vars) : (S v 0 2 4 < S v 4 4 6) ↔ sem2369 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge126 (v : Vars) : (S v 0 2 5 < S v 4 5 6) ↔ sem2371 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge127 (v : Vars) : (S v 0 2 6 < S v 4 6 6) ↔ sem2373 v := by
  change ((v 2 + v 6 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge128 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 6)) ↔ sem2375 v := by
  change ((v 28 + v 30) < (v 32 + v 34)) ↔ ((v 28 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge129 (v : Vars) : (S v 0 1 4 = S v 1 2 6) ↔ sem8046 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 1 + v 4 - v 8 + v 10 - v 12 - v 17) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 + v 10 - v 12 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge130 (v : Vars) : (S v 0 2 6 < S v 0 0 4) ↔ sem2380 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge131 (v : Vars) : (S v 0 2 4 < S v 2 2 6) ↔ sem2381 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 17 + v 17)) ↔ ((v 2 + v 4 - v 13 + v 15 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge132 (v : Vars) : (S v 0 3 4 < S v 2 3 6) ↔ sem2383 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 17 + v 21)) ↔ ((v 3 + v 4 - v 14 - v 17 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge133 (v : Vars) : (S v 0 4 4 < S v 2 4 6) ↔ sem2385 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 4 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge134 (v : Vars) : (S v 0 4 5 < S v 2 5 6) ↔ sem2387 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 5 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge135 (v : Vars) : (S v 0 4 6 < S v 2 6 6) ↔ sem2389 v := by
  change ((v 4 + v 6 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 4 + v 6 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge136 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 6)) ↔ sem2391 v := by
  change ((v 28 + v 32) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge137 (v : Vars) : (S v 0 1 6 = S v 1 2 4) ↔ sem8048 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge138 (v : Vars) : (S v 0 2 4 < S v 0 0 6) ↔ sem2396 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 6 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge139 (v : Vars) : (S v 0 2 6 < S v 2 2 4) ↔ sem2397 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 6 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge140 (v : Vars) : (S v 0 3 6 < S v 2 3 4) ↔ sem2399 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge141 (v : Vars) : (S v 0 4 6 < S v 2 4 4) ↔ sem2401 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 6 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge142 (v : Vars) : (S v 0 5 6 < S v 2 4 5) ↔ sem2403 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge143 (v : Vars) : (S v 0 6 6 < S v 2 4 6) ↔ sem2405 v := by
  change ((v 6 + v 6 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 6 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge144 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 4)) ↔ sem2407 v := by
  change ((v 28 + v 34) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge145 (v : Vars) : (S v 0 0 6 < S v 0 2 4) ↔ sem2395 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 6 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge146 (v : Vars) : (S v 2 2 4 < S v 0 2 6) ↔ sem2398 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge147 (v : Vars) : (S v 2 3 4 < S v 0 3 6) ↔ sem2400 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge148 (v : Vars) : (S v 2 4 4 < S v 0 4 6) ↔ sem2402 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge149 (v : Vars) : (S v 2 4 5 < S v 0 5 6) ↔ sem2404 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge150 (v : Vars) : (S v 2 4 6 < S v 0 6 6) ↔ sem2406 v := by
  change ((v 15 + v 17 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge151 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 6)) ↔ sem2408 v := by
  change ((v 30 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge152 (v : Vars) : (S v 0 1 2 = S v 2 4 6) ↔ sem8051 v := by
  change ((v 1 + v 2 + v 8) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 2 + v 8 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge153 (v : Vars) : (S v 0 4 6 < S v 0 0 1) ↔ sem2412 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge154 (v : Vars) : (S v 1 4 6 < S v 0 1 1) ↔ sem2414 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge155 (v : Vars) : (S v 0 1 3 < S v 3 4 6) ↔ sem2415 v := by
  change ((v 1 + v 3 + v 9) < (v 19 + v 21 + v 24)) ↔ ((v 1 + v 3 + v 9 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge156 (v : Vars) : (S v 0 1 4 < S v 4 4 6) ↔ sem2417 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 24 + v 24)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge157 (v : Vars) : (S v 0 1 5 < S v 4 5 6) ↔ sem2419 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge158 (v : Vars) : (S v 0 1 6 < S v 4 6 6) ↔ sem2421 v := by
  change ((v 1 + v 6 + v 12) < (v 24 + v 24 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge159 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 6)) ↔ sem2423 v := by
  change ((v 28 + v 29) < (v 32 + v 34)) ↔ ((v 28 + v 29 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge160 (v : Vars) : (S v 0 2 4 = S v 1 2 6) ↔ sem8053 v := by
  change ((v 2 + v 4 + v 15) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 2 + v 4 - v 8 - v 12 + v 15 - v 17) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge161 (v : Vars) : (S v 0 1 6 < S v 0 0 4) ↔ sem2428 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge162 (v : Vars) : (S v 1 1 6 < S v 0 1 4) ↔ sem2430 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge163 (v : Vars) : (S v 0 3 4 < S v 1 3 6) ↔ sem2431 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 12 + v 21)) ↔ ((v 3 + v 4 - v 9 - v 12 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge164 (v : Vars) : (S v 0 4 4 < S v 1 4 6) ↔ sem2433 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 12 + v 24)) ↔ ((2 * v 4 - v 10 - v 12 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge165 (v : Vars) : (S v 0 4 5 < S v 1 5 6) ↔ sem2435 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge166 (v : Vars) : (S v 0 4 6 < S v 1 6 6) ↔ sem2437 v := by
  change ((v 4 + v 6 + v 24) < (v 12 + v 12 + v 27)) ↔ ((v 4 + v 6 - 2 * v 12 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge167 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 6)) ↔ sem2439 v := by
  change ((v 28 + v 32) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge168 (v : Vars) : (S v 0 2 6 = S v 1 2 4) ↔ sem8055 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge169 (v : Vars) : (S v 0 1 4 < S v 0 0 6) ↔ sem2444 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 6 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge170 (v : Vars) : (S v 1 1 4 < S v 0 1 6) ↔ sem2446 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 10 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge171 (v : Vars) : (S v 0 3 6 < S v 1 3 4) ↔ sem2447 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge172 (v : Vars) : (S v 0 4 6 < S v 1 4 4) ↔ sem2449 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 6 - 2 * v 10 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge173 (v : Vars) : (S v 0 5 6 < S v 1 4 5) ↔ sem2451 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 11 + v 23)) ↔ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge174 (v : Vars) : (S v 0 6 6 < S v 1 4 6) ↔ sem2453 v := by
  change ((v 6 + v 6 + v 27) < (v 10 + v 12 + v 24)) ↔ ((2 * v 6 - v 10 - v 12 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge175 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 4)) ↔ sem2455 v := by
  change ((v 28 + v 34) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge176 (v : Vars) : (S v 0 0 6 < S v 0 1 4) ↔ sem2443 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 6 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge177 (v : Vars) : (S v 0 1 6 < S v 1 1 4) ↔ sem2445 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 6 - v 7 - 2 * v 10 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge178 (v : Vars) : (S v 1 3 4 < S v 0 3 6) ↔ sem2448 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge179 (v : Vars) : (S v 1 4 4 < S v 0 4 6) ↔ sem2450 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 10 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge180 (v : Vars) : (S v 1 4 5 < S v 0 5 6) ↔ sem2452 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge181 (v : Vars) : (S v 1 4 6 < S v 0 6 6) ↔ sem2454 v := by
  change ((v 10 + v 12 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 10 - v 12 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge182 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 6)) ↔ sem2456 v := by
  change ((v 29 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge183 (v : Vars) : (S v 0 1 4 = S v 2 4 6) ↔ sem8058 v := by
  change ((v 1 + v 4 + v 10) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 4 + v 10 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge184 (v : Vars) : (S v 0 2 6 < S v 0 0 1) ↔ sem2460 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge185 (v : Vars) : (S v 1 2 6 < S v 0 1 1) ↔ sem2462 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge186 (v : Vars) : (S v 2 2 6 < S v 0 1 2) ↔ sem2464 v := by
  change ((v 13 + v 17 + v 17) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge187 (v : Vars) : (S v 2 3 6 < S v 0 1 3) ↔ sem2466 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge188 (v : Vars) : (S v 0 1 5 < S v 2 5 6) ↔ sem2467 v := by
  change ((v 1 + v 5 + v 11) < (v 16 + v 17 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge189 (v : Vars) : (S v 0 1 6 < S v 2 6 6) ↔ sem2469 v := by
  change ((v 1 + v 6 + v 12) < (v 17 + v 17 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge190 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 6)) ↔ sem2471 v := by
  change ((v 28 + v 29) < (v 30 + v 34)) ↔ ((v 28 + v 29 - v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge191 (v : Vars) : (S v 0 2 4 = S v 1 4 6) ↔ sem8060 v := by
  change ((v 2 + v 4 + v 15) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 2 + v 4 - v 10 - v 12 + v 15 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 10 - v 12 + v 15 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge192 (v : Vars) : (S v 0 1 6 < S v 0 0 2) ↔ sem2476 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge193 (v : Vars) : (S v 1 1 6 < S v 0 1 2) ↔ sem2478 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge194 (v : Vars) : (S v 1 2 6 < S v 0 2 2) ↔ sem2480 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 12 + v 13 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge195 (v : Vars) : (S v 1 3 6 < S v 0 2 3) ↔ sem2482 v := by
  change ((v 9 + v 12 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 12 + v 14 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge196 (v : Vars) : (S v 0 2 5 < S v 1 5 6) ↔ sem2483 v := by
  change ((v 2 + v 5 + v 16) < (v 11 + v 12 + v 26)) ↔ ((v 2 + v 5 - v 11 - v 12 + v 16 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge197 (v : Vars) : (S v 0 2 6 < S v 1 6 6) ↔ sem2485 v := by
  change ((v 2 + v 6 + v 17) < (v 12 + v 12 + v 27)) ↔ ((v 2 + v 6 - 2 * v 12 + v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge198 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 6)) ↔ sem2487 v := by
  change ((v 28 + v 30) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge199 (v : Vars) : (S v 0 4 6 = S v 1 2 4) ↔ sem8062 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 6 - v 8 - v 10 - v 15 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 10 - v 15 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge200 (v : Vars) : (S v 0 1 2 < S v 0 0 6) ↔ sem2252 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 6 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge201 (v : Vars) : (S v 1 1 2 < S v 0 1 6) ↔ sem2254 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 8 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge202 (v : Vars) : (S v 1 2 2 < S v 0 2 6) ↔ sem2256 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - 2 * v 8 - v 13 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge203 (v : Vars) : (S v 1 2 3 < S v 0 3 6) ↔ sem2250 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 8 - v 9 - v 14 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge204 (v : Vars) : (S v 0 5 6 < S v 1 2 5) ↔ sem2259 v := by
  change ((v 5 + v 6 + v 26) < (v 8 + v 11 + v 16)) ↔ ((v 5 + v 6 - v 8 - v 11 - v 16 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge205 (v : Vars) : (S v 0 6 6 < S v 1 2 6) ↔ sem2261 v := by
  change ((v 6 + v 6 + v 27) < (v 8 + v 12 + v 17)) ↔ ((2 * v 6 - v 8 - v 12 - v 17 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge206 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 2)) ↔ sem2263 v := by
  change ((v 28 + v 34) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge207 (v : Vars) : (S v 0 0 6 < S v 0 1 2) ↔ sem2251 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 6 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge208 (v : Vars) : (S v 0 1 6 < S v 1 1 2) ↔ sem2253 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 6 - v 7 - 2 * v 8 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge209 (v : Vars) : (S v 0 2 6 < S v 1 2 2) ↔ sem2255 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 6 - 2 * v 8 - v 13 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge210 (v : Vars) : (S v 0 3 6 < S v 1 2 3) ↔ sem2249 v := by
  change ((v 3 + v 6 + v 21) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge211 (v : Vars) : (S v 1 2 5 < S v 0 5 6) ↔ sem2260 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 11 - v 16 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge212 (v : Vars) : (S v 1 2 6 < S v 0 6 6) ↔ sem2262 v := by
  change ((v 8 + v 12 + v 17) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 8 - v 12 - v 17 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge213 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 6)) ↔ sem2264 v := by
  change ((v 29 + v 30) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 30 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge214 (v : Vars) : (S v 0 1 6 = S v 2 4 6) ↔ sem8065 v := by
  change ((v 1 + v 6 + v 12) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 6 + v 12 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge215 (v : Vars) : (S v 0 2 4 < S v 0 0 1) ↔ sem2492 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge216 (v : Vars) : (S v 1 2 4 < S v 0 1 1) ↔ sem2494 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge217 (v : Vars) : (S v 2 2 4 < S v 0 1 2) ↔ sem2496 v := by
  change ((v 13 + v 15 + v 15) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge218 (v : Vars) : (S v 2 3 4 < S v 0 1 3) ↔ sem2498 v := by
  change ((v 14 + v 15 + v 19) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge219 (v : Vars) : (S v 2 4 4 < S v 0 1 4) ↔ sem2500 v := by
  change ((v 15 + v 15 + v 22) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - 2 * v 15 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge220 (v : Vars) : (S v 2 4 5 < S v 0 1 5) ↔ sem2502 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge221 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 4)) ↔ sem2503 v := by
  change ((v 28 + v 29) < (v 30 + v 32)) ↔ ((v 28 + v 29 - v 30 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge222 (v : Vars) : (S v 0 2 6 = S v 1 4 6) ↔ sem8067 v := by
  change ((v 2 + v 6 + v 17) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 2 + v 6 - v 10 - v 12 + v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 10 - v 12 + v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge223 (v : Vars) : (S v 0 1 4 < S v 0 0 2) ↔ sem2508 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge224 (v : Vars) : (S v 1 1 4 < S v 0 1 2) ↔ sem2510 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge225 (v : Vars) : (S v 1 2 4 < S v 0 2 2) ↔ sem2512 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 10 + v 13 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge226 (v : Vars) : (S v 1 3 4 < S v 0 2 3) ↔ sem2514 v := by
  change ((v 9 + v 10 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 10 + v 14 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge227 (v : Vars) : (S v 1 4 4 < S v 0 2 4) ↔ sem2516 v := by
  change ((v 10 + v 10 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - 2 * v 10 + v 15 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge228 (v : Vars) : (S v 1 4 5 < S v 0 2 5) ↔ sem2518 v := by
  change ((v 10 + v 11 + v 23) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 10 - v 11 + v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge229 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 4)) ↔ sem2519 v := by
  change ((v 28 + v 30) < (v 29 + v 32)) ↔ ((v 28 - v 29 + v 30 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge230 (v : Vars) : (S v 0 4 6 = S v 1 2 6) ↔ sem8069 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 4 + v 6 - v 8 - v 12 - v 17 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge231 (v : Vars) : (S v 0 1 2 < S v 0 0 4) ↔ sem2108 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 4 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge232 (v : Vars) : (S v 1 1 2 < S v 0 1 4) ↔ sem2110 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 - 2 * v 8 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge233 (v : Vars) : (S v 1 2 2 < S v 0 2 4) ↔ sem2112 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - 2 * v 8 - v 13 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge234 (v : Vars) : (S v 1 2 3 < S v 0 3 4) ↔ sem2106 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 8 - v 9 - v 14 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge235 (v : Vars) : (S v 1 2 4 < S v 0 4 4) ↔ sem2114 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 8 - v 10 - v 15 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge236 (v : Vars) : (S v 1 2 5 < S v 0 4 5) ↔ sem2116 v := by
  change ((v 8 + v 11 + v 16) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge237 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 2)) ↔ sem2119 v := by
  change ((v 28 + v 32) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge238 (v : Vars) : (S v 0 4 5 < S v 1 2 5) ↔ sem2115 v := by
  change ((v 4 + v 5 + v 23) < (v 8 + v 11 + v 16)) ↔ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge239 (v : Vars) : (S v 0 1 4 = S v 0 5 6) ↔ sem8217 v := by
  change ((v 1 + v 4 + v 10) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 4 - v 5 - v 6 + v 10 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34343976960
