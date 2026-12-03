module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge480 (v : Vars) : (S v 0 4 6 < S v 4 4 5) ↔ sem2977 v := by
  change ((v 4 + v 6 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 4 + v 6 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge481 (v : Vars) : (S v 0 5 6 < S v 4 5 5) ↔ sem2979 v := by
  change ((v 5 + v 6 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 5 + v 6 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge482 (v : Vars) : (S v 0 6 6 < S v 4 5 6) ↔ sem2981 v := by
  change ((v 6 + v 6 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 6 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge483 (v : Vars) : ((L v 0 + L v 6) < (L v 4 + L v 5)) ↔ sem2983 v := by
  change ((v 28 + v 34) < (v 32 + v 33)) ↔ ((v 28 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge484 (v : Vars) : (S v 0 0 6 < S v 0 4 5) ↔ sem2971 v := by
  change ((v 0 + v 6 + v 6) < (v 4 + v 5 + v 23)) ↔ ((v 0 - v 4 - v 5 + 2 * v 6 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge485 (v : Vars) : (S v 2 4 5 < S v 0 2 6) ↔ sem2974 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge486 (v : Vars) : (S v 3 4 5 < S v 0 3 6) ↔ sem2976 v := by
  change ((v 19 + v 20 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge487 (v : Vars) : (S v 4 4 5 < S v 0 4 6) ↔ sem2978 v := by
  change ((v 22 + v 23 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge488 (v : Vars) : (S v 4 5 5 < S v 0 5 6) ↔ sem2980 v := by
  change ((v 23 + v 23 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge489 (v : Vars) : (S v 4 5 6 < S v 0 6 6) ↔ sem2982 v := by
  change ((v 23 + v 24 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge490 (v : Vars) : ((L v 4 + L v 5) < (L v 0 + L v 6)) ↔ sem2984 v := by
  change ((v 32 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge491 (v : Vars) : (S v 0 1 4 = S v 4 5 6) ↔ sem8085 v := by
  change ((v 1 + v 4 + v 10) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge492 (v : Vars) : (S v 0 5 6 < S v 0 0 1) ↔ sem2860 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge493 (v : Vars) : (S v 1 5 6 < S v 0 1 1) ↔ sem2862 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge494 (v : Vars) : (S v 2 5 6 < S v 0 1 2) ↔ sem2864 v := by
  change ((v 16 + v 17 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge495 (v : Vars) : (S v 3 5 6 < S v 0 1 3) ↔ sem2858 v := by
  change ((v 20 + v 21 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge496 (v : Vars) : (S v 0 1 5 < S v 5 5 6) ↔ sem2867 v := by
  change ((v 1 + v 5 + v 11) < (v 25 + v 26 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge497 (v : Vars) : (S v 0 1 6 < S v 5 6 6) ↔ sem2869 v := by
  change ((v 1 + v 6 + v 12) < (v 26 + v 26 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge498 (v : Vars) : ((L v 0 + L v 1) < (L v 5 + L v 6)) ↔ sem2871 v := by
  change ((v 28 + v 29) < (v 33 + v 34)) ↔ ((v 28 + v 29 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge499 (v : Vars) : (S v 0 4 5 = S v 1 4 6) ↔ sem8087 v := by
  change ((v 4 + v 5 + v 23) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 10 - v 12 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge500 (v : Vars) : (S v 0 1 6 < S v 0 0 5) ↔ sem2876 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + 2 * v 5 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge501 (v : Vars) : (S v 1 1 6 < S v 0 1 5) ↔ sem2878 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 + v 11 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge502 (v : Vars) : (S v 1 2 6 < S v 0 2 5) ↔ sem2880 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge503 (v : Vars) : (S v 1 3 6 < S v 0 3 5) ↔ sem2874 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 12 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge504 (v : Vars) : (S v 0 5 5 < S v 1 5 6) ↔ sem2883 v := by
  change ((v 5 + v 5 + v 25) < (v 11 + v 12 + v 26)) ↔ ((2 * v 5 - v 11 - v 12 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge505 (v : Vars) : (S v 0 5 6 < S v 1 6 6) ↔ sem2885 v := by
  change ((v 5 + v 6 + v 26) < (v 12 + v 12 + v 27)) ↔ ((v 5 + v 6 - 2 * v 12 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge506 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 6)) ↔ sem2887 v := by
  change ((v 28 + v 33) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge507 (v : Vars) : (S v 0 4 6 = S v 1 4 5) ↔ sem8089 v := by
  change ((v 4 + v 6 + v 24) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge508 (v : Vars) : (S v 0 1 5 < S v 0 0 6) ↔ sem2396 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 5 + 2 * v 6 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge509 (v : Vars) : (S v 1 1 5 < S v 0 1 6) ↔ sem2398 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge510 (v : Vars) : (S v 1 2 5 < S v 0 2 6) ↔ sem2394 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge511 (v : Vars) : (S v 1 3 5 < S v 0 3 6) ↔ sem2400 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge512 (v : Vars) : (S v 0 5 6 < S v 1 5 5) ↔ sem2403 v := by
  change ((v 5 + v 6 + v 26) < (v 11 + v 11 + v 25)) ↔ ((v 5 + v 6 - 2 * v 11 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge513 (v : Vars) : (S v 0 6 6 < S v 1 5 6) ↔ sem2405 v := by
  change ((v 6 + v 6 + v 27) < (v 11 + v 12 + v 26)) ↔ ((2 * v 6 - v 11 - v 12 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge514 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 5)) ↔ sem2407 v := by
  change ((v 28 + v 34) < (v 29 + v 33)) ↔ ((v 28 - v 29 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge515 (v : Vars) : (S v 0 0 6 < S v 0 1 5) ↔ sem2395 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 5 + v 11)) ↔ ((v 0 - v 1 - v 5 + 2 * v 6 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge516 (v : Vars) : (S v 0 1 6 < S v 1 1 5) ↔ sem2397 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 11 + v 11)) ↔ ((v 1 + v 6 - v 7 - 2 * v 11 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge517 (v : Vars) : (S v 0 2 6 < S v 1 2 5) ↔ sem2393 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 11 + v 16)) ↔ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge518 (v : Vars) : (S v 0 3 6 < S v 1 3 5) ↔ sem2399 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge519 (v : Vars) : (S v 1 5 5 < S v 0 5 6) ↔ sem2404 v := by
  change ((v 11 + v 11 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 11 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge520 (v : Vars) : (S v 1 5 6 < S v 0 6 6) ↔ sem2406 v := by
  change ((v 11 + v 12 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 11 - v 12 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge521 (v : Vars) : ((L v 1 + L v 5) < (L v 0 + L v 6)) ↔ sem2408 v := by
  change ((v 29 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge522 (v : Vars) : (S v 0 1 5 = S v 4 5 6) ↔ sem8092 v := by
  change ((v 1 + v 5 + v 11) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge523 (v : Vars) : (S v 3 4 6 < S v 0 1 3) ↔ sem2698 v := by
  change ((v 19 + v 21 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge524 (v : Vars) : (S v 4 4 6 < S v 0 1 4) ↔ sem2706 v := by
  change ((v 22 + v 24 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge525 (v : Vars) : (S v 0 4 5 = S v 1 5 6) ↔ sem8094 v := by
  change ((v 4 + v 5 + v 23) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 11 - v 12 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge526 (v : Vars) : (S v 1 3 6 < S v 0 3 4) ↔ sem2714 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge527 (v : Vars) : (S v 1 4 6 < S v 0 4 4) ↔ sem2722 v := by
  change ((v 10 + v 12 + v 24) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 12 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge528 (v : Vars) : (S v 0 5 6 = S v 1 4 5) ↔ sem8096 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge529 (v : Vars) : (S v 1 3 4 < S v 0 3 6) ↔ sem2352 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge530 (v : Vars) : (S v 0 3 6 < S v 1 3 4) ↔ sem2351 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge531 (v : Vars) : (S v 0 1 6 = S v 4 5 6) ↔ sem8099 v := by
  change ((v 1 + v 6 + v 12) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge532 (v : Vars) : (S v 3 4 5 < S v 0 1 3) ↔ sem2506 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge533 (v : Vars) : (S v 4 4 5 < S v 0 1 4) ↔ sem2514 v := by
  change ((v 22 + v 23 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge534 (v : Vars) : (S v 4 5 5 < S v 0 1 5) ↔ sem2516 v := by
  change ((v 23 + v 23 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge535 (v : Vars) : (S v 0 4 6 = S v 1 5 6) ↔ sem8101 v := by
  change ((v 4 + v 6 + v 24) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 11 - v 12 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge536 (v : Vars) : (S v 1 3 5 < S v 0 3 4) ↔ sem2522 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge537 (v : Vars) : (S v 1 4 5 < S v 0 4 4) ↔ sem2530 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 11 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge538 (v : Vars) : (S v 1 5 5 < S v 0 4 5) ↔ sem2532 v := by
  change ((v 11 + v 11 + v 25) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 11 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge539 (v : Vars) : (S v 0 5 6 = S v 1 4 6) ↔ sem8103 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge540 (v : Vars) : (S v 0 3 5 < S v 1 3 4) ↔ sem2303 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge541 (v : Vars) : (S v 0 2 3 = S v 0 4 5) ↔ sem8107 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 + v 3 - v 4 - v 5 + v 14 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 5 + v 14 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge542 (v : Vars) : (S v 1 2 3 < S v 1 4 5) ↔ sem2987 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 11 + v 23)) ↔ ((v 8 + v 9 - v 10 - v 11 + v 14 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge543 (v : Vars) : (S v 2 2 3 < S v 2 4 5) ↔ sem2989 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 13 + 2 * v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge544 (v : Vars) : (S v 2 3 3 < S v 3 4 5) ↔ sem2991 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 14 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge545 (v : Vars) : (S v 2 3 4 < S v 4 4 5) ↔ sem2993 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge546 (v : Vars) : (S v 2 3 5 < S v 4 5 5) ↔ sem2995 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 14 + v 16 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge547 (v : Vars) : (S v 2 3 6 < S v 4 5 6) ↔ sem2997 v := by
  change ((v 14 + v 17 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 17 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge548 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 5)) ↔ sem2999 v := by
  change ((v 30 + v 31) < (v 32 + v 33)) ↔ ((v 30 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge549 (v : Vars) : (S v 0 2 4 = S v 0 3 5) ↔ sem8109 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 + v 4 - v 5 + v 15 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 5 + v 15 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge550 (v : Vars) : (S v 1 2 4 < S v 1 3 5) ↔ sem3003 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 + v 10 - v 11 + v 15 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge551 (v : Vars) : (S v 2 2 4 < S v 2 3 5) ↔ sem3005 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 + 2 * v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge552 (v : Vars) : (S v 2 3 4 < S v 3 3 5) ↔ sem3007 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge553 (v : Vars) : (S v 2 4 4 < S v 3 4 5) ↔ sem3009 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 15 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge554 (v : Vars) : (S v 2 4 5 < S v 3 5 5) ↔ sem3011 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 15 + v 16 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge555 (v : Vars) : (S v 2 4 6 < S v 3 5 6) ↔ sem3013 v := by
  change ((v 15 + v 17 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 17 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge556 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 5)) ↔ sem3015 v := by
  change ((v 30 + v 32) < (v 31 + v 33)) ↔ ((v 30 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge557 (v : Vars) : (S v 0 2 5 = S v 0 3 4) ↔ sem8111 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 5 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge558 (v : Vars) : (S v 1 2 5 < S v 1 3 4) ↔ sem3019 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 11 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge559 (v : Vars) : (S v 2 2 5 < S v 2 3 4) ↔ sem3021 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge560 (v : Vars) : (S v 2 3 5 < S v 3 3 4) ↔ sem3023 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 16 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge561 (v : Vars) : (S v 2 4 5 < S v 3 4 4) ↔ sem3025 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 16 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge562 (v : Vars) : (S v 2 5 5 < S v 3 4 5) ↔ sem3027 v := by
  change ((v 16 + v 16 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 16 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge563 (v : Vars) : (S v 2 5 6 < S v 3 4 6) ↔ sem3029 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge564 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 4)) ↔ sem3031 v := by
  change ((v 30 + v 33) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge565 (v : Vars) : (S v 1 3 4 < S v 1 2 5) ↔ sem3020 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 9 - v 10 + v 11 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge566 (v : Vars) : (S v 2 3 4 < S v 2 2 5) ↔ sem3022 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 16 + v 16)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge567 (v : Vars) : (S v 3 3 4 < S v 2 3 5) ↔ sem3024 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 16 + v 20)) ↔ (0 < (v 14 + v 16 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge568 (v : Vars) : (S v 3 4 4 < S v 2 4 5) ↔ sem3026 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 16 + v 23)) ↔ (0 < (v 15 + v 16 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge569 (v : Vars) : (S v 3 4 5 < S v 2 5 5) ↔ sem3028 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 16 + v 25)) ↔ (0 < (2 * v 16 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge570 (v : Vars) : (S v 3 4 6 < S v 2 5 6) ↔ sem3030 v := by
  change ((v 19 + v 21 + v 24) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge571 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 5)) ↔ sem3032 v := by
  change ((v 31 + v 32) < (v 30 + v 33)) ↔ (0 < (v 30 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge572 (v : Vars) : (S v 0 2 3 = S v 2 4 5) ↔ sem8114 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge573 (v : Vars) : (S v 1 4 5 < S v 0 1 3) ↔ sem2458 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge574 (v : Vars) : (S v 0 2 4 = S v 2 3 5) ↔ sem8116 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 16 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge575 (v : Vars) : (S v 1 3 5 < S v 0 1 4) ↔ sem2474 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge576 (v : Vars) : (S v 0 2 5 = S v 2 3 4) ↔ sem8118 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge577 (v : Vars) : (S v 1 3 4 < S v 0 1 5) ↔ sem2490 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge578 (v : Vars) : (S v 0 1 5 < S v 1 3 4) ↔ sem2489 v := by
  change ((v 1 + v 5 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge579 (v : Vars) : (S v 0 2 3 = S v 3 4 5) ↔ sem8121 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge580 (v : Vars) : (S v 0 4 5 < S v 0 0 2) ↔ sem3036 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge581 (v : Vars) : (S v 1 4 5 < S v 0 1 2) ↔ sem3038 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge582 (v : Vars) : (S v 2 4 5 < S v 0 2 2) ↔ sem3040 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge583 (v : Vars) : (S v 0 2 4 < S v 4 4 5) ↔ sem3041 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 23 + v 23)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge584 (v : Vars) : (S v 0 2 5 < S v 4 5 5) ↔ sem3043 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 23 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge585 (v : Vars) : (S v 0 2 6 < S v 4 5 6) ↔ sem3045 v := by
  change ((v 2 + v 6 + v 17) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge586 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 5)) ↔ sem3047 v := by
  change ((v 28 + v 30) < (v 32 + v 33)) ↔ ((v 28 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge587 (v : Vars) : (S v 0 3 4 = S v 2 3 5) ↔ sem8123 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 4 - v 14 - v 16 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 16 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge588 (v : Vars) : (S v 0 2 5 < S v 0 0 4) ↔ sem3052 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge589 (v : Vars) : (S v 1 2 5 < S v 0 1 4) ↔ sem3054 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge590 (v : Vars) : (S v 2 2 5 < S v 0 2 4) ↔ sem3056 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge591 (v : Vars) : (S v 0 4 4 < S v 2 4 5) ↔ sem3057 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 16 + v 23)) ↔ ((2 * v 4 - v 15 - v 16 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge592 (v : Vars) : (S v 0 4 5 < S v 2 5 5) ↔ sem3059 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 16 + v 25)) ↔ ((v 4 + v 5 - 2 * v 16 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge593 (v : Vars) : (S v 0 4 6 < S v 2 5 6) ↔ sem3061 v := by
  change ((v 4 + v 6 + v 24) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 6 - v 16 - v 17 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge594 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 5)) ↔ sem3063 v := by
  change ((v 28 + v 32) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge595 (v : Vars) : (S v 0 3 5 = S v 2 3 4) ↔ sem8125 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge596 (v : Vars) : (S v 0 2 4 < S v 0 0 5) ↔ sem2284 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 5 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge597 (v : Vars) : (S v 1 2 4 < S v 0 1 5) ↔ sem2282 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge598 (v : Vars) : (S v 0 4 5 < S v 2 4 4) ↔ sem2289 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 5 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge599 (v : Vars) : (S v 0 5 5 < S v 2 4 5) ↔ sem2291 v := by
  change ((v 5 + v 5 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 5 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
