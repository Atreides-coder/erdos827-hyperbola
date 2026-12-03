module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge480 (v : Vars) : (S v 1 1 3 < S v 0 1 4) ↔ sem2094 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 - 2 * v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge481 (v : Vars) : (S v 1 2 3 < S v 0 2 4) ↔ sem2090 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 9 - v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge482 (v : Vars) : (S v 0 4 6 < S v 1 3 6) ↔ sem2101 v := by
  change ((v 4 + v 6 + v 24) < (v 9 + v 12 + v 21)) ↔ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge483 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 3)) ↔ sem2103 v := by
  change ((v 28 + v 32) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge484 (v : Vars) : (S v 0 2 4 < S v 1 2 3) ↔ sem2089 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 4 - v 8 - v 9 - v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge485 (v : Vars) : (S v 0 3 4 < S v 1 3 3) ↔ sem2095 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 4 - 2 * v 9 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge486 (v : Vars) : (S v 0 4 4 < S v 1 3 4) ↔ sem2097 v := by
  change ((v 4 + v 4 + v 22) < (v 9 + v 10 + v 19)) ↔ ((2 * v 4 - v 9 - v 10 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge487 (v : Vars) : (S v 0 1 3 = S v 0 4 6) ↔ sem8088 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 + v 3 - v 4 - v 6 + v 9 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 6 + v 9 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge488 (v : Vars) : (S v 1 1 3 < S v 1 4 6) ↔ sem2763 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 12 + v 24)) ↔ ((v 7 + 2 * v 9 - v 10 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge489 (v : Vars) : (S v 1 2 3 < S v 2 4 6) ↔ sem2765 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge490 (v : Vars) : (S v 1 3 3 < S v 3 4 6) ↔ sem2767 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 9 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge491 (v : Vars) : (S v 1 3 4 < S v 4 4 6) ↔ sem2769 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge492 (v : Vars) : (S v 1 3 5 < S v 4 5 6) ↔ sem2771 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 11 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge493 (v : Vars) : (S v 1 3 6 < S v 4 6 6) ↔ sem2773 v := by
  change ((v 9 + v 12 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 9 + v 12 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge494 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 6)) ↔ sem2775 v := by
  change ((v 29 + v 31) < (v 32 + v 34)) ↔ ((v 29 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge495 (v : Vars) : (S v 0 1 4 = S v 0 3 6) ↔ sem8090 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 1 - v 3 + v 4 - v 6 + v 10 - v 21) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 6 + v 10 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge496 (v : Vars) : (S v 1 1 4 < S v 1 3 6) ↔ sem2779 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 12 + v 21)) ↔ ((v 7 - v 9 + 2 * v 10 - v 12 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge497 (v : Vars) : (S v 1 2 4 < S v 2 3 6) ↔ sem2781 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge498 (v : Vars) : (S v 1 3 4 < S v 3 3 6) ↔ sem2783 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge499 (v : Vars) : (S v 1 4 4 < S v 3 4 6) ↔ sem2785 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 10 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge500 (v : Vars) : (S v 1 4 5 < S v 3 5 6) ↔ sem2787 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 11 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge501 (v : Vars) : (S v 1 4 6 < S v 3 6 6) ↔ sem2789 v := by
  change ((v 10 + v 12 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 10 + v 12 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge502 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 6)) ↔ sem2791 v := by
  change ((v 29 + v 32) < (v 31 + v 34)) ↔ ((v 29 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge503 (v : Vars) : (S v 0 1 6 = S v 0 3 4) ↔ sem8092 v := by
  change ((v 1 + v 6 + v 12) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 6 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge504 (v : Vars) : (S v 1 1 6 < S v 1 3 4) ↔ sem2795 v := by
  change ((v 7 + v 12 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge505 (v : Vars) : (S v 1 2 6 < S v 2 3 4) ↔ sem2797 v := by
  change ((v 8 + v 12 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 12 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge506 (v : Vars) : (S v 1 3 6 < S v 3 3 4) ↔ sem2799 v := by
  change ((v 9 + v 12 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 12 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge507 (v : Vars) : (S v 1 4 6 < S v 3 4 4) ↔ sem2801 v := by
  change ((v 10 + v 12 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 12 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge508 (v : Vars) : (S v 1 5 6 < S v 3 4 5) ↔ sem2803 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge509 (v : Vars) : (S v 1 6 6 < S v 3 4 6) ↔ sem2805 v := by
  change ((v 12 + v 12 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 12 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge510 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 4)) ↔ sem2807 v := by
  change ((v 29 + v 34) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge511 (v : Vars) : (S v 1 3 4 < S v 1 1 6) ↔ sem2796 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge512 (v : Vars) : (S v 2 3 4 < S v 1 2 6) ↔ sem2798 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge513 (v : Vars) : (S v 3 3 4 < S v 1 3 6) ↔ sem2800 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge514 (v : Vars) : (S v 3 4 4 < S v 1 4 6) ↔ sem2802 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge515 (v : Vars) : (S v 3 4 5 < S v 1 5 6) ↔ sem2804 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge516 (v : Vars) : (S v 3 4 6 < S v 1 6 6) ↔ sem2806 v := by
  change ((v 19 + v 21 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge517 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 6)) ↔ sem2808 v := by
  change ((v 31 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge518 (v : Vars) : (S v 0 1 3 = S v 1 4 6) ↔ sem8095 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge519 (v : Vars) : (S v 0 4 6 < S v 0 0 3) ↔ sem2812 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge520 (v : Vars) : (S v 0 2 3 < S v 2 4 6) ↔ sem2813 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge521 (v : Vars) : (S v 0 3 3 < S v 3 4 6) ↔ sem2815 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 3 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge522 (v : Vars) : (S v 0 3 4 < S v 4 4 6) ↔ sem2817 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge523 (v : Vars) : (S v 0 3 5 < S v 4 5 6) ↔ sem2819 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge524 (v : Vars) : (S v 0 3 6 < S v 4 6 6) ↔ sem2821 v := by
  change ((v 3 + v 6 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge525 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 6)) ↔ sem2823 v := by
  change ((v 28 + v 31) < (v 32 + v 34)) ↔ ((v 28 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge526 (v : Vars) : (S v 0 1 4 = S v 1 3 6) ↔ sem8097 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 12 - v 21) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge527 (v : Vars) : (S v 0 3 6 < S v 0 0 4) ↔ sem2828 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge528 (v : Vars) : (S v 0 2 4 < S v 2 3 6) ↔ sem2829 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge529 (v : Vars) : (S v 0 3 4 < S v 3 3 6) ↔ sem2831 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge530 (v : Vars) : (S v 0 4 4 < S v 3 4 6) ↔ sem2833 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 4 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge531 (v : Vars) : (S v 0 4 5 < S v 3 5 6) ↔ sem2835 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 5 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge532 (v : Vars) : (S v 0 4 6 < S v 3 6 6) ↔ sem2837 v := by
  change ((v 4 + v 6 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 4 + v 6 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge533 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 6)) ↔ sem2839 v := by
  change ((v 28 + v 32) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge534 (v : Vars) : (S v 0 1 6 = S v 1 3 4) ↔ sem8099 v := by
  change ((v 1 + v 6 + v 12) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge535 (v : Vars) : (S v 0 3 4 < S v 0 0 6) ↔ sem2844 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 6 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge536 (v : Vars) : (S v 0 2 6 < S v 2 3 4) ↔ sem2845 v := by
  change ((v 2 + v 6 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge537 (v : Vars) : (S v 0 3 6 < S v 3 3 4) ↔ sem2847 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 6 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge538 (v : Vars) : (S v 0 4 6 < S v 3 4 4) ↔ sem2849 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 6 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge539 (v : Vars) : (S v 0 5 6 < S v 3 4 5) ↔ sem2851 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge540 (v : Vars) : (S v 0 6 6 < S v 3 4 6) ↔ sem2853 v := by
  change ((v 6 + v 6 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 6 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge541 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 4)) ↔ sem2855 v := by
  change ((v 28 + v 34) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge542 (v : Vars) : (S v 0 0 6 < S v 0 3 4) ↔ sem2843 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 6 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge543 (v : Vars) : (S v 2 3 4 < S v 0 2 6) ↔ sem2846 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge544 (v : Vars) : (S v 3 3 4 < S v 0 3 6) ↔ sem2848 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge545 (v : Vars) : (S v 3 4 4 < S v 0 4 6) ↔ sem2850 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge546 (v : Vars) : (S v 3 4 5 < S v 0 5 6) ↔ sem2852 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge547 (v : Vars) : (S v 3 4 6 < S v 0 6 6) ↔ sem2854 v := by
  change ((v 19 + v 21 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge548 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 6)) ↔ sem2856 v := by
  change ((v 31 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge549 (v : Vars) : (S v 0 1 3 = S v 3 4 6) ↔ sem8102 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge550 (v : Vars) : (S v 0 4 6 < S v 0 0 1) ↔ sem2860 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge551 (v : Vars) : (S v 1 4 6 < S v 0 1 1) ↔ sem2862 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge552 (v : Vars) : (S v 2 4 6 < S v 0 1 2) ↔ sem2864 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge553 (v : Vars) : (S v 0 1 4 < S v 4 4 6) ↔ sem2865 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 24 + v 24)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge554 (v : Vars) : (S v 0 1 5 < S v 4 5 6) ↔ sem2867 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge555 (v : Vars) : (S v 0 1 6 < S v 4 6 6) ↔ sem2869 v := by
  change ((v 1 + v 6 + v 12) < (v 24 + v 24 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge556 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 6)) ↔ sem2871 v := by
  change ((v 28 + v 29) < (v 32 + v 34)) ↔ ((v 28 + v 29 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge557 (v : Vars) : (S v 0 3 4 = S v 1 3 6) ↔ sem8104 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 3 + v 4 - v 9 - v 12 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge558 (v : Vars) : (S v 0 1 6 < S v 0 0 4) ↔ sem2876 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge559 (v : Vars) : (S v 1 1 6 < S v 0 1 4) ↔ sem2878 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge560 (v : Vars) : (S v 1 2 6 < S v 0 2 4) ↔ sem2880 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge561 (v : Vars) : (S v 0 4 4 < S v 1 4 6) ↔ sem2881 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 12 + v 24)) ↔ ((2 * v 4 - v 10 - v 12 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge562 (v : Vars) : (S v 0 4 5 < S v 1 5 6) ↔ sem2883 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge563 (v : Vars) : (S v 0 4 6 < S v 1 6 6) ↔ sem2885 v := by
  change ((v 4 + v 6 + v 24) < (v 12 + v 12 + v 27)) ↔ ((v 4 + v 6 - 2 * v 12 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge564 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 6)) ↔ sem2887 v := by
  change ((v 28 + v 32) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge565 (v : Vars) : (S v 0 3 6 = S v 1 3 4) ↔ sem8106 v := by
  change ((v 3 + v 6 + v 21) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge566 (v : Vars) : (S v 0 1 4 < S v 0 0 6) ↔ sem2348 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 6 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge567 (v : Vars) : (S v 1 1 4 < S v 0 1 6) ↔ sem2350 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 10 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge568 (v : Vars) : (S v 1 2 4 < S v 0 2 6) ↔ sem2346 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge569 (v : Vars) : (S v 0 4 6 < S v 1 4 4) ↔ sem2353 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 6 - 2 * v 10 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge570 (v : Vars) : (S v 0 5 6 < S v 1 4 5) ↔ sem2355 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 11 + v 23)) ↔ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge571 (v : Vars) : (S v 0 6 6 < S v 1 4 6) ↔ sem2357 v := by
  change ((v 6 + v 6 + v 27) < (v 10 + v 12 + v 24)) ↔ ((2 * v 6 - v 10 - v 12 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge572 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 4)) ↔ sem2359 v := by
  change ((v 28 + v 34) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge573 (v : Vars) : (S v 0 0 6 < S v 0 1 4) ↔ sem2347 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 6 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge574 (v : Vars) : (S v 0 1 6 < S v 1 1 4) ↔ sem2349 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 6 - v 7 - 2 * v 10 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge575 (v : Vars) : (S v 0 2 6 < S v 1 2 4) ↔ sem2345 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge576 (v : Vars) : (S v 1 4 4 < S v 0 4 6) ↔ sem2354 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 10 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge577 (v : Vars) : (S v 1 4 5 < S v 0 5 6) ↔ sem2356 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge578 (v : Vars) : (S v 1 4 6 < S v 0 6 6) ↔ sem2358 v := by
  change ((v 10 + v 12 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 10 - v 12 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge579 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 6)) ↔ sem2360 v := by
  change ((v 29 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge580 (v : Vars) : (S v 0 1 4 = S v 3 4 6) ↔ sem8109 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge581 (v : Vars) : (S v 0 3 6 < S v 0 0 1) ↔ sem2892 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge582 (v : Vars) : (S v 1 3 6 < S v 0 1 1) ↔ sem2894 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge583 (v : Vars) : (S v 2 3 6 < S v 0 1 2) ↔ sem2896 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge584 (v : Vars) : (S v 3 3 6 < S v 0 1 3) ↔ sem2898 v := by
  change ((v 18 + v 21 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge585 (v : Vars) : (S v 0 1 5 < S v 3 5 6) ↔ sem2899 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge586 (v : Vars) : (S v 0 1 6 < S v 3 6 6) ↔ sem2901 v := by
  change ((v 1 + v 6 + v 12) < (v 21 + v 21 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge587 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 6)) ↔ sem2903 v := by
  change ((v 28 + v 29) < (v 31 + v 34)) ↔ ((v 28 + v 29 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge588 (v : Vars) : (S v 0 3 4 = S v 1 4 6) ↔ sem8111 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 4 - v 10 - v 12 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 12 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge589 (v : Vars) : (S v 0 1 6 < S v 0 0 3) ↔ sem2908 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge590 (v : Vars) : (S v 1 1 6 < S v 0 1 3) ↔ sem2910 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge591 (v : Vars) : (S v 1 2 6 < S v 0 2 3) ↔ sem2912 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 12 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge592 (v : Vars) : (S v 1 3 6 < S v 0 3 3) ↔ sem2914 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 12 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge593 (v : Vars) : (S v 0 3 5 < S v 1 5 6) ↔ sem2915 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 5 - v 11 - v 12 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge594 (v : Vars) : (S v 0 3 6 < S v 1 6 6) ↔ sem2917 v := by
  change ((v 3 + v 6 + v 21) < (v 12 + v 12 + v 27)) ↔ ((v 3 + v 6 - 2 * v 12 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge595 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 6)) ↔ sem2919 v := by
  change ((v 28 + v 31) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge596 (v : Vars) : (S v 0 4 6 = S v 1 3 4) ↔ sem8113 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 6 - v 9 - v 10 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 10 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge597 (v : Vars) : (S v 0 1 3 < S v 0 0 6) ↔ sem2236 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 6 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge598 (v : Vars) : (S v 1 1 3 < S v 0 1 6) ↔ sem2238 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 9 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge599 (v : Vars) : (S v 1 2 3 < S v 0 2 6) ↔ sem2234 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 9 - v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
