module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge480 (v : Vars) : (S v 0 2 6 = S v 1 4 6) ↔ sem8060 v := by
  change ((v 2 + v 6 + v 17) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 2 + v 6 - v 10 - v 12 + v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 10 - v 12 + v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge481 (v : Vars) : (S v 1 4 5 < S v 0 2 5) ↔ sem2458 v := by
  change ((v 10 + v 11 + v 23) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 10 - v 11 + v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge482 (v : Vars) : (S v 0 4 6 = S v 1 2 6) ↔ sem8062 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 4 + v 6 - v 8 - v 12 - v 17 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge483 (v : Vars) : (S v 0 4 5 < S v 1 2 5) ↔ sem2115 v := by
  change ((v 4 + v 5 + v 23) < (v 8 + v 11 + v 16)) ↔ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge484 (v : Vars) : (S v 0 1 2 = S v 0 5 6) ↔ sem8066 v := by
  change ((v 1 + v 2 + v 8) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 2 - v 5 - v 6 + v 8 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 - v 5 - v 6 + v 8 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge485 (v : Vars) : (S v 1 1 2 < S v 1 5 6) ↔ sem2651 v := by
  change ((v 7 + v 8 + v 8) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 8 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge486 (v : Vars) : (S v 1 2 2 < S v 2 5 6) ↔ sem2653 v := by
  change ((v 8 + v 8 + v 13) < (v 16 + v 17 + v 26)) ↔ ((2 * v 8 + v 13 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge487 (v : Vars) : (S v 1 2 3 < S v 3 5 6) ↔ sem2655 v := by
  change ((v 8 + v 9 + v 14) < (v 20 + v 21 + v 26)) ↔ ((v 8 + v 9 + v 14 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge488 (v : Vars) : (S v 1 2 4 < S v 4 5 6) ↔ sem2657 v := by
  change ((v 8 + v 10 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge489 (v : Vars) : (S v 1 2 5 < S v 5 5 6) ↔ sem2659 v := by
  change ((v 8 + v 11 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge490 (v : Vars) : (S v 1 2 6 < S v 5 6 6) ↔ sem2661 v := by
  change ((v 8 + v 12 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge491 (v : Vars) : ((L v 1 + L v 2) < (L v 5 + L v 6)) ↔ sem2663 v := by
  change ((v 29 + v 30) < (v 33 + v 34)) ↔ ((v 29 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge492 (v : Vars) : (S v 0 1 5 = S v 0 2 6) ↔ sem8068 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 6 + v 17)) ↔ ¬ ((v 1 - v 2 + v 5 - v 6 + v 11 - v 17) < 0) ∧ ¬ (0 < (v 1 - v 2 + v 5 - v 6 + v 11 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge493 (v : Vars) : (S v 1 1 5 < S v 1 2 6) ↔ sem2667 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 12 + v 17)) ↔ ((v 7 - v 8 + 2 * v 11 - v 12 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge494 (v : Vars) : (S v 1 2 5 < S v 2 2 6) ↔ sem2669 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 17 + v 17)) ↔ ((v 8 + v 11 - v 13 + v 16 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge495 (v : Vars) : (S v 1 3 5 < S v 2 3 6) ↔ sem2671 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 17 + v 21)) ↔ ((v 9 + v 11 - v 14 - v 17 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge496 (v : Vars) : (S v 1 4 5 < S v 2 4 6) ↔ sem2673 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge497 (v : Vars) : (S v 1 5 5 < S v 2 5 6) ↔ sem2675 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 11 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge498 (v : Vars) : (S v 1 5 6 < S v 2 6 6) ↔ sem2677 v := by
  change ((v 11 + v 12 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 11 + v 12 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge499 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 6)) ↔ sem2679 v := by
  change ((v 29 + v 33) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge500 (v : Vars) : (S v 0 1 6 = S v 0 2 5) ↔ sem8070 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 5 + v 16)) ↔ ¬ ((v 1 - v 2 - v 5 + v 6 + v 12 - v 16) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge501 (v : Vars) : (S v 1 1 6 < S v 1 2 5) ↔ sem2683 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 7 - v 8 - v 11 + 2 * v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge502 (v : Vars) : (S v 1 2 6 < S v 2 2 5) ↔ sem2685 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 8 + v 12 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge503 (v : Vars) : (S v 1 3 6 < S v 2 3 5) ↔ sem2687 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge504 (v : Vars) : (S v 1 4 6 < S v 2 4 5) ↔ sem2689 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge505 (v : Vars) : (S v 1 5 6 < S v 2 5 5) ↔ sem2691 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 11 + v 12 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge506 (v : Vars) : (S v 1 6 6 < S v 2 5 6) ↔ sem2693 v := by
  change ((v 12 + v 12 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 12 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge507 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 5)) ↔ sem2695 v := by
  change ((v 29 + v 34) < (v 30 + v 33)) ↔ ((v 29 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge508 (v : Vars) : (S v 1 2 5 < S v 1 1 6) ↔ sem2684 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 11 + 2 * v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge509 (v : Vars) : (S v 2 2 5 < S v 1 2 6) ↔ sem2686 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge510 (v : Vars) : (S v 2 3 5 < S v 1 3 6) ↔ sem2688 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge511 (v : Vars) : (S v 2 4 5 < S v 1 4 6) ↔ sem2690 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge512 (v : Vars) : (S v 2 5 5 < S v 1 5 6) ↔ sem2692 v := by
  change ((v 16 + v 16 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge513 (v : Vars) : (S v 2 5 6 < S v 1 6 6) ↔ sem2694 v := by
  change ((v 16 + v 17 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge514 (v : Vars) : ((L v 2 + L v 5) < (L v 1 + L v 6)) ↔ sem2696 v := by
  change ((v 30 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge515 (v : Vars) : (S v 0 1 2 = S v 1 5 6) ↔ sem8073 v := by
  change ((v 1 + v 2 + v 8) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 2 + v 8 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge516 (v : Vars) : (S v 0 5 6 < S v 0 0 2) ↔ sem2700 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge517 (v : Vars) : (S v 0 2 2 < S v 2 5 6) ↔ sem2701 v := by
  change ((v 2 + v 2 + v 13) < (v 16 + v 17 + v 26)) ↔ ((2 * v 2 + v 13 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge518 (v : Vars) : (S v 0 2 3 < S v 3 5 6) ↔ sem2703 v := by
  change ((v 2 + v 3 + v 14) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge519 (v : Vars) : (S v 0 2 4 < S v 4 5 6) ↔ sem2705 v := by
  change ((v 2 + v 4 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge520 (v : Vars) : (S v 0 2 5 < S v 5 5 6) ↔ sem2707 v := by
  change ((v 2 + v 5 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge521 (v : Vars) : (S v 0 2 6 < S v 5 6 6) ↔ sem2709 v := by
  change ((v 2 + v 6 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge522 (v : Vars) : ((L v 0 + L v 2) < (L v 5 + L v 6)) ↔ sem2711 v := by
  change ((v 28 + v 30) < (v 33 + v 34)) ↔ ((v 28 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge523 (v : Vars) : (S v 0 1 5 = S v 1 2 6) ↔ sem8075 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 1 + v 5 - v 8 + v 11 - v 12 - v 17) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge524 (v : Vars) : (S v 0 2 6 < S v 0 0 5) ↔ sem2716 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 + 2 * v 5 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge525 (v : Vars) : (S v 0 2 5 < S v 2 2 6) ↔ sem2717 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 17 + v 17)) ↔ ((v 2 + v 5 - v 13 + v 16 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge526 (v : Vars) : (S v 0 3 5 < S v 2 3 6) ↔ sem2719 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 17 + v 21)) ↔ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge527 (v : Vars) : (S v 0 4 5 < S v 2 4 6) ↔ sem2721 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 4 + v 5 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge528 (v : Vars) : (S v 0 5 5 < S v 2 5 6) ↔ sem2723 v := by
  change ((v 5 + v 5 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 5 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge529 (v : Vars) : (S v 0 5 6 < S v 2 6 6) ↔ sem2725 v := by
  change ((v 5 + v 6 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 5 + v 6 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge530 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 6)) ↔ sem2727 v := by
  change ((v 28 + v 33) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge531 (v : Vars) : (S v 0 1 6 = S v 1 2 5) ↔ sem8077 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge532 (v : Vars) : (S v 0 2 5 < S v 0 0 6) ↔ sem2732 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 5 + 2 * v 6 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge533 (v : Vars) : (S v 0 2 6 < S v 2 2 5) ↔ sem2733 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 2 + v 6 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge534 (v : Vars) : (S v 0 3 6 < S v 2 3 5) ↔ sem2735 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge535 (v : Vars) : (S v 0 4 6 < S v 2 4 5) ↔ sem2737 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge536 (v : Vars) : (S v 0 5 6 < S v 2 5 5) ↔ sem2739 v := by
  change ((v 5 + v 6 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 5 + v 6 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge537 (v : Vars) : (S v 0 6 6 < S v 2 5 6) ↔ sem2741 v := by
  change ((v 6 + v 6 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 6 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge538 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 5)) ↔ sem2743 v := by
  change ((v 28 + v 34) < (v 30 + v 33)) ↔ ((v 28 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge539 (v : Vars) : (S v 0 0 6 < S v 0 2 5) ↔ sem2731 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 5 + v 16)) ↔ ((v 0 - v 2 - v 5 + 2 * v 6 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge540 (v : Vars) : (S v 2 2 5 < S v 0 2 6) ↔ sem2734 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge541 (v : Vars) : (S v 2 3 5 < S v 0 3 6) ↔ sem2736 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge542 (v : Vars) : (S v 2 4 5 < S v 0 4 6) ↔ sem2738 v := by
  change ((v 15 + v 16 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge543 (v : Vars) : (S v 2 5 5 < S v 0 5 6) ↔ sem2740 v := by
  change ((v 16 + v 16 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge544 (v : Vars) : (S v 2 5 6 < S v 0 6 6) ↔ sem2742 v := by
  change ((v 16 + v 17 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge545 (v : Vars) : ((L v 2 + L v 5) < (L v 0 + L v 6)) ↔ sem2744 v := by
  change ((v 30 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge546 (v : Vars) : (S v 0 1 2 = S v 2 5 6) ↔ sem8080 v := by
  change ((v 1 + v 2 + v 8) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 2 + v 8 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge547 (v : Vars) : (S v 0 5 6 < S v 0 0 1) ↔ sem2748 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge548 (v : Vars) : (S v 1 5 6 < S v 0 1 1) ↔ sem2750 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge549 (v : Vars) : (S v 0 1 3 < S v 3 5 6) ↔ sem2751 v := by
  change ((v 1 + v 3 + v 9) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 3 + v 9 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge550 (v : Vars) : (S v 0 1 4 < S v 4 5 6) ↔ sem2753 v := by
  change ((v 1 + v 4 + v 10) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge551 (v : Vars) : (S v 0 1 5 < S v 5 5 6) ↔ sem2755 v := by
  change ((v 1 + v 5 + v 11) < (v 25 + v 26 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge552 (v : Vars) : (S v 0 1 6 < S v 5 6 6) ↔ sem2757 v := by
  change ((v 1 + v 6 + v 12) < (v 26 + v 26 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge553 (v : Vars) : ((L v 0 + L v 1) < (L v 5 + L v 6)) ↔ sem2759 v := by
  change ((v 28 + v 29) < (v 33 + v 34)) ↔ ((v 28 + v 29 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge554 (v : Vars) : (S v 0 2 5 = S v 1 2 6) ↔ sem8082 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 2 + v 5 - v 8 - v 12 + v 16 - v 17) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge555 (v : Vars) : (S v 0 1 6 < S v 0 0 5) ↔ sem2764 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + 2 * v 5 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge556 (v : Vars) : (S v 1 1 6 < S v 0 1 5) ↔ sem2766 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 + v 11 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge557 (v : Vars) : (S v 0 3 5 < S v 1 3 6) ↔ sem2767 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 12 + v 21)) ↔ ((v 3 + v 5 - v 9 - v 12 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge558 (v : Vars) : (S v 0 4 5 < S v 1 4 6) ↔ sem2769 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 12 + v 24)) ↔ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge559 (v : Vars) : (S v 0 5 5 < S v 1 5 6) ↔ sem2771 v := by
  change ((v 5 + v 5 + v 25) < (v 11 + v 12 + v 26)) ↔ ((2 * v 5 - v 11 - v 12 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge560 (v : Vars) : (S v 0 5 6 < S v 1 6 6) ↔ sem2773 v := by
  change ((v 5 + v 6 + v 26) < (v 12 + v 12 + v 27)) ↔ ((v 5 + v 6 - 2 * v 12 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge561 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 6)) ↔ sem2775 v := by
  change ((v 28 + v 33) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge562 (v : Vars) : (S v 0 2 6 = S v 1 2 5) ↔ sem8084 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge563 (v : Vars) : (S v 0 1 5 < S v 0 0 6) ↔ sem2780 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 5 + 2 * v 6 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge564 (v : Vars) : (S v 1 1 5 < S v 0 1 6) ↔ sem2782 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge565 (v : Vars) : (S v 0 3 6 < S v 1 3 5) ↔ sem2783 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge566 (v : Vars) : (S v 0 4 6 < S v 1 4 5) ↔ sem2785 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 11 + v 23)) ↔ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge567 (v : Vars) : (S v 0 5 6 < S v 1 5 5) ↔ sem2787 v := by
  change ((v 5 + v 6 + v 26) < (v 11 + v 11 + v 25)) ↔ ((v 5 + v 6 - 2 * v 11 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge568 (v : Vars) : (S v 0 6 6 < S v 1 5 6) ↔ sem2789 v := by
  change ((v 6 + v 6 + v 27) < (v 11 + v 12 + v 26)) ↔ ((2 * v 6 - v 11 - v 12 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge569 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 5)) ↔ sem2791 v := by
  change ((v 28 + v 34) < (v 29 + v 33)) ↔ ((v 28 - v 29 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge570 (v : Vars) : (S v 0 0 6 < S v 0 1 5) ↔ sem2779 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 5 + v 11)) ↔ ((v 0 - v 1 - v 5 + 2 * v 6 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge571 (v : Vars) : (S v 0 1 6 < S v 1 1 5) ↔ sem2781 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 11 + v 11)) ↔ ((v 1 + v 6 - v 7 - 2 * v 11 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge572 (v : Vars) : (S v 1 3 5 < S v 0 3 6) ↔ sem2784 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge573 (v : Vars) : (S v 1 4 5 < S v 0 4 6) ↔ sem2786 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge574 (v : Vars) : (S v 1 5 5 < S v 0 5 6) ↔ sem2788 v := by
  change ((v 11 + v 11 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 11 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge575 (v : Vars) : (S v 1 5 6 < S v 0 6 6) ↔ sem2790 v := by
  change ((v 11 + v 12 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 11 - v 12 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge576 (v : Vars) : ((L v 1 + L v 5) < (L v 0 + L v 6)) ↔ sem2792 v := by
  change ((v 29 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge577 (v : Vars) : (S v 0 1 5 = S v 2 5 6) ↔ sem8087 v := by
  change ((v 1 + v 5 + v 11) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge578 (v : Vars) : (S v 2 4 6 < S v 0 1 4) ↔ sem2618 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge579 (v : Vars) : (S v 0 2 5 = S v 1 5 6) ↔ sem8089 v := by
  change ((v 2 + v 5 + v 16) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 2 + v 5 - v 11 - v 12 + v 16 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 11 - v 12 + v 16 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge580 (v : Vars) : (S v 1 4 6 < S v 0 2 4) ↔ sem2634 v := by
  change ((v 10 + v 12 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 10 - v 12 + v 15 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge581 (v : Vars) : (S v 0 5 6 = S v 1 2 5) ↔ sem8091 v := by
  change ((v 5 + v 6 + v 26) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 5 + v 6 - v 8 - v 11 - v 16 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 8 - v 11 - v 16 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge582 (v : Vars) : (S v 0 4 6 < S v 1 2 4) ↔ sem2257 v := by
  change ((v 4 + v 6 + v 24) < (v 8 + v 10 + v 15)) ↔ ((v 4 + v 6 - v 8 - v 10 - v 15 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge583 (v : Vars) : (S v 0 1 6 = S v 2 5 6) ↔ sem8094 v := by
  change ((v 1 + v 6 + v 12) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge584 (v : Vars) : (S v 2 4 5 < S v 0 1 4) ↔ sem2410 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge585 (v : Vars) : (S v 2 5 5 < S v 0 1 5) ↔ sem2420 v := by
  change ((v 16 + v 16 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 16 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge586 (v : Vars) : (S v 0 2 6 = S v 1 5 6) ↔ sem8096 v := by
  change ((v 2 + v 6 + v 17) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 2 + v 6 - v 11 - v 12 + v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 11 - v 12 + v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge587 (v : Vars) : (S v 1 4 5 < S v 0 2 4) ↔ sem2426 v := by
  change ((v 10 + v 11 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 10 - v 11 + v 15 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge588 (v : Vars) : (S v 1 5 5 < S v 0 2 5) ↔ sem2436 v := by
  change ((v 11 + v 11 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - 2 * v 11 + v 16 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge589 (v : Vars) : (S v 0 5 6 = S v 1 2 6) ↔ sem8098 v := by
  change ((v 5 + v 6 + v 26) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 5 + v 6 - v 8 - v 12 - v 17 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge590 (v : Vars) : (S v 0 4 5 < S v 1 2 4) ↔ sem2193 v := by
  change ((v 4 + v 5 + v 23) < (v 8 + v 10 + v 15)) ↔ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge591 (v : Vars) : (S v 0 1 3 = S v 0 4 5) ↔ sem8102 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 + v 3 - v 4 - v 5 + v 9 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 5 + v 9 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge592 (v : Vars) : (S v 1 1 3 < S v 1 4 5) ↔ sem2795 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 11 + v 23)) ↔ ((v 7 + 2 * v 9 - v 10 - v 11 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge593 (v : Vars) : (S v 1 2 3 < S v 2 4 5) ↔ sem2797 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge594 (v : Vars) : (S v 1 3 3 < S v 3 4 5) ↔ sem2799 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 9 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge595 (v : Vars) : (S v 1 3 4 < S v 4 4 5) ↔ sem2801 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge596 (v : Vars) : (S v 1 3 5 < S v 4 5 5) ↔ sem2803 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 9 + v 11 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge597 (v : Vars) : (S v 1 3 6 < S v 4 5 6) ↔ sem2805 v := by
  change ((v 9 + v 12 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 12 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge598 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 5)) ↔ sem2807 v := by
  change ((v 29 + v 31) < (v 32 + v 33)) ↔ ((v 29 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge599 (v : Vars) : (S v 0 1 4 = S v 0 3 5) ↔ sem8104 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 1 - v 3 + v 4 - v 5 + v 10 - v 20) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 5 + v 10 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34352390144
