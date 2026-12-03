module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge600 (v : Vars) : (S v 0 3 5 < S v 5 5 6) ↔ sem2979 v := by
  change ((v 3 + v 5 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge601 (v : Vars) : (S v 0 3 6 < S v 5 6 6) ↔ sem2981 v := by
  change ((v 3 + v 6 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge602 (v : Vars) : ((L v 0 + L v 3) < (L v 5 + L v 6)) ↔ sem2983 v := by
  change ((v 28 + v 31) < (v 33 + v 34)) ↔ ((v 28 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge603 (v : Vars) : (S v 0 1 5 = S v 1 3 6) ↔ sem8133 v := by
  change ((v 1 + v 5 + v 11) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 1 + v 5 - v 9 + v 11 - v 12 - v 21) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 9 + v 11 - v 12 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge604 (v : Vars) : (S v 0 3 6 < S v 0 0 5) ↔ sem2988 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 + 2 * v 5 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge605 (v : Vars) : (S v 0 2 5 < S v 2 3 6) ↔ sem2989 v := by
  change ((v 2 + v 5 + v 16) < (v 14 + v 17 + v 21)) ↔ ((v 2 + v 5 - v 14 + v 16 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge606 (v : Vars) : (S v 0 3 5 < S v 3 3 6) ↔ sem2991 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 5 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge607 (v : Vars) : (S v 0 4 5 < S v 3 4 6) ↔ sem2993 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 4 + v 5 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge608 (v : Vars) : (S v 0 5 5 < S v 3 5 6) ↔ sem2995 v := by
  change ((v 5 + v 5 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 5 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge609 (v : Vars) : (S v 0 5 6 < S v 3 6 6) ↔ sem2997 v := by
  change ((v 5 + v 6 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 5 + v 6 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge610 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 6)) ↔ sem2999 v := by
  change ((v 28 + v 33) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge611 (v : Vars) : (S v 0 1 6 = S v 1 3 5) ↔ sem8135 v := by
  change ((v 1 + v 6 + v 12) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 1 + v 6 - v 9 - v 11 + v 12 - v 20) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 9 - v 11 + v 12 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge612 (v : Vars) : (S v 0 3 5 < S v 0 0 6) ↔ sem3004 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 5 + 2 * v 6 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge613 (v : Vars) : (S v 0 2 6 < S v 2 3 5) ↔ sem3005 v := by
  change ((v 2 + v 6 + v 17) < (v 14 + v 16 + v 20)) ↔ ((v 2 + v 6 - v 14 - v 16 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge614 (v : Vars) : (S v 0 3 6 < S v 3 3 5) ↔ sem3007 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 6 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge615 (v : Vars) : (S v 0 4 6 < S v 3 4 5) ↔ sem3009 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge616 (v : Vars) : (S v 0 5 6 < S v 3 5 5) ↔ sem3011 v := by
  change ((v 5 + v 6 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 5 + v 6 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge617 (v : Vars) : (S v 0 6 6 < S v 3 5 6) ↔ sem3013 v := by
  change ((v 6 + v 6 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 6 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge618 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 5)) ↔ sem3015 v := by
  change ((v 28 + v 34) < (v 31 + v 33)) ↔ ((v 28 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge619 (v : Vars) : (S v 0 0 6 < S v 0 3 5) ↔ sem3003 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 5 + v 20)) ↔ ((v 0 - v 3 - v 5 + 2 * v 6 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge620 (v : Vars) : (S v 2 3 5 < S v 0 2 6) ↔ sem3006 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge621 (v : Vars) : (S v 3 3 5 < S v 0 3 6) ↔ sem3008 v := by
  change ((v 18 + v 20 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge622 (v : Vars) : (S v 3 4 5 < S v 0 4 6) ↔ sem3010 v := by
  change ((v 19 + v 20 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge623 (v : Vars) : (S v 3 5 5 < S v 0 5 6) ↔ sem3012 v := by
  change ((v 20 + v 20 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge624 (v : Vars) : (S v 3 5 6 < S v 0 6 6) ↔ sem3014 v := by
  change ((v 20 + v 21 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge625 (v : Vars) : ((L v 3 + L v 5) < (L v 0 + L v 6)) ↔ sem3016 v := by
  change ((v 31 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge626 (v : Vars) : (S v 0 1 3 = S v 3 5 6) ↔ sem8138 v := by
  change ((v 1 + v 3 + v 9) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 1 + v 3 + v 9 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge627 (v : Vars) : (S v 0 5 6 < S v 0 0 1) ↔ sem2460 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge628 (v : Vars) : (S v 1 5 6 < S v 0 1 1) ↔ sem2462 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge629 (v : Vars) : (S v 2 5 6 < S v 0 1 2) ↔ sem2458 v := by
  change ((v 16 + v 17 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge630 (v : Vars) : (S v 0 1 4 < S v 4 5 6) ↔ sem2465 v := by
  change ((v 1 + v 4 + v 10) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge631 (v : Vars) : (S v 0 1 5 < S v 5 5 6) ↔ sem2467 v := by
  change ((v 1 + v 5 + v 11) < (v 25 + v 26 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge632 (v : Vars) : (S v 0 1 6 < S v 5 6 6) ↔ sem2469 v := by
  change ((v 1 + v 6 + v 12) < (v 26 + v 26 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge633 (v : Vars) : ((L v 0 + L v 1) < (L v 5 + L v 6)) ↔ sem2471 v := by
  change ((v 28 + v 29) < (v 33 + v 34)) ↔ ((v 28 + v 29 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge634 (v : Vars) : (S v 0 3 5 = S v 1 3 6) ↔ sem8140 v := by
  change ((v 3 + v 5 + v 20) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 3 + v 5 - v 9 - v 12 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 9 - v 12 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge635 (v : Vars) : (S v 0 1 6 < S v 0 0 5) ↔ sem2476 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + 2 * v 5 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge636 (v : Vars) : (S v 1 1 6 < S v 0 1 5) ↔ sem2478 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 + v 11 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge637 (v : Vars) : (S v 1 2 6 < S v 0 2 5) ↔ sem2474 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge638 (v : Vars) : (S v 0 4 5 < S v 1 4 6) ↔ sem2481 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 12 + v 24)) ↔ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge639 (v : Vars) : (S v 0 5 5 < S v 1 5 6) ↔ sem2483 v := by
  change ((v 5 + v 5 + v 25) < (v 11 + v 12 + v 26)) ↔ ((2 * v 5 - v 11 - v 12 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge640 (v : Vars) : (S v 0 5 6 < S v 1 6 6) ↔ sem2485 v := by
  change ((v 5 + v 6 + v 26) < (v 12 + v 12 + v 27)) ↔ ((v 5 + v 6 - 2 * v 12 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge641 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 6)) ↔ sem2487 v := by
  change ((v 28 + v 33) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge642 (v : Vars) : (S v 0 3 6 = S v 1 3 5) ↔ sem8142 v := by
  change ((v 3 + v 6 + v 21) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge643 (v : Vars) : (S v 0 1 5 < S v 0 0 6) ↔ sem2492 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 5 + 2 * v 6 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge644 (v : Vars) : (S v 1 1 5 < S v 0 1 6) ↔ sem2494 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge645 (v : Vars) : (S v 1 2 5 < S v 0 2 6) ↔ sem2490 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge646 (v : Vars) : (S v 0 4 6 < S v 1 4 5) ↔ sem2497 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 11 + v 23)) ↔ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge647 (v : Vars) : (S v 0 5 6 < S v 1 5 5) ↔ sem2499 v := by
  change ((v 5 + v 6 + v 26) < (v 11 + v 11 + v 25)) ↔ ((v 5 + v 6 - 2 * v 11 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge648 (v : Vars) : (S v 0 6 6 < S v 1 5 6) ↔ sem2501 v := by
  change ((v 6 + v 6 + v 27) < (v 11 + v 12 + v 26)) ↔ ((2 * v 6 - v 11 - v 12 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge649 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 5)) ↔ sem2503 v := by
  change ((v 28 + v 34) < (v 29 + v 33)) ↔ ((v 28 - v 29 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge650 (v : Vars) : (S v 0 0 6 < S v 0 1 5) ↔ sem2491 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 5 + v 11)) ↔ ((v 0 - v 1 - v 5 + 2 * v 6 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge651 (v : Vars) : (S v 0 1 6 < S v 1 1 5) ↔ sem2493 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 11 + v 11)) ↔ ((v 1 + v 6 - v 7 - 2 * v 11 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge652 (v : Vars) : (S v 0 2 6 < S v 1 2 5) ↔ sem2489 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 11 + v 16)) ↔ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge653 (v : Vars) : (S v 1 4 5 < S v 0 4 6) ↔ sem2498 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge654 (v : Vars) : (S v 1 5 5 < S v 0 5 6) ↔ sem2500 v := by
  change ((v 11 + v 11 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 11 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge655 (v : Vars) : (S v 1 5 6 < S v 0 6 6) ↔ sem2502 v := by
  change ((v 11 + v 12 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 11 - v 12 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge656 (v : Vars) : ((L v 1 + L v 5) < (L v 0 + L v 6)) ↔ sem2504 v := by
  change ((v 29 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge657 (v : Vars) : (S v 0 1 5 = S v 3 5 6) ↔ sem8145 v := by
  change ((v 1 + v 5 + v 11) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge658 (v : Vars) : (S v 3 4 6 < S v 0 1 4) ↔ sem2890 v := by
  change ((v 19 + v 21 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge659 (v : Vars) : (S v 0 3 5 = S v 1 5 6) ↔ sem8147 v := by
  change ((v 3 + v 5 + v 20) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 3 + v 5 - v 11 - v 12 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 11 - v 12 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge660 (v : Vars) : (S v 1 4 6 < S v 0 3 4) ↔ sem2906 v := by
  change ((v 10 + v 12 + v 24) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 10 - v 12 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge661 (v : Vars) : (S v 0 5 6 = S v 1 3 5) ↔ sem8149 v := by
  change ((v 5 + v 6 + v 26) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 5 + v 6 - v 9 - v 11 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 9 - v 11 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge662 (v : Vars) : (S v 0 4 6 < S v 1 3 4) ↔ sem2241 v := by
  change ((v 4 + v 6 + v 24) < (v 9 + v 10 + v 19)) ↔ ((v 4 + v 6 - v 9 - v 10 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge663 (v : Vars) : (S v 0 1 6 = S v 3 5 6) ↔ sem8152 v := by
  change ((v 1 + v 6 + v 12) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge664 (v : Vars) : (S v 3 4 5 < S v 0 1 4) ↔ sem2698 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge665 (v : Vars) : (S v 3 5 5 < S v 0 1 5) ↔ sem2708 v := by
  change ((v 20 + v 20 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge666 (v : Vars) : (S v 0 3 6 = S v 1 5 6) ↔ sem8154 v := by
  change ((v 3 + v 6 + v 21) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 3 + v 6 - v 11 - v 12 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 11 - v 12 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge667 (v : Vars) : (S v 1 4 5 < S v 0 3 4) ↔ sem2714 v := by
  change ((v 10 + v 11 + v 23) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 10 - v 11 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge668 (v : Vars) : (S v 1 5 5 < S v 0 3 5) ↔ sem2724 v := by
  change ((v 11 + v 11 + v 25) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 11 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge669 (v : Vars) : (S v 0 5 6 = S v 1 3 6) ↔ sem8156 v := by
  change ((v 5 + v 6 + v 26) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 5 + v 6 - v 9 - v 12 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 9 - v 12 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge670 (v : Vars) : (S v 0 4 5 < S v 1 3 4) ↔ sem2177 v := by
  change ((v 4 + v 5 + v 23) < (v 9 + v 10 + v 19)) ↔ ((v 4 + v 5 - v 9 - v 10 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge671 (v : Vars) : (S v 0 1 4 = S v 0 5 6) ↔ sem8160 v := by
  change ((v 1 + v 4 + v 10) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 4 - v 5 - v 6 + v 10 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge672 (v : Vars) : (S v 1 1 4 < S v 1 5 6) ↔ sem3019 v := by
  change ((v 7 + v 10 + v 10) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 10 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge673 (v : Vars) : (S v 1 2 4 < S v 2 5 6) ↔ sem3021 v := by
  change ((v 8 + v 10 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge674 (v : Vars) : (S v 1 3 4 < S v 3 5 6) ↔ sem3023 v := by
  change ((v 9 + v 10 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 9 + v 10 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge675 (v : Vars) : (S v 1 4 4 < S v 4 5 6) ↔ sem3025 v := by
  change ((v 10 + v 10 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 10 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge676 (v : Vars) : (S v 1 4 5 < S v 5 5 6) ↔ sem3027 v := by
  change ((v 10 + v 11 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 10 + v 11 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge677 (v : Vars) : (S v 1 4 6 < S v 5 6 6) ↔ sem3029 v := by
  change ((v 10 + v 12 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 10 + v 12 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge678 (v : Vars) : ((L v 1 + L v 4) < (L v 5 + L v 6)) ↔ sem3031 v := by
  change ((v 29 + v 32) < (v 33 + v 34)) ↔ ((v 29 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge679 (v : Vars) : (S v 0 1 5 = S v 0 4 6) ↔ sem8162 v := by
  change ((v 1 + v 5 + v 11) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 - v 4 + v 5 - v 6 + v 11 - v 24) < 0) ∧ ¬ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge680 (v : Vars) : (S v 1 1 5 < S v 1 4 6) ↔ sem3035 v := by
  change ((v 7 + v 11 + v 11) < (v 10 + v 12 + v 24)) ↔ ((v 7 - v 10 + 2 * v 11 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge681 (v : Vars) : (S v 1 2 5 < S v 2 4 6) ↔ sem3037 v := by
  change ((v 8 + v 11 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge682 (v : Vars) : (S v 1 3 5 < S v 3 4 6) ↔ sem3039 v := by
  change ((v 9 + v 11 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 9 + v 11 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge683 (v : Vars) : (S v 1 4 5 < S v 4 4 6) ↔ sem3041 v := by
  change ((v 10 + v 11 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 10 + v 11 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge684 (v : Vars) : (S v 1 5 5 < S v 4 5 6) ↔ sem3043 v := by
  change ((v 11 + v 11 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 11 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge685 (v : Vars) : (S v 1 5 6 < S v 4 6 6) ↔ sem3045 v := by
  change ((v 11 + v 12 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 11 + v 12 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge686 (v : Vars) : ((L v 1 + L v 5) < (L v 4 + L v 6)) ↔ sem3047 v := by
  change ((v 29 + v 33) < (v 32 + v 34)) ↔ ((v 29 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge687 (v : Vars) : (S v 0 1 6 = S v 0 4 5) ↔ sem8164 v := by
  change ((v 1 + v 6 + v 12) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge688 (v : Vars) : (S v 1 1 6 < S v 1 4 5) ↔ sem3051 v := by
  change ((v 7 + v 12 + v 12) < (v 10 + v 11 + v 23)) ↔ ((v 7 - v 10 - v 11 + 2 * v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge689 (v : Vars) : (S v 1 2 6 < S v 2 4 5) ↔ sem3053 v := by
  change ((v 8 + v 12 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge690 (v : Vars) : (S v 1 3 6 < S v 3 4 5) ↔ sem3055 v := by
  change ((v 9 + v 12 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge691 (v : Vars) : (S v 1 4 6 < S v 4 4 5) ↔ sem3057 v := by
  change ((v 10 + v 12 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 10 + v 12 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge692 (v : Vars) : (S v 1 5 6 < S v 4 5 5) ↔ sem3059 v := by
  change ((v 11 + v 12 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 11 + v 12 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge693 (v : Vars) : (S v 1 6 6 < S v 4 5 6) ↔ sem3061 v := by
  change ((v 12 + v 12 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 12 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge694 (v : Vars) : ((L v 1 + L v 6) < (L v 4 + L v 5)) ↔ sem3063 v := by
  change ((v 29 + v 34) < (v 32 + v 33)) ↔ ((v 29 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge695 (v : Vars) : (S v 1 4 5 < S v 1 1 6) ↔ sem3052 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 10 - v 11 + 2 * v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge696 (v : Vars) : (S v 2 4 5 < S v 1 2 6) ↔ sem3054 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge697 (v : Vars) : (S v 3 4 5 < S v 1 3 6) ↔ sem3056 v := by
  change ((v 19 + v 20 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge698 (v : Vars) : (S v 4 4 5 < S v 1 4 6) ↔ sem3058 v := by
  change ((v 22 + v 23 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge699 (v : Vars) : (S v 4 5 5 < S v 1 5 6) ↔ sem3060 v := by
  change ((v 23 + v 23 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge700 (v : Vars) : (S v 4 5 6 < S v 1 6 6) ↔ sem3062 v := by
  change ((v 23 + v 24 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge701 (v : Vars) : ((L v 4 + L v 5) < (L v 1 + L v 6)) ↔ sem3064 v := by
  change ((v 32 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge702 (v : Vars) : (S v 0 1 4 = S v 1 5 6) ↔ sem8167 v := by
  change ((v 1 + v 4 + v 10) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge703 (v : Vars) : (S v 0 5 6 < S v 0 0 4) ↔ sem3068 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 + 2 * v 4 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge704 (v : Vars) : (S v 0 2 4 < S v 2 5 6) ↔ sem3069 v := by
  change ((v 2 + v 4 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge705 (v : Vars) : (S v 0 3 4 < S v 3 5 6) ↔ sem3071 v := by
  change ((v 3 + v 4 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge706 (v : Vars) : (S v 0 4 4 < S v 4 5 6) ↔ sem3073 v := by
  change ((v 4 + v 4 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 4 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge707 (v : Vars) : (S v 0 4 5 < S v 5 5 6) ↔ sem3075 v := by
  change ((v 4 + v 5 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 4 + v 5 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge708 (v : Vars) : (S v 0 4 6 < S v 5 6 6) ↔ sem3077 v := by
  change ((v 4 + v 6 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 4 + v 6 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge709 (v : Vars) : ((L v 0 + L v 4) < (L v 5 + L v 6)) ↔ sem3079 v := by
  change ((v 28 + v 32) < (v 33 + v 34)) ↔ ((v 28 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge710 (v : Vars) : (S v 0 1 5 = S v 1 4 6) ↔ sem8169 v := by
  change ((v 1 + v 5 + v 11) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 5 - v 10 + v 11 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 10 + v 11 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge711 (v : Vars) : (S v 0 4 6 < S v 0 0 5) ↔ sem3084 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 4 + 2 * v 5 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge712 (v : Vars) : (S v 0 2 5 < S v 2 4 6) ↔ sem3085 v := by
  change ((v 2 + v 5 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 5 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge713 (v : Vars) : (S v 0 3 5 < S v 3 4 6) ↔ sem3087 v := by
  change ((v 3 + v 5 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 3 + v 5 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge714 (v : Vars) : (S v 0 4 5 < S v 4 4 6) ↔ sem3089 v := by
  change ((v 4 + v 5 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 4 + v 5 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge715 (v : Vars) : (S v 0 5 5 < S v 4 5 6) ↔ sem3091 v := by
  change ((v 5 + v 5 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 5 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge716 (v : Vars) : (S v 0 5 6 < S v 4 6 6) ↔ sem3093 v := by
  change ((v 5 + v 6 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 5 + v 6 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge717 (v : Vars) : ((L v 0 + L v 5) < (L v 4 + L v 6)) ↔ sem3095 v := by
  change ((v 28 + v 33) < (v 32 + v 34)) ↔ ((v 28 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge718 (v : Vars) : (S v 0 1 6 = S v 1 4 5) ↔ sem8171 v := by
  change ((v 1 + v 6 + v 12) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 6 - v 10 - v 11 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge719 (v : Vars) : (S v 0 4 5 < S v 0 0 6) ↔ sem3100 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 4 - v 5 + 2 * v 6 - v 23))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
