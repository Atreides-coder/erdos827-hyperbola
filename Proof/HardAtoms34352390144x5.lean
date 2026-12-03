module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge600 (v : Vars) : (S v 1 1 4 < S v 1 3 5) ↔ sem2811 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 11 + v 20)) ↔ ((v 7 - v 9 + 2 * v 10 - v 11 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge601 (v : Vars) : (S v 1 2 4 < S v 2 3 5) ↔ sem2813 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge602 (v : Vars) : (S v 1 3 4 < S v 3 3 5) ↔ sem2815 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge603 (v : Vars) : (S v 1 4 4 < S v 3 4 5) ↔ sem2817 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 10 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge604 (v : Vars) : (S v 1 4 5 < S v 3 5 5) ↔ sem2819 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 10 + v 11 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge605 (v : Vars) : (S v 1 4 6 < S v 3 5 6) ↔ sem2821 v := by
  change ((v 10 + v 12 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 12 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge606 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 5)) ↔ sem2823 v := by
  change ((v 29 + v 32) < (v 31 + v 33)) ↔ ((v 29 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge607 (v : Vars) : (S v 0 1 5 = S v 0 3 4) ↔ sem8106 v := by
  change ((v 1 + v 5 + v 11) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 5 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge608 (v : Vars) : (S v 1 1 5 < S v 1 3 4) ↔ sem2827 v := by
  change ((v 7 + v 11 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge609 (v : Vars) : (S v 1 2 5 < S v 2 3 4) ↔ sem2829 v := by
  change ((v 8 + v 11 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 11 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge610 (v : Vars) : (S v 1 3 5 < S v 3 3 4) ↔ sem2831 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 11 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge611 (v : Vars) : (S v 1 4 5 < S v 3 4 4) ↔ sem2833 v := by
  change ((v 10 + v 11 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 11 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge612 (v : Vars) : (S v 1 5 5 < S v 3 4 5) ↔ sem2835 v := by
  change ((v 11 + v 11 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 11 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge613 (v : Vars) : (S v 1 5 6 < S v 3 4 6) ↔ sem2837 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge614 (v : Vars) : ((L v 1 + L v 5) < (L v 3 + L v 4)) ↔ sem2839 v := by
  change ((v 29 + v 33) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge615 (v : Vars) : (S v 1 3 4 < S v 1 1 5) ↔ sem2828 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge616 (v : Vars) : (S v 2 3 4 < S v 1 2 5) ↔ sem2830 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge617 (v : Vars) : (S v 3 3 4 < S v 1 3 5) ↔ sem2832 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge618 (v : Vars) : (S v 3 4 4 < S v 1 4 5) ↔ sem2834 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge619 (v : Vars) : (S v 3 4 5 < S v 1 5 5) ↔ sem2836 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge620 (v : Vars) : (S v 3 4 6 < S v 1 5 6) ↔ sem2838 v := by
  change ((v 19 + v 21 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge621 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 5)) ↔ sem2840 v := by
  change ((v 31 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge622 (v : Vars) : (S v 0 1 3 = S v 1 4 5) ↔ sem8109 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 11 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge623 (v : Vars) : (S v 0 4 5 < S v 0 0 3) ↔ sem2844 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge624 (v : Vars) : (S v 0 2 3 < S v 2 4 5) ↔ sem2845 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge625 (v : Vars) : (S v 0 3 3 < S v 3 4 5) ↔ sem2847 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 3 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge626 (v : Vars) : (S v 0 3 4 < S v 4 4 5) ↔ sem2849 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge627 (v : Vars) : (S v 0 3 5 < S v 4 5 5) ↔ sem2851 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 3 + v 5 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge628 (v : Vars) : (S v 0 3 6 < S v 4 5 6) ↔ sem2853 v := by
  change ((v 3 + v 6 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 6 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge629 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 5)) ↔ sem2855 v := by
  change ((v 28 + v 31) < (v 32 + v 33)) ↔ ((v 28 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge630 (v : Vars) : (S v 0 1 4 = S v 1 3 5) ↔ sem8111 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 11 - v 20) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge631 (v : Vars) : (S v 0 3 5 < S v 0 0 4) ↔ sem2860 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge632 (v : Vars) : (S v 0 2 4 < S v 2 3 5) ↔ sem2861 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge633 (v : Vars) : (S v 0 3 4 < S v 3 3 5) ↔ sem2863 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge634 (v : Vars) : (S v 0 4 4 < S v 3 4 5) ↔ sem2865 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 4 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge635 (v : Vars) : (S v 0 4 5 < S v 3 5 5) ↔ sem2867 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 4 + v 5 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge636 (v : Vars) : (S v 0 4 6 < S v 3 5 6) ↔ sem2869 v := by
  change ((v 4 + v 6 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 6 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge637 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 5)) ↔ sem2871 v := by
  change ((v 28 + v 32) < (v 31 + v 33)) ↔ ((v 28 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge638 (v : Vars) : (S v 0 1 5 = S v 1 3 4) ↔ sem8113 v := by
  change ((v 1 + v 5 + v 11) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge639 (v : Vars) : (S v 0 3 4 < S v 0 0 5) ↔ sem2876 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 5 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge640 (v : Vars) : (S v 0 2 5 < S v 2 3 4) ↔ sem2877 v := by
  change ((v 2 + v 5 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge641 (v : Vars) : (S v 0 3 5 < S v 3 3 4) ↔ sem2879 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 5 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge642 (v : Vars) : (S v 0 4 5 < S v 3 4 4) ↔ sem2881 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 5 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge643 (v : Vars) : (S v 0 5 5 < S v 3 4 5) ↔ sem2883 v := by
  change ((v 5 + v 5 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 5 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge644 (v : Vars) : (S v 0 5 6 < S v 3 4 6) ↔ sem2885 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge645 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 4)) ↔ sem2887 v := by
  change ((v 28 + v 33) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge646 (v : Vars) : (S v 0 0 5 < S v 0 3 4) ↔ sem2875 v := by
  change ((v 0 + v 5 + v 5) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 5 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge647 (v : Vars) : (S v 2 3 4 < S v 0 2 5) ↔ sem2878 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge648 (v : Vars) : (S v 3 3 4 < S v 0 3 5) ↔ sem2880 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge649 (v : Vars) : (S v 3 4 4 < S v 0 4 5) ↔ sem2882 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge650 (v : Vars) : (S v 3 4 5 < S v 0 5 5) ↔ sem2884 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge651 (v : Vars) : (S v 3 4 6 < S v 0 5 6) ↔ sem2886 v := by
  change ((v 19 + v 21 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge652 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 5)) ↔ sem2888 v := by
  change ((v 31 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge653 (v : Vars) : (S v 0 1 3 = S v 3 4 5) ↔ sem8116 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge654 (v : Vars) : (S v 2 4 5 < S v 0 1 2) ↔ sem2362 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge655 (v : Vars) : (S v 0 3 4 = S v 1 3 5) ↔ sem8118 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 3 + v 4 - v 9 - v 11 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge656 (v : Vars) : (S v 1 2 5 < S v 0 2 4) ↔ sem2378 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 11 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge657 (v : Vars) : (S v 0 3 5 = S v 1 3 4) ↔ sem8120 v := by
  change ((v 3 + v 5 + v 20) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge658 (v : Vars) : (S v 1 2 4 < S v 0 2 5) ↔ sem2394 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge659 (v : Vars) : (S v 0 2 5 < S v 1 2 4) ↔ sem2393 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge660 (v : Vars) : (S v 0 1 4 = S v 3 4 5) ↔ sem8123 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge661 (v : Vars) : (S v 0 3 5 < S v 0 0 1) ↔ sem2892 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge662 (v : Vars) : (S v 1 3 5 < S v 0 1 1) ↔ sem2894 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge663 (v : Vars) : (S v 2 3 5 < S v 0 1 2) ↔ sem2896 v := by
  change ((v 14 + v 16 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge664 (v : Vars) : (S v 3 3 5 < S v 0 1 3) ↔ sem2898 v := by
  change ((v 18 + v 20 + v 20) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge665 (v : Vars) : (S v 0 1 5 < S v 3 5 5) ↔ sem2899 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 20 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge666 (v : Vars) : (S v 0 1 6 < S v 3 5 6) ↔ sem2901 v := by
  change ((v 1 + v 6 + v 12) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge667 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 5)) ↔ sem2903 v := by
  change ((v 28 + v 29) < (v 31 + v 33)) ↔ ((v 28 + v 29 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge668 (v : Vars) : (S v 0 3 4 = S v 1 4 5) ↔ sem8125 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 4 - v 10 - v 11 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 11 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge669 (v : Vars) : (S v 0 1 5 < S v 0 0 3) ↔ sem2908 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge670 (v : Vars) : (S v 1 1 5 < S v 0 1 3) ↔ sem2910 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge671 (v : Vars) : (S v 1 2 5 < S v 0 2 3) ↔ sem2912 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 11 + v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge672 (v : Vars) : (S v 1 3 5 < S v 0 3 3) ↔ sem2914 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 11 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge673 (v : Vars) : (S v 0 3 5 < S v 1 5 5) ↔ sem2915 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 11 + v 25)) ↔ ((v 3 + v 5 - 2 * v 11 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge674 (v : Vars) : (S v 0 3 6 < S v 1 5 6) ↔ sem2917 v := by
  change ((v 3 + v 6 + v 21) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 6 - v 11 - v 12 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge675 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 5)) ↔ sem2919 v := by
  change ((v 28 + v 31) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge676 (v : Vars) : (S v 0 4 5 = S v 1 3 4) ↔ sem8127 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 5 - v 9 - v 10 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 10 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge677 (v : Vars) : (S v 0 1 3 < S v 0 0 5) ↔ sem2172 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 5 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge678 (v : Vars) : (S v 1 1 3 < S v 0 1 5) ↔ sem2174 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 9 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge679 (v : Vars) : (S v 1 2 3 < S v 0 2 5) ↔ sem2170 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 9 - v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge680 (v : Vars) : (S v 0 5 5 < S v 1 3 5) ↔ sem2179 v := by
  change ((v 5 + v 5 + v 25) < (v 9 + v 11 + v 20)) ↔ ((2 * v 5 - v 9 - v 11 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge681 (v : Vars) : (S v 0 5 6 < S v 1 3 6) ↔ sem2181 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 12 + v 21)) ↔ ((v 5 + v 6 - v 9 - v 12 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge682 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 3)) ↔ sem2183 v := by
  change ((v 28 + v 33) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge683 (v : Vars) : (S v 0 2 5 < S v 1 2 3) ↔ sem2169 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 5 - v 8 - v 9 - v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge684 (v : Vars) : (S v 0 3 5 < S v 1 3 3) ↔ sem2175 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 5 - 2 * v 9 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge685 (v : Vars) : (S v 0 1 5 = S v 3 4 5) ↔ sem8130 v := by
  change ((v 1 + v 5 + v 11) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 5 + v 11 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge686 (v : Vars) : (S v 0 3 4 < S v 0 0 1) ↔ sem2924 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge687 (v : Vars) : (S v 1 3 4 < S v 0 1 1) ↔ sem2926 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge688 (v : Vars) : (S v 2 3 4 < S v 0 1 2) ↔ sem2928 v := by
  change ((v 14 + v 15 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge689 (v : Vars) : (S v 3 3 4 < S v 0 1 3) ↔ sem2930 v := by
  change ((v 18 + v 19 + v 19) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge690 (v : Vars) : (S v 3 4 4 < S v 0 1 4) ↔ sem2932 v := by
  change ((v 19 + v 19 + v 22) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge691 (v : Vars) : (S v 0 1 6 < S v 3 4 6) ↔ sem2933 v := by
  change ((v 1 + v 6 + v 12) < (v 19 + v 21 + v 24)) ↔ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge692 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 4)) ↔ sem2935 v := by
  change ((v 28 + v 29) < (v 31 + v 32)) ↔ ((v 28 + v 29 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge693 (v : Vars) : (S v 0 3 5 = S v 1 4 5) ↔ sem8132 v := by
  change ((v 3 + v 5 + v 20) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 5 - v 10 - v 11 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge694 (v : Vars) : (S v 0 1 4 < S v 0 0 3) ↔ sem2940 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge695 (v : Vars) : (S v 1 1 4 < S v 0 1 3) ↔ sem2942 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge696 (v : Vars) : (S v 1 2 4 < S v 0 2 3) ↔ sem2944 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 10 + v 14 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge697 (v : Vars) : (S v 1 3 4 < S v 0 3 3) ↔ sem2946 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 10 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge698 (v : Vars) : (S v 1 4 4 < S v 0 3 4) ↔ sem2948 v := by
  change ((v 10 + v 10 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 10 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge699 (v : Vars) : (S v 0 3 6 < S v 1 4 6) ↔ sem2949 v := by
  change ((v 3 + v 6 + v 21) < (v 10 + v 12 + v 24)) ↔ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge700 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 4)) ↔ sem2951 v := by
  change ((v 28 + v 31) < (v 29 + v 32)) ↔ ((v 28 - v 29 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge701 (v : Vars) : (S v 0 4 5 = S v 1 3 5) ↔ sem8134 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge702 (v : Vars) : (S v 0 1 3 < S v 0 0 4) ↔ sem2092 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 4 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge703 (v : Vars) : (S v 1 1 3 < S v 0 1 4) ↔ sem2094 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 - 2 * v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge704 (v : Vars) : (S v 1 2 3 < S v 0 2 4) ↔ sem2090 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 9 - v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge705 (v : Vars) : (S v 0 4 6 < S v 1 3 6) ↔ sem2101 v := by
  change ((v 4 + v 6 + v 24) < (v 9 + v 12 + v 21)) ↔ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge706 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 3)) ↔ sem2103 v := by
  change ((v 28 + v 32) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge707 (v : Vars) : (S v 0 2 4 < S v 1 2 3) ↔ sem2089 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 4 - v 8 - v 9 - v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge708 (v : Vars) : (S v 0 3 4 < S v 1 3 3) ↔ sem2095 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 4 - 2 * v 9 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge709 (v : Vars) : (S v 0 4 4 < S v 1 3 4) ↔ sem2097 v := by
  change ((v 4 + v 4 + v 22) < (v 9 + v 10 + v 19)) ↔ ((2 * v 4 - v 9 - v 10 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge710 (v : Vars) : (S v 0 1 3 = S v 0 4 6) ↔ sem8138 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 + v 3 - v 4 - v 6 + v 9 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 6 + v 9 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge711 (v : Vars) : (S v 1 1 3 < S v 1 4 6) ↔ sem2955 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 12 + v 24)) ↔ ((v 7 + 2 * v 9 - v 10 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge712 (v : Vars) : (S v 1 2 3 < S v 2 4 6) ↔ sem2957 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge713 (v : Vars) : (S v 1 3 3 < S v 3 4 6) ↔ sem2959 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 9 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge714 (v : Vars) : (S v 1 3 4 < S v 4 4 6) ↔ sem2961 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge715 (v : Vars) : (S v 1 3 5 < S v 4 5 6) ↔ sem2963 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 11 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge716 (v : Vars) : (S v 1 3 6 < S v 4 6 6) ↔ sem2965 v := by
  change ((v 9 + v 12 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 9 + v 12 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge717 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 6)) ↔ sem2967 v := by
  change ((v 29 + v 31) < (v 32 + v 34)) ↔ ((v 29 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge718 (v : Vars) : (S v 0 1 4 = S v 0 3 6) ↔ sem8140 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 1 - v 3 + v 4 - v 6 + v 10 - v 21) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 6 + v 10 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge719 (v : Vars) : (S v 1 1 4 < S v 1 3 6) ↔ sem2971 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 12 + v 21)) ↔ ((v 7 - v 9 + 2 * v 10 - v 12 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
