module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge720 (v : Vars) : (S v 0 2 6 < S v 2 4 5) ↔ sem3101 v := by
  change ((v 2 + v 6 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge721 (v : Vars) : (S v 0 3 6 < S v 3 4 5) ↔ sem3103 v := by
  change ((v 3 + v 6 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge722 (v : Vars) : (S v 0 4 6 < S v 4 4 5) ↔ sem3105 v := by
  change ((v 4 + v 6 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 4 + v 6 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge723 (v : Vars) : (S v 0 5 6 < S v 4 5 5) ↔ sem3107 v := by
  change ((v 5 + v 6 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 5 + v 6 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge724 (v : Vars) : (S v 0 6 6 < S v 4 5 6) ↔ sem3109 v := by
  change ((v 6 + v 6 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 6 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge725 (v : Vars) : ((L v 0 + L v 6) < (L v 4 + L v 5)) ↔ sem3111 v := by
  change ((v 28 + v 34) < (v 32 + v 33)) ↔ ((v 28 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge726 (v : Vars) : (S v 0 0 6 < S v 0 4 5) ↔ sem3099 v := by
  change ((v 0 + v 6 + v 6) < (v 4 + v 5 + v 23)) ↔ ((v 0 - v 4 - v 5 + 2 * v 6 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge727 (v : Vars) : (S v 2 4 5 < S v 0 2 6) ↔ sem3102 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge728 (v : Vars) : (S v 3 4 5 < S v 0 3 6) ↔ sem3104 v := by
  change ((v 19 + v 20 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge729 (v : Vars) : (S v 4 4 5 < S v 0 4 6) ↔ sem3106 v := by
  change ((v 22 + v 23 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge730 (v : Vars) : (S v 4 5 5 < S v 0 5 6) ↔ sem3108 v := by
  change ((v 23 + v 23 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge731 (v : Vars) : (S v 4 5 6 < S v 0 6 6) ↔ sem3110 v := by
  change ((v 23 + v 24 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge732 (v : Vars) : ((L v 4 + L v 5) < (L v 0 + L v 6)) ↔ sem3112 v := by
  change ((v 32 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge733 (v : Vars) : (S v 0 1 4 = S v 4 5 6) ↔ sem8174 v := by
  change ((v 1 + v 4 + v 10) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge734 (v : Vars) : (S v 3 5 6 < S v 0 1 3) ↔ sem2464 v := by
  change ((v 20 + v 21 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge735 (v : Vars) : (S v 0 4 5 = S v 1 4 6) ↔ sem8176 v := by
  change ((v 4 + v 5 + v 23) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 10 - v 12 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge736 (v : Vars) : (S v 1 3 6 < S v 0 3 5) ↔ sem2480 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 12 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge737 (v : Vars) : (S v 0 4 6 = S v 1 4 5) ↔ sem8178 v := by
  change ((v 4 + v 6 + v 24) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge738 (v : Vars) : (S v 1 3 5 < S v 0 3 6) ↔ sem2496 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge739 (v : Vars) : (S v 0 3 6 < S v 1 3 5) ↔ sem2495 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge740 (v : Vars) : (S v 0 1 5 = S v 4 5 6) ↔ sem8181 v := by
  change ((v 1 + v 5 + v 11) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge741 (v : Vars) : (S v 3 4 6 < S v 0 1 3) ↔ sem2858 v := by
  change ((v 19 + v 21 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge742 (v : Vars) : (S v 4 4 6 < S v 0 1 4) ↔ sem2866 v := by
  change ((v 22 + v 24 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge743 (v : Vars) : (S v 0 4 5 = S v 1 5 6) ↔ sem8183 v := by
  change ((v 4 + v 5 + v 23) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 11 - v 12 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge744 (v : Vars) : (S v 1 3 6 < S v 0 3 4) ↔ sem2874 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge745 (v : Vars) : (S v 1 4 6 < S v 0 4 4) ↔ sem2882 v := by
  change ((v 10 + v 12 + v 24) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 12 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge746 (v : Vars) : (S v 0 5 6 = S v 1 4 5) ↔ sem8185 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge747 (v : Vars) : (S v 0 3 6 < S v 1 3 4) ↔ sem2351 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge748 (v : Vars) : (S v 0 1 6 = S v 4 5 6) ↔ sem8188 v := by
  change ((v 1 + v 6 + v 12) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge749 (v : Vars) : (S v 3 4 5 < S v 0 1 3) ↔ sem2666 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge750 (v : Vars) : (S v 4 4 5 < S v 0 1 4) ↔ sem2674 v := by
  change ((v 22 + v 23 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge751 (v : Vars) : (S v 4 5 5 < S v 0 1 5) ↔ sem2676 v := by
  change ((v 23 + v 23 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge752 (v : Vars) : (S v 0 4 6 = S v 1 5 6) ↔ sem8190 v := by
  change ((v 4 + v 6 + v 24) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 11 - v 12 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge753 (v : Vars) : (S v 1 3 5 < S v 0 3 4) ↔ sem2682 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge754 (v : Vars) : (S v 1 4 5 < S v 0 4 4) ↔ sem2690 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 11 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge755 (v : Vars) : (S v 1 5 5 < S v 0 4 5) ↔ sem2692 v := by
  change ((v 11 + v 11 + v 25) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 11 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge756 (v : Vars) : (S v 0 5 6 = S v 1 4 6) ↔ sem8192 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge757 (v : Vars) : (S v 0 3 5 < S v 1 3 4) ↔ sem2303 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge758 (v : Vars) : (S v 0 2 3 = S v 0 4 5) ↔ sem8196 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 + v 3 - v 4 - v 5 + v 14 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 5 + v 14 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge759 (v : Vars) : (S v 1 2 3 < S v 1 4 5) ↔ sem3115 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 11 + v 23)) ↔ ((v 8 + v 9 - v 10 - v 11 + v 14 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge760 (v : Vars) : (S v 2 2 3 < S v 2 4 5) ↔ sem3117 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 13 + 2 * v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge761 (v : Vars) : (S v 2 3 3 < S v 3 4 5) ↔ sem3119 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 14 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge762 (v : Vars) : (S v 2 3 4 < S v 4 4 5) ↔ sem3121 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge763 (v : Vars) : (S v 2 3 5 < S v 4 5 5) ↔ sem3123 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 14 + v 16 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge764 (v : Vars) : (S v 2 3 6 < S v 4 5 6) ↔ sem3125 v := by
  change ((v 14 + v 17 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 17 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge765 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 5)) ↔ sem3127 v := by
  change ((v 30 + v 31) < (v 32 + v 33)) ↔ ((v 30 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge766 (v : Vars) : (S v 0 2 4 = S v 0 3 5) ↔ sem8198 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 + v 4 - v 5 + v 15 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 5 + v 15 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge767 (v : Vars) : (S v 1 2 4 < S v 1 3 5) ↔ sem3131 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 + v 10 - v 11 + v 15 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge768 (v : Vars) : (S v 2 2 4 < S v 2 3 5) ↔ sem3133 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 + 2 * v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge769 (v : Vars) : (S v 2 3 4 < S v 3 3 5) ↔ sem3135 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge770 (v : Vars) : (S v 2 4 4 < S v 3 4 5) ↔ sem3137 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 15 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge771 (v : Vars) : (S v 2 4 5 < S v 3 5 5) ↔ sem3139 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 15 + v 16 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge772 (v : Vars) : (S v 2 4 6 < S v 3 5 6) ↔ sem3141 v := by
  change ((v 15 + v 17 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 17 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge773 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 5)) ↔ sem3143 v := by
  change ((v 30 + v 32) < (v 31 + v 33)) ↔ ((v 30 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge774 (v : Vars) : (S v 0 2 5 = S v 0 3 4) ↔ sem8200 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 5 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge775 (v : Vars) : (S v 1 2 5 < S v 1 3 4) ↔ sem3147 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 11 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge776 (v : Vars) : (S v 2 2 5 < S v 2 3 4) ↔ sem3149 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge777 (v : Vars) : (S v 2 3 5 < S v 3 3 4) ↔ sem3151 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 16 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge778 (v : Vars) : (S v 2 4 5 < S v 3 4 4) ↔ sem3153 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 16 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge779 (v : Vars) : (S v 2 5 5 < S v 3 4 5) ↔ sem3155 v := by
  change ((v 16 + v 16 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 16 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge780 (v : Vars) : (S v 2 5 6 < S v 3 4 6) ↔ sem3157 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge781 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 4)) ↔ sem3159 v := by
  change ((v 30 + v 33) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge782 (v : Vars) : (S v 1 3 4 < S v 1 2 5) ↔ sem3148 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 9 - v 10 + v 11 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge783 (v : Vars) : (S v 2 3 4 < S v 2 2 5) ↔ sem3150 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 16 + v 16)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge784 (v : Vars) : (S v 3 3 4 < S v 2 3 5) ↔ sem3152 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 16 + v 20)) ↔ (0 < (v 14 + v 16 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge785 (v : Vars) : (S v 3 4 4 < S v 2 4 5) ↔ sem3154 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 16 + v 23)) ↔ (0 < (v 15 + v 16 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge786 (v : Vars) : (S v 3 4 5 < S v 2 5 5) ↔ sem3156 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 16 + v 25)) ↔ (0 < (2 * v 16 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge787 (v : Vars) : (S v 3 4 6 < S v 2 5 6) ↔ sem3158 v := by
  change ((v 19 + v 21 + v 24) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge788 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 5)) ↔ sem3160 v := by
  change ((v 31 + v 32) < (v 30 + v 33)) ↔ (0 < (v 30 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge789 (v : Vars) : (S v 0 2 3 = S v 2 4 5) ↔ sem8203 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge790 (v : Vars) : (S v 1 4 5 < S v 0 1 3) ↔ sem2618 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge791 (v : Vars) : (S v 0 2 4 = S v 2 3 5) ↔ sem8205 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 16 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge792 (v : Vars) : (S v 1 3 5 < S v 0 1 4) ↔ sem2634 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge793 (v : Vars) : (S v 0 2 5 = S v 2 3 4) ↔ sem8207 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge794 (v : Vars) : (S v 1 3 4 < S v 0 1 5) ↔ sem2650 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge795 (v : Vars) : (S v 0 1 5 < S v 1 3 4) ↔ sem2649 v := by
  change ((v 1 + v 5 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge796 (v : Vars) : (S v 0 2 3 = S v 3 4 5) ↔ sem8210 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge797 (v : Vars) : (S v 0 4 5 < S v 0 0 2) ↔ sem3164 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge798 (v : Vars) : (S v 1 4 5 < S v 0 1 2) ↔ sem3166 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge799 (v : Vars) : (S v 2 4 5 < S v 0 2 2) ↔ sem3168 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge800 (v : Vars) : (S v 0 2 4 < S v 4 4 5) ↔ sem3169 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 23 + v 23)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge801 (v : Vars) : (S v 0 2 5 < S v 4 5 5) ↔ sem3171 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 23 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge802 (v : Vars) : (S v 0 2 6 < S v 4 5 6) ↔ sem3173 v := by
  change ((v 2 + v 6 + v 17) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge803 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 5)) ↔ sem3175 v := by
  change ((v 28 + v 30) < (v 32 + v 33)) ↔ ((v 28 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge804 (v : Vars) : (S v 0 3 4 = S v 2 3 5) ↔ sem8212 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 4 - v 14 - v 16 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 16 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge805 (v : Vars) : (S v 0 2 5 < S v 0 0 4) ↔ sem3180 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge806 (v : Vars) : (S v 1 2 5 < S v 0 1 4) ↔ sem3182 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge807 (v : Vars) : (S v 2 2 5 < S v 0 2 4) ↔ sem3184 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge808 (v : Vars) : (S v 0 4 4 < S v 2 4 5) ↔ sem3185 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 16 + v 23)) ↔ ((2 * v 4 - v 15 - v 16 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge809 (v : Vars) : (S v 0 4 5 < S v 2 5 5) ↔ sem3187 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 16 + v 25)) ↔ ((v 4 + v 5 - 2 * v 16 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge810 (v : Vars) : (S v 0 4 6 < S v 2 5 6) ↔ sem3189 v := by
  change ((v 4 + v 6 + v 24) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 6 - v 16 - v 17 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge811 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 5)) ↔ sem3191 v := by
  change ((v 28 + v 32) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge812 (v : Vars) : (S v 0 3 5 = S v 2 3 4) ↔ sem8214 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge813 (v : Vars) : (S v 0 2 4 < S v 0 0 5) ↔ sem2284 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 5 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge814 (v : Vars) : (S v 1 2 4 < S v 0 1 5) ↔ sem2282 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge815 (v : Vars) : (S v 0 4 5 < S v 2 4 4) ↔ sem2289 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 5 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge816 (v : Vars) : (S v 0 5 5 < S v 2 4 5) ↔ sem2291 v := by
  change ((v 5 + v 5 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 5 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge817 (v : Vars) : (S v 0 5 6 < S v 2 4 6) ↔ sem2293 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 17 + v 24)) ↔ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge818 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 4)) ↔ sem2295 v := by
  change ((v 28 + v 33) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge819 (v : Vars) : (S v 0 1 5 < S v 1 2 4) ↔ sem2281 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge820 (v : Vars) : (S v 0 2 5 < S v 2 2 4) ↔ sem2285 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 5 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge821 (v : Vars) : (S v 0 2 4 = S v 3 4 5) ↔ sem8217 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge822 (v : Vars) : (S v 0 3 5 < S v 0 0 2) ↔ sem3196 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge823 (v : Vars) : (S v 1 3 5 < S v 0 1 2) ↔ sem3198 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge824 (v : Vars) : (S v 2 3 5 < S v 0 2 2) ↔ sem3200 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge825 (v : Vars) : (S v 3 3 5 < S v 0 2 3) ↔ sem3202 v := by
  change ((v 18 + v 20 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge826 (v : Vars) : (S v 0 2 5 < S v 3 5 5) ↔ sem3203 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 20 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge827 (v : Vars) : (S v 0 2 6 < S v 3 5 6) ↔ sem3205 v := by
  change ((v 2 + v 6 + v 17) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge828 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 5)) ↔ sem3207 v := by
  change ((v 28 + v 30) < (v 31 + v 33)) ↔ ((v 28 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge829 (v : Vars) : (S v 0 3 4 = S v 2 4 5) ↔ sem8219 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 4 - v 15 - v 16 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge830 (v : Vars) : (S v 0 2 5 < S v 0 0 3) ↔ sem3212 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge831 (v : Vars) : (S v 1 2 5 < S v 0 1 3) ↔ sem3214 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge832 (v : Vars) : (S v 2 2 5 < S v 0 2 3) ↔ sem3216 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge833 (v : Vars) : (S v 2 3 5 < S v 0 3 3) ↔ sem3218 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge834 (v : Vars) : (S v 0 3 5 < S v 2 5 5) ↔ sem3219 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 16 + v 25)) ↔ ((v 3 + v 5 - 2 * v 16 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge835 (v : Vars) : (S v 0 3 6 < S v 2 5 6) ↔ sem3221 v := by
  change ((v 3 + v 6 + v 21) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge836 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 5)) ↔ sem3223 v := by
  change ((v 28 + v 31) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge837 (v : Vars) : (S v 0 4 5 = S v 2 3 4) ↔ sem8221 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge838 (v : Vars) : (S v 0 2 3 < S v 0 0 5) ↔ sem2156 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 5 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge839 (v : Vars) : (S v 1 2 3 < S v 0 1 5) ↔ sem2154 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
