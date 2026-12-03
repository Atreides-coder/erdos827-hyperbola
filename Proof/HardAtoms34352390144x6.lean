module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge720 (v : Vars) : (S v 1 2 4 < S v 2 3 6) ↔ sem2973 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge721 (v : Vars) : (S v 1 3 4 < S v 3 3 6) ↔ sem2975 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge722 (v : Vars) : (S v 1 4 4 < S v 3 4 6) ↔ sem2977 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 10 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge723 (v : Vars) : (S v 1 4 5 < S v 3 5 6) ↔ sem2979 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 11 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge724 (v : Vars) : (S v 1 4 6 < S v 3 6 6) ↔ sem2981 v := by
  change ((v 10 + v 12 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 10 + v 12 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge725 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 6)) ↔ sem2983 v := by
  change ((v 29 + v 32) < (v 31 + v 34)) ↔ ((v 29 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge726 (v : Vars) : (S v 0 1 6 = S v 0 3 4) ↔ sem8142 v := by
  change ((v 1 + v 6 + v 12) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 6 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge727 (v : Vars) : (S v 1 1 6 < S v 1 3 4) ↔ sem2987 v := by
  change ((v 7 + v 12 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge728 (v : Vars) : (S v 1 2 6 < S v 2 3 4) ↔ sem2989 v := by
  change ((v 8 + v 12 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 12 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge729 (v : Vars) : (S v 1 3 6 < S v 3 3 4) ↔ sem2991 v := by
  change ((v 9 + v 12 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 12 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge730 (v : Vars) : (S v 1 4 6 < S v 3 4 4) ↔ sem2993 v := by
  change ((v 10 + v 12 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 12 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge731 (v : Vars) : (S v 1 5 6 < S v 3 4 5) ↔ sem2995 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge732 (v : Vars) : (S v 1 6 6 < S v 3 4 6) ↔ sem2997 v := by
  change ((v 12 + v 12 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 12 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge733 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 4)) ↔ sem2999 v := by
  change ((v 29 + v 34) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge734 (v : Vars) : (S v 1 3 4 < S v 1 1 6) ↔ sem2988 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge735 (v : Vars) : (S v 2 3 4 < S v 1 2 6) ↔ sem2990 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge736 (v : Vars) : (S v 3 3 4 < S v 1 3 6) ↔ sem2992 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge737 (v : Vars) : (S v 3 4 4 < S v 1 4 6) ↔ sem2994 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge738 (v : Vars) : (S v 3 4 5 < S v 1 5 6) ↔ sem2996 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge739 (v : Vars) : (S v 3 4 6 < S v 1 6 6) ↔ sem2998 v := by
  change ((v 19 + v 21 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge740 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 6)) ↔ sem3000 v := by
  change ((v 31 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge741 (v : Vars) : (S v 0 1 3 = S v 1 4 6) ↔ sem8145 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge742 (v : Vars) : (S v 0 4 6 < S v 0 0 3) ↔ sem3004 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge743 (v : Vars) : (S v 0 2 3 < S v 2 4 6) ↔ sem3005 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge744 (v : Vars) : (S v 0 3 3 < S v 3 4 6) ↔ sem3007 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 3 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge745 (v : Vars) : (S v 0 3 4 < S v 4 4 6) ↔ sem3009 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge746 (v : Vars) : (S v 0 3 5 < S v 4 5 6) ↔ sem3011 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge747 (v : Vars) : (S v 0 3 6 < S v 4 6 6) ↔ sem3013 v := by
  change ((v 3 + v 6 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge748 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 6)) ↔ sem3015 v := by
  change ((v 28 + v 31) < (v 32 + v 34)) ↔ ((v 28 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge749 (v : Vars) : (S v 0 1 4 = S v 1 3 6) ↔ sem8147 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 12 - v 21) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge750 (v : Vars) : (S v 0 3 6 < S v 0 0 4) ↔ sem3020 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge751 (v : Vars) : (S v 0 2 4 < S v 2 3 6) ↔ sem3021 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge752 (v : Vars) : (S v 0 3 4 < S v 3 3 6) ↔ sem3023 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge753 (v : Vars) : (S v 0 4 4 < S v 3 4 6) ↔ sem3025 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 4 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge754 (v : Vars) : (S v 0 4 5 < S v 3 5 6) ↔ sem3027 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 5 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge755 (v : Vars) : (S v 0 4 6 < S v 3 6 6) ↔ sem3029 v := by
  change ((v 4 + v 6 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 4 + v 6 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge756 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 6)) ↔ sem3031 v := by
  change ((v 28 + v 32) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge757 (v : Vars) : (S v 0 1 6 = S v 1 3 4) ↔ sem8149 v := by
  change ((v 1 + v 6 + v 12) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge758 (v : Vars) : (S v 0 3 4 < S v 0 0 6) ↔ sem3036 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 6 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge759 (v : Vars) : (S v 0 2 6 < S v 2 3 4) ↔ sem3037 v := by
  change ((v 2 + v 6 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge760 (v : Vars) : (S v 0 3 6 < S v 3 3 4) ↔ sem3039 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 6 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge761 (v : Vars) : (S v 0 4 6 < S v 3 4 4) ↔ sem3041 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 6 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge762 (v : Vars) : (S v 0 5 6 < S v 3 4 5) ↔ sem3043 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge763 (v : Vars) : (S v 0 6 6 < S v 3 4 6) ↔ sem3045 v := by
  change ((v 6 + v 6 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 6 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge764 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 4)) ↔ sem3047 v := by
  change ((v 28 + v 34) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge765 (v : Vars) : (S v 0 0 6 < S v 0 3 4) ↔ sem3035 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 6 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge766 (v : Vars) : (S v 2 3 4 < S v 0 2 6) ↔ sem3038 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge767 (v : Vars) : (S v 3 3 4 < S v 0 3 6) ↔ sem3040 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge768 (v : Vars) : (S v 3 4 4 < S v 0 4 6) ↔ sem3042 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge769 (v : Vars) : (S v 3 4 5 < S v 0 5 6) ↔ sem3044 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge770 (v : Vars) : (S v 3 4 6 < S v 0 6 6) ↔ sem3046 v := by
  change ((v 19 + v 21 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge771 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 6)) ↔ sem3048 v := by
  change ((v 31 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge772 (v : Vars) : (S v 0 1 3 = S v 3 4 6) ↔ sem8152 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge773 (v : Vars) : (S v 2 4 6 < S v 0 1 2) ↔ sem2570 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge774 (v : Vars) : (S v 0 3 4 = S v 1 3 6) ↔ sem8154 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 3 + v 4 - v 9 - v 12 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge775 (v : Vars) : (S v 1 2 6 < S v 0 2 4) ↔ sem2586 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge776 (v : Vars) : (S v 0 3 6 = S v 1 3 4) ↔ sem8156 v := by
  change ((v 3 + v 6 + v 21) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge777 (v : Vars) : (S v 1 2 4 < S v 0 2 6) ↔ sem2602 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge778 (v : Vars) : (S v 0 2 6 < S v 1 2 4) ↔ sem2601 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge779 (v : Vars) : (S v 0 1 4 = S v 3 4 6) ↔ sem8159 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge780 (v : Vars) : (S v 0 3 6 < S v 0 0 1) ↔ sem3052 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge781 (v : Vars) : (S v 1 3 6 < S v 0 1 1) ↔ sem3054 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge782 (v : Vars) : (S v 2 3 6 < S v 0 1 2) ↔ sem3056 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge783 (v : Vars) : (S v 3 3 6 < S v 0 1 3) ↔ sem3058 v := by
  change ((v 18 + v 21 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge784 (v : Vars) : (S v 0 1 5 < S v 3 5 6) ↔ sem3059 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge785 (v : Vars) : (S v 0 1 6 < S v 3 6 6) ↔ sem3061 v := by
  change ((v 1 + v 6 + v 12) < (v 21 + v 21 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge786 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 6)) ↔ sem3063 v := by
  change ((v 28 + v 29) < (v 31 + v 34)) ↔ ((v 28 + v 29 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge787 (v : Vars) : (S v 0 3 4 = S v 1 4 6) ↔ sem8161 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 4 - v 10 - v 12 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 12 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge788 (v : Vars) : (S v 0 1 6 < S v 0 0 3) ↔ sem3068 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge789 (v : Vars) : (S v 1 1 6 < S v 0 1 3) ↔ sem3070 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge790 (v : Vars) : (S v 1 2 6 < S v 0 2 3) ↔ sem3072 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 12 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge791 (v : Vars) : (S v 1 3 6 < S v 0 3 3) ↔ sem3074 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 12 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge792 (v : Vars) : (S v 0 3 5 < S v 1 5 6) ↔ sem3075 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 5 - v 11 - v 12 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge793 (v : Vars) : (S v 0 3 6 < S v 1 6 6) ↔ sem3077 v := by
  change ((v 3 + v 6 + v 21) < (v 12 + v 12 + v 27)) ↔ ((v 3 + v 6 - 2 * v 12 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge794 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 6)) ↔ sem3079 v := by
  change ((v 28 + v 31) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge795 (v : Vars) : (S v 0 4 6 = S v 1 3 4) ↔ sem8163 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 6 - v 9 - v 10 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 10 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge796 (v : Vars) : (S v 0 1 3 < S v 0 0 6) ↔ sem2236 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 6 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge797 (v : Vars) : (S v 1 1 3 < S v 0 1 6) ↔ sem2238 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 9 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge798 (v : Vars) : (S v 1 2 3 < S v 0 2 6) ↔ sem2234 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 9 - v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge799 (v : Vars) : (S v 0 5 6 < S v 1 3 5) ↔ sem2243 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 11 + v 20)) ↔ ((v 5 + v 6 - v 9 - v 11 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge800 (v : Vars) : (S v 0 6 6 < S v 1 3 6) ↔ sem2245 v := by
  change ((v 6 + v 6 + v 27) < (v 9 + v 12 + v 21)) ↔ ((2 * v 6 - v 9 - v 12 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge801 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 3)) ↔ sem2247 v := by
  change ((v 28 + v 34) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge802 (v : Vars) : (S v 0 2 6 < S v 1 2 3) ↔ sem2233 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 6 - v 8 - v 9 - v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge803 (v : Vars) : (S v 0 3 6 < S v 1 3 3) ↔ sem2239 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 6 - 2 * v 9 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge804 (v : Vars) : (S v 0 1 6 = S v 3 4 6) ↔ sem8166 v := by
  change ((v 1 + v 6 + v 12) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge805 (v : Vars) : (S v 3 4 5 < S v 0 1 5) ↔ sem2922 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge806 (v : Vars) : (S v 0 3 6 = S v 1 4 6) ↔ sem8168 v := by
  change ((v 3 + v 6 + v 21) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 10 - v 12 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge807 (v : Vars) : (S v 1 4 5 < S v 0 3 5) ↔ sem2938 v := by
  change ((v 10 + v 11 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge808 (v : Vars) : (S v 0 4 6 = S v 1 3 6) ↔ sem8170 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge809 (v : Vars) : (S v 0 4 5 < S v 1 3 5) ↔ sem2099 v := by
  change ((v 4 + v 5 + v 23) < (v 9 + v 11 + v 20)) ↔ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge810 (v : Vars) : (S v 0 1 4 = S v 0 5 6) ↔ sem8210 v := by
  change ((v 1 + v 4 + v 10) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 4 - v 5 - v 6 + v 10 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge811 (v : Vars) : (S v 1 1 4 < S v 1 5 6) ↔ sem3179 v := by
  change ((v 7 + v 10 + v 10) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 10 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge812 (v : Vars) : (S v 1 2 4 < S v 2 5 6) ↔ sem3181 v := by
  change ((v 8 + v 10 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge813 (v : Vars) : (S v 1 3 4 < S v 3 5 6) ↔ sem3183 v := by
  change ((v 9 + v 10 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 9 + v 10 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge814 (v : Vars) : (S v 1 4 4 < S v 4 5 6) ↔ sem3185 v := by
  change ((v 10 + v 10 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 10 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge815 (v : Vars) : (S v 1 4 5 < S v 5 5 6) ↔ sem3187 v := by
  change ((v 10 + v 11 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 10 + v 11 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge816 (v : Vars) : (S v 1 4 6 < S v 5 6 6) ↔ sem3189 v := by
  change ((v 10 + v 12 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 10 + v 12 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge817 (v : Vars) : ((L v 1 + L v 4) < (L v 5 + L v 6)) ↔ sem3191 v := by
  change ((v 29 + v 32) < (v 33 + v 34)) ↔ ((v 29 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge818 (v : Vars) : (S v 0 1 5 = S v 0 4 6) ↔ sem8212 v := by
  change ((v 1 + v 5 + v 11) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 - v 4 + v 5 - v 6 + v 11 - v 24) < 0) ∧ ¬ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge819 (v : Vars) : (S v 1 1 5 < S v 1 4 6) ↔ sem3195 v := by
  change ((v 7 + v 11 + v 11) < (v 10 + v 12 + v 24)) ↔ ((v 7 - v 10 + 2 * v 11 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge820 (v : Vars) : (S v 1 2 5 < S v 2 4 6) ↔ sem3197 v := by
  change ((v 8 + v 11 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge821 (v : Vars) : (S v 1 3 5 < S v 3 4 6) ↔ sem3199 v := by
  change ((v 9 + v 11 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 9 + v 11 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge822 (v : Vars) : (S v 1 4 5 < S v 4 4 6) ↔ sem3201 v := by
  change ((v 10 + v 11 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 10 + v 11 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge823 (v : Vars) : (S v 1 5 5 < S v 4 5 6) ↔ sem3203 v := by
  change ((v 11 + v 11 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 11 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge824 (v : Vars) : (S v 1 5 6 < S v 4 6 6) ↔ sem3205 v := by
  change ((v 11 + v 12 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 11 + v 12 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge825 (v : Vars) : ((L v 1 + L v 5) < (L v 4 + L v 6)) ↔ sem3207 v := by
  change ((v 29 + v 33) < (v 32 + v 34)) ↔ ((v 29 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge826 (v : Vars) : (S v 0 1 6 = S v 0 4 5) ↔ sem8214 v := by
  change ((v 1 + v 6 + v 12) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge827 (v : Vars) : (S v 1 1 6 < S v 1 4 5) ↔ sem3211 v := by
  change ((v 7 + v 12 + v 12) < (v 10 + v 11 + v 23)) ↔ ((v 7 - v 10 - v 11 + 2 * v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge828 (v : Vars) : (S v 1 2 6 < S v 2 4 5) ↔ sem3213 v := by
  change ((v 8 + v 12 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge829 (v : Vars) : (S v 1 3 6 < S v 3 4 5) ↔ sem3215 v := by
  change ((v 9 + v 12 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge830 (v : Vars) : (S v 1 4 6 < S v 4 4 5) ↔ sem3217 v := by
  change ((v 10 + v 12 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 10 + v 12 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge831 (v : Vars) : (S v 1 5 6 < S v 4 5 5) ↔ sem3219 v := by
  change ((v 11 + v 12 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 11 + v 12 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge832 (v : Vars) : (S v 1 6 6 < S v 4 5 6) ↔ sem3221 v := by
  change ((v 12 + v 12 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 12 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge833 (v : Vars) : ((L v 1 + L v 6) < (L v 4 + L v 5)) ↔ sem3223 v := by
  change ((v 29 + v 34) < (v 32 + v 33)) ↔ ((v 29 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge834 (v : Vars) : (S v 1 4 5 < S v 1 1 6) ↔ sem3212 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 10 - v 11 + 2 * v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge835 (v : Vars) : (S v 2 4 5 < S v 1 2 6) ↔ sem3214 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge836 (v : Vars) : (S v 3 4 5 < S v 1 3 6) ↔ sem3216 v := by
  change ((v 19 + v 20 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge837 (v : Vars) : (S v 4 4 5 < S v 1 4 6) ↔ sem3218 v := by
  change ((v 22 + v 23 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge838 (v : Vars) : (S v 4 5 5 < S v 1 5 6) ↔ sem3220 v := by
  change ((v 23 + v 23 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge839 (v : Vars) : (S v 4 5 6 < S v 1 6 6) ↔ sem3222 v := by
  change ((v 23 + v 24 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
