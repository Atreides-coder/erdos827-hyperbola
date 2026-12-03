module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge720 (v : Vars) : (S v 0 3 6 = S v 2 3 4) ↔ sem8161 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge721 (v : Vars) : (S v 0 2 4 < S v 0 0 6) ↔ sem2332 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 6 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge722 (v : Vars) : (S v 1 2 4 < S v 0 1 6) ↔ sem2330 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge723 (v : Vars) : (S v 2 2 4 < S v 0 2 6) ↔ sem2334 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge724 (v : Vars) : (S v 0 4 6 < S v 2 4 4) ↔ sem2337 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 6 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge725 (v : Vars) : (S v 0 5 6 < S v 2 4 5) ↔ sem2339 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge726 (v : Vars) : (S v 0 6 6 < S v 2 4 6) ↔ sem2341 v := by
  change ((v 6 + v 6 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 6 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge727 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 4)) ↔ sem2343 v := by
  change ((v 28 + v 34) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge728 (v : Vars) : (S v 0 0 6 < S v 0 2 4) ↔ sem2331 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 6 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge729 (v : Vars) : (S v 0 1 6 < S v 1 2 4) ↔ sem2329 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge730 (v : Vars) : (S v 0 2 6 < S v 2 2 4) ↔ sem2333 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 6 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge731 (v : Vars) : (S v 2 4 4 < S v 0 4 6) ↔ sem2338 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge732 (v : Vars) : (S v 2 4 5 < S v 0 5 6) ↔ sem2340 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge733 (v : Vars) : (S v 2 4 6 < S v 0 6 6) ↔ sem2342 v := by
  change ((v 15 + v 17 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge734 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 6)) ↔ sem2344 v := by
  change ((v 30 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge735 (v : Vars) : (S v 0 2 4 = S v 3 4 6) ↔ sem8164 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge736 (v : Vars) : (S v 0 3 6 < S v 0 0 2) ↔ sem3212 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge737 (v : Vars) : (S v 1 3 6 < S v 0 1 2) ↔ sem3214 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge738 (v : Vars) : (S v 2 3 6 < S v 0 2 2) ↔ sem3216 v := by
  change ((v 14 + v 17 + v 21) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge739 (v : Vars) : (S v 3 3 6 < S v 0 2 3) ↔ sem3218 v := by
  change ((v 18 + v 21 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge740 (v : Vars) : (S v 0 2 5 < S v 3 5 6) ↔ sem3219 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge741 (v : Vars) : (S v 0 2 6 < S v 3 6 6) ↔ sem3221 v := by
  change ((v 2 + v 6 + v 17) < (v 21 + v 21 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge742 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 6)) ↔ sem3223 v := by
  change ((v 28 + v 30) < (v 31 + v 34)) ↔ ((v 28 + v 30 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge743 (v : Vars) : (S v 0 3 4 = S v 2 4 6) ↔ sem8166 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 4 - v 15 - v 17 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge744 (v : Vars) : (S v 0 2 6 < S v 0 0 3) ↔ sem3228 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge745 (v : Vars) : (S v 1 2 6 < S v 0 1 3) ↔ sem3230 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge746 (v : Vars) : (S v 2 2 6 < S v 0 2 3) ↔ sem3232 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge747 (v : Vars) : (S v 2 3 6 < S v 0 3 3) ↔ sem3234 v := by
  change ((v 14 + v 17 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 17 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge748 (v : Vars) : (S v 0 3 5 < S v 2 5 6) ↔ sem3235 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge749 (v : Vars) : (S v 0 3 6 < S v 2 6 6) ↔ sem3237 v := by
  change ((v 3 + v 6 + v 21) < (v 17 + v 17 + v 27)) ↔ ((v 3 + v 6 - 2 * v 17 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge750 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 6)) ↔ sem3239 v := by
  change ((v 28 + v 31) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge751 (v : Vars) : (S v 0 4 6 = S v 2 3 4) ↔ sem8168 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge752 (v : Vars) : (S v 0 2 3 < S v 0 0 6) ↔ sem2220 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 6 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge753 (v : Vars) : (S v 1 2 3 < S v 0 1 6) ↔ sem2218 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 9 + v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge754 (v : Vars) : (S v 2 2 3 < S v 0 2 6) ↔ sem2222 v := by
  change ((v 13 + v 14 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge755 (v : Vars) : (S v 2 3 3 < S v 0 3 6) ↔ sem2224 v := by
  change ((v 14 + v 14 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 14 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge756 (v : Vars) : (S v 0 5 6 < S v 2 3 5) ↔ sem2227 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 16 + v 20)) ↔ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge757 (v : Vars) : (S v 0 6 6 < S v 2 3 6) ↔ sem2229 v := by
  change ((v 6 + v 6 + v 27) < (v 14 + v 17 + v 21)) ↔ ((2 * v 6 - v 14 - v 17 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge758 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 3)) ↔ sem2231 v := by
  change ((v 28 + v 34) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge759 (v : Vars) : (S v 0 0 6 < S v 0 2 3) ↔ sem2219 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 3 + v 14)) ↔ ((v 0 - v 2 - v 3 + 2 * v 6 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge760 (v : Vars) : (S v 0 1 6 < S v 1 2 3) ↔ sem2217 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 6 - v 8 - v 9 + v 12 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge761 (v : Vars) : (S v 0 2 6 < S v 2 2 3) ↔ sem2221 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 6 - v 13 - 2 * v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge762 (v : Vars) : (S v 0 3 6 < S v 2 3 3) ↔ sem2223 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 6 - 2 * v 14 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge763 (v : Vars) : (S v 2 3 5 < S v 0 5 6) ↔ sem2228 v := by
  change ((v 14 + v 16 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge764 (v : Vars) : (S v 2 3 6 < S v 0 6 6) ↔ sem2230 v := by
  change ((v 14 + v 17 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 14 - v 17 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge765 (v : Vars) : ((L v 2 + L v 3) < (L v 0 + L v 6)) ↔ sem2232 v := by
  change ((v 30 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge766 (v : Vars) : (S v 0 2 6 = S v 3 4 6) ↔ sem8171 v := by
  change ((v 2 + v 6 + v 17) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge767 (v : Vars) : (S v 3 4 5 < S v 0 2 5) ↔ sem3098 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge768 (v : Vars) : (S v 0 3 6 = S v 2 4 6) ↔ sem8173 v := by
  change ((v 3 + v 6 + v 21) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 15 - v 17 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge769 (v : Vars) : (S v 2 4 5 < S v 0 3 5) ↔ sem3114 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge770 (v : Vars) : (S v 0 4 6 = S v 2 3 6) ↔ sem8175 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge771 (v : Vars) : (S v 2 3 5 < S v 0 4 5) ↔ sem2084 v := by
  change ((v 14 + v 16 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge772 (v : Vars) : (S v 0 4 5 < S v 2 3 5) ↔ sem2083 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 16 + v 20)) ↔ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge773 (v : Vars) : (S v 0 2 3 = S v 0 5 6) ↔ sem8179 v := by
  change ((v 2 + v 3 + v 14) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 2 + v 3 - v 5 - v 6 + v 14 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 5 - v 6 + v 14 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge774 (v : Vars) : (S v 1 2 3 < S v 1 5 6) ↔ sem3243 v := by
  change ((v 8 + v 9 + v 14) < (v 11 + v 12 + v 26)) ↔ ((v 8 + v 9 - v 11 - v 12 + v 14 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge775 (v : Vars) : (S v 2 2 3 < S v 2 5 6) ↔ sem3245 v := by
  change ((v 13 + v 14 + v 14) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 14 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge776 (v : Vars) : (S v 2 3 3 < S v 3 5 6) ↔ sem3247 v := by
  change ((v 14 + v 14 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 14 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge777 (v : Vars) : (S v 2 3 4 < S v 4 5 6) ↔ sem3249 v := by
  change ((v 14 + v 15 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge778 (v : Vars) : (S v 2 3 5 < S v 5 5 6) ↔ sem3251 v := by
  change ((v 14 + v 16 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge779 (v : Vars) : (S v 2 3 6 < S v 5 6 6) ↔ sem3253 v := by
  change ((v 14 + v 17 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge780 (v : Vars) : ((L v 2 + L v 3) < (L v 5 + L v 6)) ↔ sem3255 v := by
  change ((v 30 + v 31) < (v 33 + v 34)) ↔ ((v 30 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge781 (v : Vars) : (S v 0 2 5 = S v 0 3 6) ↔ sem8181 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 5 - v 6 + v 16 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 5 - v 6 + v 16 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge782 (v : Vars) : (S v 1 2 5 < S v 1 3 6) ↔ sem3259 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 11 - v 12 + v 16 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge783 (v : Vars) : (S v 2 2 5 < S v 2 3 6) ↔ sem3261 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 16 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge784 (v : Vars) : (S v 2 3 5 < S v 3 3 6) ↔ sem3263 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 16 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge785 (v : Vars) : (S v 2 4 5 < S v 3 4 6) ↔ sem3265 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 15 + v 16 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge786 (v : Vars) : (S v 2 5 5 < S v 3 5 6) ↔ sem3267 v := by
  change ((v 16 + v 16 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 16 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge787 (v : Vars) : (S v 2 5 6 < S v 3 6 6) ↔ sem3269 v := by
  change ((v 16 + v 17 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 16 + v 17 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge788 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 6)) ↔ sem3271 v := by
  change ((v 30 + v 33) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge789 (v : Vars) : (S v 0 2 6 = S v 0 3 5) ↔ sem8183 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge790 (v : Vars) : (S v 1 2 6 < S v 1 3 5) ↔ sem3275 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge791 (v : Vars) : (S v 2 2 6 < S v 2 3 5) ↔ sem3277 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 - v 16 + 2 * v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge792 (v : Vars) : (S v 2 3 6 < S v 3 3 5) ↔ sem3279 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 17 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge793 (v : Vars) : (S v 2 4 6 < S v 3 4 5) ↔ sem3281 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge794 (v : Vars) : (S v 2 5 6 < S v 3 5 5) ↔ sem3283 v := by
  change ((v 16 + v 17 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 16 + v 17 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge795 (v : Vars) : (S v 2 6 6 < S v 3 5 6) ↔ sem3285 v := by
  change ((v 17 + v 17 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 17 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge796 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 5)) ↔ sem3287 v := by
  change ((v 30 + v 34) < (v 31 + v 33)) ↔ ((v 30 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge797 (v : Vars) : (S v 1 3 5 < S v 1 2 6) ↔ sem3276 v := by
  change ((v 9 + v 11 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge798 (v : Vars) : (S v 2 3 5 < S v 2 2 6) ↔ sem3278 v := by
  change ((v 14 + v 16 + v 20) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 16 + 2 * v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge799 (v : Vars) : (S v 3 3 5 < S v 2 3 6) ↔ sem3280 v := by
  change ((v 18 + v 20 + v 20) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge800 (v : Vars) : (S v 3 4 5 < S v 2 4 6) ↔ sem3282 v := by
  change ((v 19 + v 20 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge801 (v : Vars) : (S v 3 5 5 < S v 2 5 6) ↔ sem3284 v := by
  change ((v 20 + v 20 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge802 (v : Vars) : (S v 3 5 6 < S v 2 6 6) ↔ sem3286 v := by
  change ((v 20 + v 21 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge803 (v : Vars) : ((L v 3 + L v 5) < (L v 2 + L v 6)) ↔ sem3288 v := by
  change ((v 31 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge804 (v : Vars) : (S v 0 2 3 = S v 2 5 6) ↔ sem8186 v := by
  change ((v 2 + v 3 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge805 (v : Vars) : (S v 0 5 6 < S v 0 0 3) ↔ sem2812 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge806 (v : Vars) : (S v 1 5 6 < S v 0 1 3) ↔ sem2810 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge807 (v : Vars) : (S v 0 3 3 < S v 3 5 6) ↔ sem2815 v := by
  change ((v 3 + v 3 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 3 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge808 (v : Vars) : (S v 0 3 4 < S v 4 5 6) ↔ sem2817 v := by
  change ((v 3 + v 4 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge809 (v : Vars) : (S v 0 3 5 < S v 5 5 6) ↔ sem2819 v := by
  change ((v 3 + v 5 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge810 (v : Vars) : (S v 0 3 6 < S v 5 6 6) ↔ sem2821 v := by
  change ((v 3 + v 6 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge811 (v : Vars) : ((L v 0 + L v 3) < (L v 5 + L v 6)) ↔ sem2823 v := by
  change ((v 28 + v 31) < (v 33 + v 34)) ↔ ((v 28 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge812 (v : Vars) : (S v 0 2 5 = S v 2 3 6) ↔ sem8188 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 5 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge813 (v : Vars) : (S v 0 3 6 < S v 0 0 5) ↔ sem2828 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 + 2 * v 5 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge814 (v : Vars) : (S v 1 3 6 < S v 0 1 5) ↔ sem2826 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 + v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge815 (v : Vars) : (S v 0 3 5 < S v 3 3 6) ↔ sem2831 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 5 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge816 (v : Vars) : (S v 0 4 5 < S v 3 4 6) ↔ sem2833 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 4 + v 5 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge817 (v : Vars) : (S v 0 5 5 < S v 3 5 6) ↔ sem2835 v := by
  change ((v 5 + v 5 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 5 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge818 (v : Vars) : (S v 0 5 6 < S v 3 6 6) ↔ sem2837 v := by
  change ((v 5 + v 6 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 5 + v 6 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge819 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 6)) ↔ sem2839 v := by
  change ((v 28 + v 33) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge820 (v : Vars) : (S v 0 2 6 = S v 2 3 5) ↔ sem8190 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 6 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge821 (v : Vars) : (S v 0 3 5 < S v 0 0 6) ↔ sem2844 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 5 + 2 * v 6 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge822 (v : Vars) : (S v 1 3 5 < S v 0 1 6) ↔ sem2842 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 11 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge823 (v : Vars) : (S v 0 3 6 < S v 3 3 5) ↔ sem2847 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 6 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge824 (v : Vars) : (S v 0 4 6 < S v 3 4 5) ↔ sem2849 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge825 (v : Vars) : (S v 0 5 6 < S v 3 5 5) ↔ sem2851 v := by
  change ((v 5 + v 6 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 5 + v 6 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge826 (v : Vars) : (S v 0 6 6 < S v 3 5 6) ↔ sem2853 v := by
  change ((v 6 + v 6 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 6 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge827 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 5)) ↔ sem2855 v := by
  change ((v 28 + v 34) < (v 31 + v 33)) ↔ ((v 28 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge828 (v : Vars) : (S v 0 0 6 < S v 0 3 5) ↔ sem2843 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 5 + v 20)) ↔ ((v 0 - v 3 - v 5 + 2 * v 6 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge829 (v : Vars) : (S v 0 1 6 < S v 1 3 5) ↔ sem2841 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 11 + v 20)) ↔ ((v 1 + v 6 - v 9 - v 11 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge830 (v : Vars) : (S v 3 3 5 < S v 0 3 6) ↔ sem2848 v := by
  change ((v 18 + v 20 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge831 (v : Vars) : (S v 3 4 5 < S v 0 4 6) ↔ sem2850 v := by
  change ((v 19 + v 20 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge832 (v : Vars) : (S v 3 5 5 < S v 0 5 6) ↔ sem2852 v := by
  change ((v 20 + v 20 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge833 (v : Vars) : (S v 3 5 6 < S v 0 6 6) ↔ sem2854 v := by
  change ((v 20 + v 21 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge834 (v : Vars) : ((L v 3 + L v 5) < (L v 0 + L v 6)) ↔ sem2856 v := by
  change ((v 31 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge835 (v : Vars) : (S v 0 2 3 = S v 3 5 6) ↔ sem8193 v := by
  change ((v 2 + v 3 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge836 (v : Vars) : (S v 0 5 6 < S v 0 0 2) ↔ sem3292 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge837 (v : Vars) : (S v 1 5 6 < S v 0 1 2) ↔ sem3294 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge838 (v : Vars) : (S v 2 5 6 < S v 0 2 2) ↔ sem3296 v := by
  change ((v 16 + v 17 + v 26) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge839 (v : Vars) : (S v 0 2 4 < S v 4 5 6) ↔ sem3297 v := by
  change ((v 2 + v 4 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
