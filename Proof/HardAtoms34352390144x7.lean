module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge840 (v : Vars) : ((L v 4 + L v 5) < (L v 1 + L v 6)) ↔ sem3224 v := by
  change ((v 32 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge841 (v : Vars) : (S v 0 1 4 = S v 1 5 6) ↔ sem8217 v := by
  change ((v 1 + v 4 + v 10) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge842 (v : Vars) : (S v 0 5 6 < S v 0 0 4) ↔ sem3228 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 + 2 * v 4 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge843 (v : Vars) : (S v 0 2 4 < S v 2 5 6) ↔ sem3229 v := by
  change ((v 2 + v 4 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge844 (v : Vars) : (S v 0 3 4 < S v 3 5 6) ↔ sem3231 v := by
  change ((v 3 + v 4 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge845 (v : Vars) : (S v 0 4 4 < S v 4 5 6) ↔ sem3233 v := by
  change ((v 4 + v 4 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 4 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge846 (v : Vars) : (S v 0 4 5 < S v 5 5 6) ↔ sem3235 v := by
  change ((v 4 + v 5 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 4 + v 5 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge847 (v : Vars) : (S v 0 4 6 < S v 5 6 6) ↔ sem3237 v := by
  change ((v 4 + v 6 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 4 + v 6 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge848 (v : Vars) : ((L v 0 + L v 4) < (L v 5 + L v 6)) ↔ sem3239 v := by
  change ((v 28 + v 32) < (v 33 + v 34)) ↔ ((v 28 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge849 (v : Vars) : (S v 0 1 5 = S v 1 4 6) ↔ sem8219 v := by
  change ((v 1 + v 5 + v 11) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 5 - v 10 + v 11 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 10 + v 11 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge850 (v : Vars) : (S v 0 4 6 < S v 0 0 5) ↔ sem3244 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 4 + 2 * v 5 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge851 (v : Vars) : (S v 0 2 5 < S v 2 4 6) ↔ sem3245 v := by
  change ((v 2 + v 5 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 5 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge852 (v : Vars) : (S v 0 3 5 < S v 3 4 6) ↔ sem3247 v := by
  change ((v 3 + v 5 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 3 + v 5 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge853 (v : Vars) : (S v 0 4 5 < S v 4 4 6) ↔ sem3249 v := by
  change ((v 4 + v 5 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 4 + v 5 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge854 (v : Vars) : (S v 0 5 5 < S v 4 5 6) ↔ sem3251 v := by
  change ((v 5 + v 5 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 5 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge855 (v : Vars) : (S v 0 5 6 < S v 4 6 6) ↔ sem3253 v := by
  change ((v 5 + v 6 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 5 + v 6 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge856 (v : Vars) : ((L v 0 + L v 5) < (L v 4 + L v 6)) ↔ sem3255 v := by
  change ((v 28 + v 33) < (v 32 + v 34)) ↔ ((v 28 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge857 (v : Vars) : (S v 0 1 6 = S v 1 4 5) ↔ sem8221 v := by
  change ((v 1 + v 6 + v 12) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 6 - v 10 - v 11 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge858 (v : Vars) : (S v 0 4 5 < S v 0 0 6) ↔ sem3260 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 4 - v 5 + 2 * v 6 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge859 (v : Vars) : (S v 0 2 6 < S v 2 4 5) ↔ sem3261 v := by
  change ((v 2 + v 6 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge860 (v : Vars) : (S v 0 3 6 < S v 3 4 5) ↔ sem3263 v := by
  change ((v 3 + v 6 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge861 (v : Vars) : (S v 0 4 6 < S v 4 4 5) ↔ sem3265 v := by
  change ((v 4 + v 6 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 4 + v 6 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge862 (v : Vars) : (S v 0 5 6 < S v 4 5 5) ↔ sem3267 v := by
  change ((v 5 + v 6 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 5 + v 6 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge863 (v : Vars) : (S v 0 6 6 < S v 4 5 6) ↔ sem3269 v := by
  change ((v 6 + v 6 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 6 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge864 (v : Vars) : ((L v 0 + L v 6) < (L v 4 + L v 5)) ↔ sem3271 v := by
  change ((v 28 + v 34) < (v 32 + v 33)) ↔ ((v 28 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge865 (v : Vars) : (S v 0 0 6 < S v 0 4 5) ↔ sem3259 v := by
  change ((v 0 + v 6 + v 6) < (v 4 + v 5 + v 23)) ↔ ((v 0 - v 4 - v 5 + 2 * v 6 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge866 (v : Vars) : (S v 2 4 5 < S v 0 2 6) ↔ sem3262 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge867 (v : Vars) : (S v 3 4 5 < S v 0 3 6) ↔ sem3264 v := by
  change ((v 19 + v 20 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge868 (v : Vars) : (S v 4 4 5 < S v 0 4 6) ↔ sem3266 v := by
  change ((v 22 + v 23 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge869 (v : Vars) : (S v 4 5 5 < S v 0 5 6) ↔ sem3268 v := by
  change ((v 23 + v 23 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge870 (v : Vars) : (S v 4 5 6 < S v 0 6 6) ↔ sem3270 v := by
  change ((v 23 + v 24 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge871 (v : Vars) : ((L v 4 + L v 5) < (L v 0 + L v 6)) ↔ sem3272 v := by
  change ((v 32 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge872 (v : Vars) : (S v 0 1 4 = S v 4 5 6) ↔ sem8224 v := by
  change ((v 1 + v 4 + v 10) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge873 (v : Vars) : (S v 2 5 6 < S v 0 1 2) ↔ sem2746 v := by
  change ((v 16 + v 17 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge874 (v : Vars) : (S v 3 5 6 < S v 0 1 3) ↔ sem2752 v := by
  change ((v 20 + v 21 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge875 (v : Vars) : (S v 0 4 5 = S v 1 4 6) ↔ sem8226 v := by
  change ((v 4 + v 5 + v 23) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 10 - v 12 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge876 (v : Vars) : (S v 1 2 6 < S v 0 2 5) ↔ sem2762 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge877 (v : Vars) : (S v 1 3 6 < S v 0 3 5) ↔ sem2768 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 12 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge878 (v : Vars) : (S v 0 4 6 = S v 1 4 5) ↔ sem8228 v := by
  change ((v 4 + v 6 + v 24) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge879 (v : Vars) : (S v 1 2 5 < S v 0 2 6) ↔ sem2778 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge880 (v : Vars) : (S v 0 2 6 < S v 1 2 5) ↔ sem2777 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 11 + v 16)) ↔ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge881 (v : Vars) : (S v 0 1 5 = S v 4 5 6) ↔ sem8231 v := by
  change ((v 1 + v 5 + v 11) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge882 (v : Vars) : (S v 3 4 6 < S v 0 1 3) ↔ sem2576 v := by
  change ((v 19 + v 21 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge883 (v : Vars) : (S v 4 4 6 < S v 0 1 4) ↔ sem2578 v := by
  change ((v 22 + v 24 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge884 (v : Vars) : (S v 0 4 5 = S v 1 5 6) ↔ sem8233 v := by
  change ((v 4 + v 5 + v 23) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 11 - v 12 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge885 (v : Vars) : (S v 1 3 6 < S v 0 3 4) ↔ sem2592 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge886 (v : Vars) : (S v 1 4 6 < S v 0 4 4) ↔ sem2594 v := by
  change ((v 10 + v 12 + v 24) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 12 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge887 (v : Vars) : (S v 0 5 6 = S v 1 4 5) ↔ sem8235 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge888 (v : Vars) : (S v 0 1 6 = S v 4 5 6) ↔ sem8238 v := by
  change ((v 1 + v 6 + v 12) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge889 (v : Vars) : (S v 3 4 5 < S v 0 1 3) ↔ sem2368 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge890 (v : Vars) : (S v 4 4 5 < S v 0 1 4) ↔ sem2370 v := by
  change ((v 22 + v 23 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge891 (v : Vars) : (S v 4 5 5 < S v 0 1 5) ↔ sem2372 v := by
  change ((v 23 + v 23 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge892 (v : Vars) : (S v 0 4 6 = S v 1 5 6) ↔ sem8240 v := by
  change ((v 4 + v 6 + v 24) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 11 - v 12 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge893 (v : Vars) : (S v 1 3 5 < S v 0 3 4) ↔ sem2384 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge894 (v : Vars) : (S v 1 4 5 < S v 0 4 4) ↔ sem2386 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 11 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge895 (v : Vars) : (S v 1 5 5 < S v 0 4 5) ↔ sem2388 v := by
  change ((v 11 + v 11 + v 25) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 11 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge896 (v : Vars) : (S v 0 5 6 = S v 1 4 6) ↔ sem8242 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge897 (v : Vars) : (S v 0 2 3 = S v 0 4 5) ↔ sem8246 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 + v 3 - v 4 - v 5 + v 14 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 5 + v 14 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge898 (v : Vars) : (S v 1 2 3 < S v 1 4 5) ↔ sem3275 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 11 + v 23)) ↔ ((v 8 + v 9 - v 10 - v 11 + v 14 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge899 (v : Vars) : (S v 2 2 3 < S v 2 4 5) ↔ sem3277 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 13 + 2 * v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge900 (v : Vars) : (S v 2 3 3 < S v 3 4 5) ↔ sem3279 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 14 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge901 (v : Vars) : (S v 2 3 4 < S v 4 4 5) ↔ sem3281 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge902 (v : Vars) : (S v 2 3 5 < S v 4 5 5) ↔ sem3283 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 14 + v 16 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge903 (v : Vars) : (S v 2 3 6 < S v 4 5 6) ↔ sem3285 v := by
  change ((v 14 + v 17 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 17 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge904 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 5)) ↔ sem3287 v := by
  change ((v 30 + v 31) < (v 32 + v 33)) ↔ ((v 30 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge905 (v : Vars) : (S v 0 2 4 = S v 0 3 5) ↔ sem8248 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 + v 4 - v 5 + v 15 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 5 + v 15 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge906 (v : Vars) : (S v 1 2 4 < S v 1 3 5) ↔ sem3291 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 + v 10 - v 11 + v 15 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge907 (v : Vars) : (S v 2 2 4 < S v 2 3 5) ↔ sem3293 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 + 2 * v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge908 (v : Vars) : (S v 2 3 4 < S v 3 3 5) ↔ sem3295 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge909 (v : Vars) : (S v 2 4 4 < S v 3 4 5) ↔ sem3297 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 15 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge910 (v : Vars) : (S v 2 4 5 < S v 3 5 5) ↔ sem3299 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 15 + v 16 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge911 (v : Vars) : (S v 2 4 6 < S v 3 5 6) ↔ sem3301 v := by
  change ((v 15 + v 17 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 17 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge912 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 5)) ↔ sem3303 v := by
  change ((v 30 + v 32) < (v 31 + v 33)) ↔ ((v 30 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge913 (v : Vars) : (S v 0 2 5 = S v 0 3 4) ↔ sem8250 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 5 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge914 (v : Vars) : (S v 1 2 5 < S v 1 3 4) ↔ sem3307 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 11 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge915 (v : Vars) : (S v 2 2 5 < S v 2 3 4) ↔ sem3309 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge916 (v : Vars) : (S v 2 3 5 < S v 3 3 4) ↔ sem3311 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 16 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge917 (v : Vars) : (S v 2 4 5 < S v 3 4 4) ↔ sem3313 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 16 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge918 (v : Vars) : (S v 2 5 5 < S v 3 4 5) ↔ sem3315 v := by
  change ((v 16 + v 16 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 16 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge919 (v : Vars) : (S v 2 5 6 < S v 3 4 6) ↔ sem3317 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge920 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 4)) ↔ sem3319 v := by
  change ((v 30 + v 33) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge921 (v : Vars) : (S v 1 3 4 < S v 1 2 5) ↔ sem3308 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 - v 9 - v 10 + v 11 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge922 (v : Vars) : (S v 2 3 4 < S v 2 2 5) ↔ sem3310 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 16 + v 16)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge923 (v : Vars) : (S v 3 3 4 < S v 2 3 5) ↔ sem3312 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 16 + v 20)) ↔ (0 < (v 14 + v 16 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge924 (v : Vars) : (S v 3 4 4 < S v 2 4 5) ↔ sem3314 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 16 + v 23)) ↔ (0 < (v 15 + v 16 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge925 (v : Vars) : (S v 3 4 5 < S v 2 5 5) ↔ sem3316 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 16 + v 25)) ↔ (0 < (2 * v 16 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge926 (v : Vars) : (S v 3 4 6 < S v 2 5 6) ↔ sem3318 v := by
  change ((v 19 + v 21 + v 24) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge927 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 5)) ↔ sem3320 v := by
  change ((v 31 + v 32) < (v 30 + v 33)) ↔ (0 < (v 30 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge928 (v : Vars) : (S v 0 2 3 = S v 2 4 5) ↔ sem8253 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge929 (v : Vars) : (S v 1 4 5 < S v 0 1 3) ↔ sem2842 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge930 (v : Vars) : (S v 0 2 4 = S v 2 3 5) ↔ sem8255 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 16 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge931 (v : Vars) : (S v 1 3 5 < S v 0 1 4) ↔ sem2858 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge932 (v : Vars) : (S v 0 2 5 = S v 2 3 4) ↔ sem8257 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge933 (v : Vars) : (S v 1 3 4 < S v 0 1 5) ↔ sem2874 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge934 (v : Vars) : (S v 0 1 5 < S v 1 3 4) ↔ sem2873 v := by
  change ((v 1 + v 5 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge935 (v : Vars) : (S v 0 2 3 = S v 3 4 5) ↔ sem8260 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge936 (v : Vars) : (S v 1 4 5 < S v 0 1 2) ↔ sem2314 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge937 (v : Vars) : (S v 2 4 5 < S v 0 2 2) ↔ sem2318 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge938 (v : Vars) : (S v 0 3 4 = S v 2 3 5) ↔ sem8262 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 4 - v 14 - v 16 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 16 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge939 (v : Vars) : (S v 1 2 5 < S v 0 1 4) ↔ sem2330 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge940 (v : Vars) : (S v 2 2 5 < S v 0 2 4) ↔ sem2334 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge941 (v : Vars) : (S v 0 3 5 = S v 2 3 4) ↔ sem8264 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge942 (v : Vars) : (S v 1 2 4 < S v 0 1 5) ↔ sem2346 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge943 (v : Vars) : (S v 0 1 5 < S v 1 2 4) ↔ sem2345 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge944 (v : Vars) : (S v 0 2 4 = S v 3 4 5) ↔ sem8267 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge945 (v : Vars) : (S v 0 3 5 < S v 0 0 2) ↔ sem3324 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge946 (v : Vars) : (S v 1 3 5 < S v 0 1 2) ↔ sem3326 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge947 (v : Vars) : (S v 2 3 5 < S v 0 2 2) ↔ sem3328 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge948 (v : Vars) : (S v 3 3 5 < S v 0 2 3) ↔ sem3330 v := by
  change ((v 18 + v 20 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge949 (v : Vars) : (S v 0 2 5 < S v 3 5 5) ↔ sem3331 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 20 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge950 (v : Vars) : (S v 0 2 6 < S v 3 5 6) ↔ sem3333 v := by
  change ((v 2 + v 6 + v 17) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge951 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 5)) ↔ sem3335 v := by
  change ((v 28 + v 30) < (v 31 + v 33)) ↔ ((v 28 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge952 (v : Vars) : (S v 0 3 4 = S v 2 4 5) ↔ sem8269 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 4 - v 15 - v 16 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge953 (v : Vars) : (S v 0 2 5 < S v 0 0 3) ↔ sem3340 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge954 (v : Vars) : (S v 1 2 5 < S v 0 1 3) ↔ sem3342 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge955 (v : Vars) : (S v 2 2 5 < S v 0 2 3) ↔ sem3344 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge956 (v : Vars) : (S v 2 3 5 < S v 0 3 3) ↔ sem3346 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge957 (v : Vars) : (S v 0 3 5 < S v 2 5 5) ↔ sem3347 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 16 + v 25)) ↔ ((v 3 + v 5 - 2 * v 16 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge958 (v : Vars) : (S v 0 3 6 < S v 2 5 6) ↔ sem3349 v := by
  change ((v 3 + v 6 + v 21) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge959 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 5)) ↔ sem3351 v := by
  change ((v 28 + v 31) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
