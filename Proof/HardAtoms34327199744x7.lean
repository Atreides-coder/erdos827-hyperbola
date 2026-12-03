module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge840 (v : Vars) : (S v 0 5 5 < S v 2 3 5) ↔ sem2163 v := by
  change ((v 5 + v 5 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 5 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge841 (v : Vars) : (S v 0 5 6 < S v 2 3 6) ↔ sem2165 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 17 + v 21)) ↔ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge842 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 3)) ↔ sem2167 v := by
  change ((v 28 + v 33) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge843 (v : Vars) : (S v 0 1 5 < S v 1 2 3) ↔ sem2153 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge844 (v : Vars) : (S v 0 2 5 < S v 2 2 3) ↔ sem2157 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 5 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge845 (v : Vars) : (S v 0 3 5 < S v 2 3 3) ↔ sem2159 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 5 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge846 (v : Vars) : (S v 0 2 5 = S v 3 4 5) ↔ sem8224 v := by
  change ((v 2 + v 5 + v 16) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 5 + v 16 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge847 (v : Vars) : (S v 0 3 4 < S v 0 0 2) ↔ sem3228 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge848 (v : Vars) : (S v 1 3 4 < S v 0 1 2) ↔ sem3230 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge849 (v : Vars) : (S v 2 3 4 < S v 0 2 2) ↔ sem3232 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge850 (v : Vars) : (S v 3 3 4 < S v 0 2 3) ↔ sem3234 v := by
  change ((v 18 + v 19 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge851 (v : Vars) : (S v 3 4 4 < S v 0 2 4) ↔ sem3236 v := by
  change ((v 19 + v 19 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge852 (v : Vars) : (S v 0 2 6 < S v 3 4 6) ↔ sem3237 v := by
  change ((v 2 + v 6 + v 17) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge853 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 4)) ↔ sem3239 v := by
  change ((v 28 + v 30) < (v 31 + v 32)) ↔ ((v 28 + v 30 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge854 (v : Vars) : (S v 0 3 5 = S v 2 4 5) ↔ sem8226 v := by
  change ((v 3 + v 5 + v 20) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 5 - v 15 - v 16 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge855 (v : Vars) : (S v 0 2 4 < S v 0 0 3) ↔ sem3244 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge856 (v : Vars) : (S v 1 2 4 < S v 0 1 3) ↔ sem3246 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge857 (v : Vars) : (S v 2 2 4 < S v 0 2 3) ↔ sem3248 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge858 (v : Vars) : (S v 2 3 4 < S v 0 3 3) ↔ sem3250 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge859 (v : Vars) : (S v 2 4 4 < S v 0 3 4) ↔ sem3252 v := by
  change ((v 15 + v 15 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge860 (v : Vars) : (S v 0 3 6 < S v 2 4 6) ↔ sem3253 v := by
  change ((v 3 + v 6 + v 21) < (v 15 + v 17 + v 24)) ↔ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge861 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 4)) ↔ sem3255 v := by
  change ((v 28 + v 31) < (v 30 + v 32)) ↔ ((v 28 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge862 (v : Vars) : (S v 0 4 5 = S v 2 3 5) ↔ sem8228 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge863 (v : Vars) : (S v 0 2 3 < S v 0 0 4) ↔ sem2076 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 4 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge864 (v : Vars) : (S v 1 2 3 < S v 0 1 4) ↔ sem2074 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge865 (v : Vars) : (S v 0 4 6 < S v 2 3 6) ↔ sem2085 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 17 + v 21)) ↔ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge866 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 3)) ↔ sem2087 v := by
  change ((v 28 + v 32) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge867 (v : Vars) : (S v 0 1 4 < S v 1 2 3) ↔ sem2073 v := by
  change ((v 1 + v 4 + v 10) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge868 (v : Vars) : (S v 0 2 4 < S v 2 2 3) ↔ sem2077 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 4 - v 13 - 2 * v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge869 (v : Vars) : (S v 0 3 4 < S v 2 3 3) ↔ sem2079 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 4 - 2 * v 14 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge870 (v : Vars) : (S v 0 4 4 < S v 2 3 4) ↔ sem2081 v := by
  change ((v 4 + v 4 + v 22) < (v 14 + v 15 + v 19)) ↔ ((2 * v 4 - v 14 - v 15 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge871 (v : Vars) : (S v 0 2 3 = S v 0 4 6) ↔ sem8232 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 2 + v 3 - v 4 - v 6 + v 14 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 6 + v 14 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge872 (v : Vars) : (S v 1 2 3 < S v 1 4 6) ↔ sem3259 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 12 + v 24)) ↔ ((v 8 + v 9 - v 10 - v 12 + v 14 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge873 (v : Vars) : (S v 2 2 3 < S v 2 4 6) ↔ sem3261 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 13 + 2 * v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge874 (v : Vars) : (S v 2 3 3 < S v 3 4 6) ↔ sem3263 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 14 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge875 (v : Vars) : (S v 2 3 4 < S v 4 4 6) ↔ sem3265 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge876 (v : Vars) : (S v 2 3 5 < S v 4 5 6) ↔ sem3267 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge877 (v : Vars) : (S v 2 3 6 < S v 4 6 6) ↔ sem3269 v := by
  change ((v 14 + v 17 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge878 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 6)) ↔ sem3271 v := by
  change ((v 30 + v 31) < (v 32 + v 34)) ↔ ((v 30 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge879 (v : Vars) : (S v 0 2 4 = S v 0 3 6) ↔ sem8234 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 4 - v 6 + v 15 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 6 + v 15 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge880 (v : Vars) : (S v 1 2 4 < S v 1 3 6) ↔ sem3275 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 10 - v 12 + v 15 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge881 (v : Vars) : (S v 2 2 4 < S v 2 3 6) ↔ sem3277 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge882 (v : Vars) : (S v 2 3 4 < S v 3 3 6) ↔ sem3279 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge883 (v : Vars) : (S v 2 4 4 < S v 3 4 6) ↔ sem3281 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 15 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge884 (v : Vars) : (S v 2 4 5 < S v 3 5 6) ↔ sem3283 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 16 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge885 (v : Vars) : (S v 2 4 6 < S v 3 6 6) ↔ sem3285 v := by
  change ((v 15 + v 17 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 15 + v 17 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge886 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 6)) ↔ sem3287 v := by
  change ((v 30 + v 32) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge887 (v : Vars) : (S v 0 2 6 = S v 0 3 4) ↔ sem8236 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 6 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge888 (v : Vars) : (S v 1 2 6 < S v 1 3 4) ↔ sem3291 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 12 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge889 (v : Vars) : (S v 2 2 6 < S v 2 3 4) ↔ sem3293 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge890 (v : Vars) : (S v 2 3 6 < S v 3 3 4) ↔ sem3295 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 17 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge891 (v : Vars) : (S v 2 4 6 < S v 3 4 4) ↔ sem3297 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 17 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge892 (v : Vars) : (S v 2 5 6 < S v 3 4 5) ↔ sem3299 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge893 (v : Vars) : (S v 2 6 6 < S v 3 4 6) ↔ sem3301 v := by
  change ((v 17 + v 17 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 17 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge894 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 4)) ↔ sem3303 v := by
  change ((v 30 + v 34) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge895 (v : Vars) : (S v 1 3 4 < S v 1 2 6) ↔ sem3292 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 10 + v 12 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge896 (v : Vars) : (S v 2 3 4 < S v 2 2 6) ↔ sem3294 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge897 (v : Vars) : (S v 3 3 4 < S v 2 3 6) ↔ sem3296 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge898 (v : Vars) : (S v 3 4 4 < S v 2 4 6) ↔ sem3298 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge899 (v : Vars) : (S v 3 4 5 < S v 2 5 6) ↔ sem3300 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge900 (v : Vars) : (S v 3 4 6 < S v 2 6 6) ↔ sem3302 v := by
  change ((v 19 + v 21 + v 24) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge901 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 6)) ↔ sem3304 v := by
  change ((v 31 + v 32) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge902 (v : Vars) : (S v 0 2 3 = S v 2 4 6) ↔ sem8239 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge903 (v : Vars) : (S v 1 4 6 < S v 0 1 3) ↔ sem2810 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge904 (v : Vars) : (S v 0 2 4 = S v 2 3 6) ↔ sem8241 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge905 (v : Vars) : (S v 1 3 6 < S v 0 1 4) ↔ sem2826 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge906 (v : Vars) : (S v 0 2 6 = S v 2 3 4) ↔ sem8243 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge907 (v : Vars) : (S v 1 3 4 < S v 0 1 6) ↔ sem2842 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge908 (v : Vars) : (S v 0 1 6 < S v 1 3 4) ↔ sem2841 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge909 (v : Vars) : (S v 0 2 3 = S v 3 4 6) ↔ sem8246 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge910 (v : Vars) : (S v 0 4 6 < S v 0 0 2) ↔ sem3308 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge911 (v : Vars) : (S v 1 4 6 < S v 0 1 2) ↔ sem3310 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge912 (v : Vars) : (S v 2 4 6 < S v 0 2 2) ↔ sem3312 v := by
  change ((v 15 + v 17 + v 24) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge913 (v : Vars) : (S v 0 2 4 < S v 4 4 6) ↔ sem3313 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge914 (v : Vars) : (S v 0 2 5 < S v 4 5 6) ↔ sem3315 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge915 (v : Vars) : (S v 0 2 6 < S v 4 6 6) ↔ sem3317 v := by
  change ((v 2 + v 6 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge916 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 6)) ↔ sem3319 v := by
  change ((v 28 + v 30) < (v 32 + v 34)) ↔ ((v 28 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge917 (v : Vars) : (S v 0 3 4 = S v 2 3 6) ↔ sem8248 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 4 - v 14 - v 17 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 17 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge918 (v : Vars) : (S v 0 2 6 < S v 0 0 4) ↔ sem3324 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge919 (v : Vars) : (S v 1 2 6 < S v 0 1 4) ↔ sem3326 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge920 (v : Vars) : (S v 2 2 6 < S v 0 2 4) ↔ sem3328 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge921 (v : Vars) : (S v 0 4 4 < S v 2 4 6) ↔ sem3329 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 4 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge922 (v : Vars) : (S v 0 4 5 < S v 2 5 6) ↔ sem3331 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 5 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge923 (v : Vars) : (S v 0 4 6 < S v 2 6 6) ↔ sem3333 v := by
  change ((v 4 + v 6 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 4 + v 6 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge924 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 6)) ↔ sem3335 v := by
  change ((v 28 + v 32) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge925 (v : Vars) : (S v 0 3 6 = S v 2 3 4) ↔ sem8250 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge926 (v : Vars) : (S v 0 2 4 < S v 0 0 6) ↔ sem2332 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 6 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge927 (v : Vars) : (S v 1 2 4 < S v 0 1 6) ↔ sem2330 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge928 (v : Vars) : (S v 0 4 6 < S v 2 4 4) ↔ sem2337 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 6 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge929 (v : Vars) : (S v 0 5 6 < S v 2 4 5) ↔ sem2339 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge930 (v : Vars) : (S v 0 6 6 < S v 2 4 6) ↔ sem2341 v := by
  change ((v 6 + v 6 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 6 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge931 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 4)) ↔ sem2343 v := by
  change ((v 28 + v 34) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge932 (v : Vars) : (S v 0 1 6 < S v 1 2 4) ↔ sem2329 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge933 (v : Vars) : (S v 0 2 6 < S v 2 2 4) ↔ sem2333 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 6 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge934 (v : Vars) : (S v 0 2 4 = S v 3 4 6) ↔ sem8253 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge935 (v : Vars) : (S v 0 3 6 < S v 0 0 2) ↔ sem3340 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge936 (v : Vars) : (S v 1 3 6 < S v 0 1 2) ↔ sem3342 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge937 (v : Vars) : (S v 2 3 6 < S v 0 2 2) ↔ sem3344 v := by
  change ((v 14 + v 17 + v 21) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge938 (v : Vars) : (S v 3 3 6 < S v 0 2 3) ↔ sem3346 v := by
  change ((v 18 + v 21 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge939 (v : Vars) : (S v 0 2 5 < S v 3 5 6) ↔ sem3347 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge940 (v : Vars) : (S v 0 2 6 < S v 3 6 6) ↔ sem3349 v := by
  change ((v 2 + v 6 + v 17) < (v 21 + v 21 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge941 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 6)) ↔ sem3351 v := by
  change ((v 28 + v 30) < (v 31 + v 34)) ↔ ((v 28 + v 30 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge942 (v : Vars) : (S v 0 3 4 = S v 2 4 6) ↔ sem8255 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 4 - v 15 - v 17 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge943 (v : Vars) : (S v 0 2 6 < S v 0 0 3) ↔ sem3356 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge944 (v : Vars) : (S v 1 2 6 < S v 0 1 3) ↔ sem3358 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge945 (v : Vars) : (S v 2 2 6 < S v 0 2 3) ↔ sem3360 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge946 (v : Vars) : (S v 2 3 6 < S v 0 3 3) ↔ sem3362 v := by
  change ((v 14 + v 17 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 17 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge947 (v : Vars) : (S v 0 3 5 < S v 2 5 6) ↔ sem3363 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge948 (v : Vars) : (S v 0 3 6 < S v 2 6 6) ↔ sem3365 v := by
  change ((v 3 + v 6 + v 21) < (v 17 + v 17 + v 27)) ↔ ((v 3 + v 6 - 2 * v 17 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge949 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 6)) ↔ sem3367 v := by
  change ((v 28 + v 31) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge950 (v : Vars) : (S v 0 4 6 = S v 2 3 4) ↔ sem8257 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge951 (v : Vars) : (S v 0 2 3 < S v 0 0 6) ↔ sem2220 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 6 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge952 (v : Vars) : (S v 1 2 3 < S v 0 1 6) ↔ sem2218 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 9 + v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge953 (v : Vars) : (S v 0 5 6 < S v 2 3 5) ↔ sem2227 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 16 + v 20)) ↔ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge954 (v : Vars) : (S v 0 6 6 < S v 2 3 6) ↔ sem2229 v := by
  change ((v 6 + v 6 + v 27) < (v 14 + v 17 + v 21)) ↔ ((2 * v 6 - v 14 - v 17 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge955 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 3)) ↔ sem2231 v := by
  change ((v 28 + v 34) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge956 (v : Vars) : (S v 0 1 6 < S v 1 2 3) ↔ sem2217 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 6 - v 8 - v 9 + v 12 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge957 (v : Vars) : (S v 0 2 6 < S v 2 2 3) ↔ sem2221 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 6 - v 13 - 2 * v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge958 (v : Vars) : (S v 0 3 6 < S v 2 3 3) ↔ sem2223 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 6 - 2 * v 14 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge959 (v : Vars) : (S v 0 2 6 = S v 3 4 6) ↔ sem8260 v := by
  change ((v 2 + v 6 + v 17) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34327199744
