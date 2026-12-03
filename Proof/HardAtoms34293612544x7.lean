module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge840 (v : Vars) : (S v 0 2 5 < S v 5 5 6) ↔ sem3299 v := by
  change ((v 2 + v 5 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge841 (v : Vars) : (S v 0 2 6 < S v 5 6 6) ↔ sem3301 v := by
  change ((v 2 + v 6 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge842 (v : Vars) : ((L v 0 + L v 2) < (L v 5 + L v 6)) ↔ sem3303 v := by
  change ((v 28 + v 30) < (v 33 + v 34)) ↔ ((v 28 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge843 (v : Vars) : (S v 0 3 5 = S v 2 3 6) ↔ sem8195 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge844 (v : Vars) : (S v 0 2 6 < S v 0 0 5) ↔ sem3308 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 + 2 * v 5 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge845 (v : Vars) : (S v 1 2 6 < S v 0 1 5) ↔ sem3310 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge846 (v : Vars) : (S v 2 2 6 < S v 0 2 5) ↔ sem3312 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge847 (v : Vars) : (S v 0 4 5 < S v 2 4 6) ↔ sem3313 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 4 + v 5 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge848 (v : Vars) : (S v 0 5 5 < S v 2 5 6) ↔ sem3315 v := by
  change ((v 5 + v 5 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 5 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge849 (v : Vars) : (S v 0 5 6 < S v 2 6 6) ↔ sem3317 v := by
  change ((v 5 + v 6 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 5 + v 6 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge850 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 6)) ↔ sem3319 v := by
  change ((v 28 + v 33) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge851 (v : Vars) : (S v 0 3 6 = S v 2 3 5) ↔ sem8197 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge852 (v : Vars) : (S v 0 2 5 < S v 0 0 6) ↔ sem2380 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 5 + 2 * v 6 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge853 (v : Vars) : (S v 1 2 5 < S v 0 1 6) ↔ sem2378 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge854 (v : Vars) : (S v 2 2 5 < S v 0 2 6) ↔ sem2382 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge855 (v : Vars) : (S v 0 4 6 < S v 2 4 5) ↔ sem2385 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge856 (v : Vars) : (S v 0 5 6 < S v 2 5 5) ↔ sem2387 v := by
  change ((v 5 + v 6 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 5 + v 6 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge857 (v : Vars) : (S v 0 6 6 < S v 2 5 6) ↔ sem2389 v := by
  change ((v 6 + v 6 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 6 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge858 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 5)) ↔ sem2391 v := by
  change ((v 28 + v 34) < (v 30 + v 33)) ↔ ((v 28 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge859 (v : Vars) : (S v 0 0 6 < S v 0 2 5) ↔ sem2379 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 5 + v 16)) ↔ ((v 0 - v 2 - v 5 + 2 * v 6 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge860 (v : Vars) : (S v 0 1 6 < S v 1 2 5) ↔ sem2377 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge861 (v : Vars) : (S v 0 2 6 < S v 2 2 5) ↔ sem2381 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 2 + v 6 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge862 (v : Vars) : (S v 2 4 5 < S v 0 4 6) ↔ sem2386 v := by
  change ((v 15 + v 16 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge863 (v : Vars) : (S v 2 5 5 < S v 0 5 6) ↔ sem2388 v := by
  change ((v 16 + v 16 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge864 (v : Vars) : (S v 2 5 6 < S v 0 6 6) ↔ sem2390 v := by
  change ((v 16 + v 17 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge865 (v : Vars) : ((L v 2 + L v 5) < (L v 0 + L v 6)) ↔ sem2392 v := by
  change ((v 30 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge866 (v : Vars) : (S v 0 2 5 = S v 3 5 6) ↔ sem8200 v := by
  change ((v 2 + v 5 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge867 (v : Vars) : (S v 3 4 6 < S v 0 2 4) ↔ sem3210 v := by
  change ((v 19 + v 21 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge868 (v : Vars) : (S v 0 3 5 = S v 2 5 6) ↔ sem8202 v := by
  change ((v 3 + v 5 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge869 (v : Vars) : (S v 2 4 6 < S v 0 3 4) ↔ sem3226 v := by
  change ((v 15 + v 17 + v 24) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge870 (v : Vars) : (S v 0 5 6 = S v 2 3 5) ↔ sem8204 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge871 (v : Vars) : (S v 2 3 4 < S v 0 4 6) ↔ sem2226 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge872 (v : Vars) : (S v 0 4 6 < S v 2 3 4) ↔ sem2225 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge873 (v : Vars) : (S v 0 2 6 = S v 3 5 6) ↔ sem8207 v := by
  change ((v 2 + v 6 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge874 (v : Vars) : (S v 3 4 5 < S v 0 2 4) ↔ sem3066 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge875 (v : Vars) : (S v 3 5 5 < S v 0 2 5) ↔ sem3076 v := by
  change ((v 20 + v 20 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge876 (v : Vars) : (S v 0 3 6 = S v 2 5 6) ↔ sem8209 v := by
  change ((v 3 + v 6 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge877 (v : Vars) : (S v 2 4 5 < S v 0 3 4) ↔ sem3082 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge878 (v : Vars) : (S v 2 5 5 < S v 0 3 5) ↔ sem3092 v := by
  change ((v 16 + v 16 + v 25) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge879 (v : Vars) : (S v 0 5 6 = S v 2 3 6) ↔ sem8211 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge880 (v : Vars) : (S v 2 3 4 < S v 0 4 5) ↔ sem2162 v := by
  change ((v 14 + v 15 + v 19) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge881 (v : Vars) : (S v 0 4 5 < S v 2 3 4) ↔ sem2161 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge882 (v : Vars) : (S v 0 2 4 = S v 0 5 6) ↔ sem8215 v := by
  change ((v 2 + v 4 + v 15) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 2 + v 4 - v 5 - v 6 + v 15 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 5 - v 6 + v 15 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge883 (v : Vars) : (S v 1 2 4 < S v 1 5 6) ↔ sem3323 v := by
  change ((v 8 + v 10 + v 15) < (v 11 + v 12 + v 26)) ↔ ((v 8 + v 10 - v 11 - v 12 + v 15 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge884 (v : Vars) : (S v 2 2 4 < S v 2 5 6) ↔ sem3325 v := by
  change ((v 13 + v 15 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge885 (v : Vars) : (S v 2 3 4 < S v 3 5 6) ↔ sem3327 v := by
  change ((v 14 + v 15 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge886 (v : Vars) : (S v 2 4 4 < S v 4 5 6) ↔ sem3329 v := by
  change ((v 15 + v 15 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 15 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge887 (v : Vars) : (S v 2 4 5 < S v 5 5 6) ↔ sem3331 v := by
  change ((v 15 + v 16 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 15 + v 16 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge888 (v : Vars) : (S v 2 4 6 < S v 5 6 6) ↔ sem3333 v := by
  change ((v 15 + v 17 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 15 + v 17 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge889 (v : Vars) : ((L v 2 + L v 4) < (L v 5 + L v 6)) ↔ sem3335 v := by
  change ((v 30 + v 32) < (v 33 + v 34)) ↔ ((v 30 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge890 (v : Vars) : (S v 0 2 5 = S v 0 4 6) ↔ sem8217 v := by
  change ((v 2 + v 5 + v 16) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 2 - v 4 + v 5 - v 6 + v 16 - v 24) < 0) ∧ ¬ (0 < (v 2 - v 4 + v 5 - v 6 + v 16 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge891 (v : Vars) : (S v 1 2 5 < S v 1 4 6) ↔ sem3339 v := by
  change ((v 8 + v 11 + v 16) < (v 10 + v 12 + v 24)) ↔ ((v 8 - v 10 + v 11 - v 12 + v 16 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge892 (v : Vars) : (S v 2 2 5 < S v 2 4 6) ↔ sem3341 v := by
  change ((v 13 + v 16 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 13 - v 15 + 2 * v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge893 (v : Vars) : (S v 2 3 5 < S v 3 4 6) ↔ sem3343 v := by
  change ((v 14 + v 16 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 14 + v 16 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge894 (v : Vars) : (S v 2 4 5 < S v 4 4 6) ↔ sem3345 v := by
  change ((v 15 + v 16 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 15 + v 16 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge895 (v : Vars) : (S v 2 5 5 < S v 4 5 6) ↔ sem3347 v := by
  change ((v 16 + v 16 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 16 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge896 (v : Vars) : (S v 2 5 6 < S v 4 6 6) ↔ sem3349 v := by
  change ((v 16 + v 17 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 16 + v 17 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge897 (v : Vars) : ((L v 2 + L v 5) < (L v 4 + L v 6)) ↔ sem3351 v := by
  change ((v 30 + v 33) < (v 32 + v 34)) ↔ ((v 30 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge898 (v : Vars) : (S v 0 2 6 = S v 0 4 5) ↔ sem8219 v := by
  change ((v 2 + v 6 + v 17) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge899 (v : Vars) : (S v 1 2 6 < S v 1 4 5) ↔ sem3355 v := by
  change ((v 8 + v 12 + v 17) < (v 10 + v 11 + v 23)) ↔ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge900 (v : Vars) : (S v 2 2 6 < S v 2 4 5) ↔ sem3357 v := by
  change ((v 13 + v 17 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 13 - v 15 - v 16 + 2 * v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge901 (v : Vars) : (S v 2 3 6 < S v 3 4 5) ↔ sem3359 v := by
  change ((v 14 + v 17 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge902 (v : Vars) : (S v 2 4 6 < S v 4 4 5) ↔ sem3361 v := by
  change ((v 15 + v 17 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 15 + v 17 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge903 (v : Vars) : (S v 2 5 6 < S v 4 5 5) ↔ sem3363 v := by
  change ((v 16 + v 17 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 16 + v 17 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge904 (v : Vars) : (S v 2 6 6 < S v 4 5 6) ↔ sem3365 v := by
  change ((v 17 + v 17 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 17 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge905 (v : Vars) : ((L v 2 + L v 6) < (L v 4 + L v 5)) ↔ sem3367 v := by
  change ((v 30 + v 34) < (v 32 + v 33)) ↔ ((v 30 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge906 (v : Vars) : (S v 1 4 5 < S v 1 2 6) ↔ sem3356 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge907 (v : Vars) : (S v 2 4 5 < S v 2 2 6) ↔ sem3358 v := by
  change ((v 15 + v 16 + v 23) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 15 - v 16 + 2 * v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge908 (v : Vars) : (S v 3 4 5 < S v 2 3 6) ↔ sem3360 v := by
  change ((v 19 + v 20 + v 23) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge909 (v : Vars) : (S v 4 4 5 < S v 2 4 6) ↔ sem3362 v := by
  change ((v 22 + v 23 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge910 (v : Vars) : (S v 4 5 5 < S v 2 5 6) ↔ sem3364 v := by
  change ((v 23 + v 23 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge911 (v : Vars) : (S v 4 5 6 < S v 2 6 6) ↔ sem3366 v := by
  change ((v 23 + v 24 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge912 (v : Vars) : ((L v 4 + L v 5) < (L v 2 + L v 6)) ↔ sem3368 v := by
  change ((v 32 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge913 (v : Vars) : (S v 0 2 4 = S v 2 5 6) ↔ sem8222 v := by
  change ((v 2 + v 4 + v 15) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge914 (v : Vars) : (S v 1 5 6 < S v 0 1 4) ↔ sem2938 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge915 (v : Vars) : (S v 0 2 5 = S v 2 4 6) ↔ sem8224 v := by
  change ((v 2 + v 5 + v 16) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 2 + v 5 - v 15 + v 16 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 15 + v 16 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge916 (v : Vars) : (S v 1 4 6 < S v 0 1 5) ↔ sem2954 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 10 + v 11 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge917 (v : Vars) : (S v 0 2 6 = S v 2 4 5) ↔ sem8226 v := by
  change ((v 2 + v 6 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge918 (v : Vars) : (S v 1 4 5 < S v 0 1 6) ↔ sem2970 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge919 (v : Vars) : (S v 0 1 6 < S v 1 4 5) ↔ sem2969 v := by
  change ((v 1 + v 6 + v 12) < (v 10 + v 11 + v 23)) ↔ ((v 1 + v 6 - v 10 - v 11 + v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge920 (v : Vars) : (S v 0 2 4 = S v 4 5 6) ↔ sem8229 v := by
  change ((v 2 + v 4 + v 15) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 2 + v 4 + v 15 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge921 (v : Vars) : (S v 3 5 6 < S v 0 2 3) ↔ sem3290 v := by
  change ((v 20 + v 21 + v 26) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge922 (v : Vars) : (S v 0 4 5 = S v 2 4 6) ↔ sem8231 v := by
  change ((v 4 + v 5 + v 23) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 4 + v 5 - v 15 - v 17 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 15 - v 17 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge923 (v : Vars) : (S v 2 3 6 < S v 0 3 5) ↔ sem3306 v := by
  change ((v 14 + v 17 + v 21) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 17 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge924 (v : Vars) : (S v 0 4 6 = S v 2 4 5) ↔ sem8233 v := by
  change ((v 4 + v 6 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge925 (v : Vars) : (S v 2 3 5 < S v 0 3 6) ↔ sem2384 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge926 (v : Vars) : (S v 0 3 6 < S v 2 3 5) ↔ sem2383 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge927 (v : Vars) : (S v 0 2 5 = S v 4 5 6) ↔ sem8236 v := by
  change ((v 2 + v 5 + v 16) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 2 + v 5 + v 16 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge928 (v : Vars) : (S v 3 4 6 < S v 0 2 3) ↔ sem3178 v := by
  change ((v 19 + v 21 + v 24) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge929 (v : Vars) : (S v 4 4 6 < S v 0 2 4) ↔ sem3186 v := by
  change ((v 22 + v 24 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge930 (v : Vars) : (S v 0 4 5 = S v 2 5 6) ↔ sem8238 v := by
  change ((v 4 + v 5 + v 23) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 4 + v 5 - v 16 - v 17 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 16 - v 17 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge931 (v : Vars) : (S v 2 3 6 < S v 0 3 4) ↔ sem3194 v := by
  change ((v 14 + v 17 + v 21) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 14 - v 17 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge932 (v : Vars) : (S v 2 4 6 < S v 0 4 4) ↔ sem3202 v := by
  change ((v 15 + v 17 + v 24) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 15 - v 17 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge933 (v : Vars) : (S v 0 5 6 = S v 2 4 5) ↔ sem8240 v := by
  change ((v 5 + v 6 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge934 (v : Vars) : (S v 2 3 4 < S v 0 3 6) ↔ sem2336 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge935 (v : Vars) : (S v 0 3 6 < S v 2 3 4) ↔ sem2335 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge936 (v : Vars) : (S v 0 2 6 = S v 4 5 6) ↔ sem8243 v := by
  change ((v 2 + v 6 + v 17) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 2 + v 6 + v 17 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge937 (v : Vars) : (S v 3 4 5 < S v 0 2 3) ↔ sem3034 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge938 (v : Vars) : (S v 4 4 5 < S v 0 2 4) ↔ sem3042 v := by
  change ((v 22 + v 23 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge939 (v : Vars) : (S v 4 5 5 < S v 0 2 5) ↔ sem3044 v := by
  change ((v 23 + v 23 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge940 (v : Vars) : (S v 0 4 6 = S v 2 5 6) ↔ sem8245 v := by
  change ((v 4 + v 6 + v 24) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 4 + v 6 - v 16 - v 17 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 16 - v 17 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge941 (v : Vars) : (S v 2 3 5 < S v 0 3 4) ↔ sem3050 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 14 - v 16 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge942 (v : Vars) : (S v 2 4 5 < S v 0 4 4) ↔ sem3058 v := by
  change ((v 15 + v 16 + v 23) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 15 - v 16 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge943 (v : Vars) : (S v 2 5 5 < S v 0 4 5) ↔ sem3060 v := by
  change ((v 16 + v 16 + v 25) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 16 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge944 (v : Vars) : (S v 0 5 6 = S v 2 4 6) ↔ sem8247 v := by
  change ((v 5 + v 6 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge945 (v : Vars) : (S v 0 3 5 < S v 2 3 4) ↔ sem2287 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 15 + v 19)) ↔ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge946 (v : Vars) : (S v 0 3 6 = S v 0 4 5) ↔ sem8251 v := by
  change ((v 3 + v 6 + v 21) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 3 - v 4 - v 5 + v 6 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge947 (v : Vars) : (S v 1 3 6 < S v 1 4 5) ↔ sem3371 v := by
  change ((v 9 + v 12 + v 21) < (v 10 + v 11 + v 23)) ↔ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge948 (v : Vars) : (S v 2 3 6 < S v 2 4 5) ↔ sem3373 v := by
  change ((v 14 + v 17 + v 21) < (v 15 + v 16 + v 23)) ↔ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge949 (v : Vars) : (S v 3 3 6 < S v 3 4 5) ↔ sem3375 v := by
  change ((v 18 + v 21 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 18 - v 19 - v 20 + 2 * v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge950 (v : Vars) : (S v 3 4 6 < S v 4 4 5) ↔ sem3377 v := by
  change ((v 19 + v 21 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 19 + v 21 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge951 (v : Vars) : (S v 3 5 6 < S v 4 5 5) ↔ sem3379 v := by
  change ((v 20 + v 21 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 20 + v 21 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge952 (v : Vars) : (S v 3 6 6 < S v 4 5 6) ↔ sem3381 v := by
  change ((v 21 + v 21 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 21 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge953 (v : Vars) : ((L v 3 + L v 6) < (L v 4 + L v 5)) ↔ sem3383 v := by
  change ((v 31 + v 34) < (v 32 + v 33)) ↔ ((v 31 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge954 (v : Vars) : (S v 0 3 6 = S v 3 4 5) ↔ sem8253 v := by
  change ((v 3 + v 6 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge955 (v : Vars) : (S v 0 4 6 = S v 3 4 5) ↔ sem8255 v := by
  change ((v 4 + v 6 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge956 (v : Vars) : (S v 2 3 5 < S v 0 2 6) ↔ sem2846 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge957 (v : Vars) : (S v 0 5 6 = S v 3 4 5) ↔ sem8257 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge958 (v : Vars) : (S v 0 5 6 = S v 3 4 6) ↔ sem8259 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge959 (v : Vars) : (S v 1 2 3 = S v 1 4 5) ↔ sem8262 v := by
  change ((v 8 + v 9 + v 14) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 8 + v 9 - v 10 - v 11 + v 14 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 9 - v 10 - v 11 + v 14 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34293612544
