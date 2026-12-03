module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge840 (v : Vars) : (S v 0 2 6 = S v 0 3 5) ↔ sem8272 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge841 (v : Vars) : (S v 1 2 6 < S v 1 3 5) ↔ sem3403 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge842 (v : Vars) : (S v 2 2 6 < S v 2 3 5) ↔ sem3405 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 - v 16 + 2 * v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge843 (v : Vars) : (S v 2 3 6 < S v 3 3 5) ↔ sem3407 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 17 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge844 (v : Vars) : (S v 2 4 6 < S v 3 4 5) ↔ sem3409 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge845 (v : Vars) : (S v 2 5 6 < S v 3 5 5) ↔ sem3411 v := by
  change ((v 16 + v 17 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 16 + v 17 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge846 (v : Vars) : (S v 2 6 6 < S v 3 5 6) ↔ sem3413 v := by
  change ((v 17 + v 17 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 17 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge847 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 5)) ↔ sem3415 v := by
  change ((v 30 + v 34) < (v 31 + v 33)) ↔ ((v 30 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge848 (v : Vars) : (S v 1 3 5 < S v 1 2 6) ↔ sem3404 v := by
  change ((v 9 + v 11 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge849 (v : Vars) : (S v 2 3 5 < S v 2 2 6) ↔ sem3406 v := by
  change ((v 14 + v 16 + v 20) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 16 + 2 * v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge850 (v : Vars) : (S v 3 3 5 < S v 2 3 6) ↔ sem3408 v := by
  change ((v 18 + v 20 + v 20) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge851 (v : Vars) : (S v 3 4 5 < S v 2 4 6) ↔ sem3410 v := by
  change ((v 19 + v 20 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge852 (v : Vars) : (S v 3 5 5 < S v 2 5 6) ↔ sem3412 v := by
  change ((v 20 + v 20 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge853 (v : Vars) : (S v 3 5 6 < S v 2 6 6) ↔ sem3414 v := by
  change ((v 20 + v 21 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge854 (v : Vars) : ((L v 3 + L v 5) < (L v 2 + L v 6)) ↔ sem3416 v := by
  change ((v 31 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge855 (v : Vars) : (S v 0 2 3 = S v 2 5 6) ↔ sem8275 v := by
  change ((v 2 + v 3 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge856 (v : Vars) : (S v 0 5 6 < S v 0 0 3) ↔ sem2972 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge857 (v : Vars) : (S v 1 5 6 < S v 0 1 3) ↔ sem2970 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge858 (v : Vars) : (S v 0 3 3 < S v 3 5 6) ↔ sem2975 v := by
  change ((v 3 + v 3 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 3 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge859 (v : Vars) : (S v 0 3 4 < S v 4 5 6) ↔ sem2977 v := by
  change ((v 3 + v 4 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge860 (v : Vars) : (S v 0 3 5 < S v 5 5 6) ↔ sem2979 v := by
  change ((v 3 + v 5 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge861 (v : Vars) : (S v 0 3 6 < S v 5 6 6) ↔ sem2981 v := by
  change ((v 3 + v 6 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge862 (v : Vars) : ((L v 0 + L v 3) < (L v 5 + L v 6)) ↔ sem2983 v := by
  change ((v 28 + v 31) < (v 33 + v 34)) ↔ ((v 28 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge863 (v : Vars) : (S v 0 2 5 = S v 2 3 6) ↔ sem8277 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 5 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge864 (v : Vars) : (S v 0 3 6 < S v 0 0 5) ↔ sem2988 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 + 2 * v 5 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge865 (v : Vars) : (S v 1 3 6 < S v 0 1 5) ↔ sem2986 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 + v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge866 (v : Vars) : (S v 0 3 5 < S v 3 3 6) ↔ sem2991 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 5 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge867 (v : Vars) : (S v 0 4 5 < S v 3 4 6) ↔ sem2993 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 4 + v 5 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge868 (v : Vars) : (S v 0 5 5 < S v 3 5 6) ↔ sem2995 v := by
  change ((v 5 + v 5 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 5 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge869 (v : Vars) : (S v 0 5 6 < S v 3 6 6) ↔ sem2997 v := by
  change ((v 5 + v 6 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 5 + v 6 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge870 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 6)) ↔ sem2999 v := by
  change ((v 28 + v 33) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge871 (v : Vars) : (S v 0 2 6 = S v 2 3 5) ↔ sem8279 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 6 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge872 (v : Vars) : (S v 0 3 5 < S v 0 0 6) ↔ sem3004 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 5 + 2 * v 6 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge873 (v : Vars) : (S v 1 3 5 < S v 0 1 6) ↔ sem3002 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 11 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge874 (v : Vars) : (S v 0 3 6 < S v 3 3 5) ↔ sem3007 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 6 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge875 (v : Vars) : (S v 0 4 6 < S v 3 4 5) ↔ sem3009 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge876 (v : Vars) : (S v 0 5 6 < S v 3 5 5) ↔ sem3011 v := by
  change ((v 5 + v 6 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 5 + v 6 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge877 (v : Vars) : (S v 0 6 6 < S v 3 5 6) ↔ sem3013 v := by
  change ((v 6 + v 6 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 6 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge878 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 5)) ↔ sem3015 v := by
  change ((v 28 + v 34) < (v 31 + v 33)) ↔ ((v 28 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge879 (v : Vars) : (S v 0 0 6 < S v 0 3 5) ↔ sem3003 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 5 + v 20)) ↔ ((v 0 - v 3 - v 5 + 2 * v 6 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge880 (v : Vars) : (S v 0 1 6 < S v 1 3 5) ↔ sem3001 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 11 + v 20)) ↔ ((v 1 + v 6 - v 9 - v 11 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge881 (v : Vars) : (S v 3 3 5 < S v 0 3 6) ↔ sem3008 v := by
  change ((v 18 + v 20 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge882 (v : Vars) : (S v 3 4 5 < S v 0 4 6) ↔ sem3010 v := by
  change ((v 19 + v 20 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge883 (v : Vars) : (S v 3 5 5 < S v 0 5 6) ↔ sem3012 v := by
  change ((v 20 + v 20 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge884 (v : Vars) : (S v 3 5 6 < S v 0 6 6) ↔ sem3014 v := by
  change ((v 20 + v 21 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge885 (v : Vars) : ((L v 3 + L v 5) < (L v 0 + L v 6)) ↔ sem3016 v := by
  change ((v 31 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge886 (v : Vars) : (S v 0 2 3 = S v 3 5 6) ↔ sem8282 v := by
  change ((v 2 + v 3 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge887 (v : Vars) : (S v 1 5 6 < S v 0 1 2) ↔ sem2410 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge888 (v : Vars) : (S v 2 5 6 < S v 0 2 2) ↔ sem2414 v := by
  change ((v 16 + v 17 + v 26) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge889 (v : Vars) : (S v 0 3 5 = S v 2 3 6) ↔ sem8284 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge890 (v : Vars) : (S v 1 2 6 < S v 0 1 5) ↔ sem2426 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge891 (v : Vars) : (S v 2 2 6 < S v 0 2 5) ↔ sem2430 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge892 (v : Vars) : (S v 0 3 6 = S v 2 3 5) ↔ sem8286 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge893 (v : Vars) : (S v 1 2 5 < S v 0 1 6) ↔ sem2442 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge894 (v : Vars) : (S v 0 1 6 < S v 1 2 5) ↔ sem2441 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge895 (v : Vars) : (S v 0 2 5 = S v 3 5 6) ↔ sem8289 v := by
  change ((v 2 + v 5 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge896 (v : Vars) : (S v 3 4 6 < S v 0 2 4) ↔ sem3338 v := by
  change ((v 19 + v 21 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge897 (v : Vars) : (S v 0 3 5 = S v 2 5 6) ↔ sem8291 v := by
  change ((v 3 + v 5 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge898 (v : Vars) : (S v 2 4 6 < S v 0 3 4) ↔ sem3354 v := by
  change ((v 15 + v 17 + v 24) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge899 (v : Vars) : (S v 0 5 6 = S v 2 3 5) ↔ sem8293 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge900 (v : Vars) : (S v 0 4 6 < S v 2 3 4) ↔ sem2225 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge901 (v : Vars) : (S v 0 2 6 = S v 3 5 6) ↔ sem8296 v := by
  change ((v 2 + v 6 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge902 (v : Vars) : (S v 3 4 5 < S v 0 2 4) ↔ sem3194 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge903 (v : Vars) : (S v 3 5 5 < S v 0 2 5) ↔ sem3204 v := by
  change ((v 20 + v 20 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge904 (v : Vars) : (S v 0 3 6 = S v 2 5 6) ↔ sem8298 v := by
  change ((v 3 + v 6 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge905 (v : Vars) : (S v 2 4 5 < S v 0 3 4) ↔ sem3210 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge906 (v : Vars) : (S v 2 5 5 < S v 0 3 5) ↔ sem3220 v := by
  change ((v 16 + v 16 + v 25) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge907 (v : Vars) : (S v 0 5 6 = S v 2 3 6) ↔ sem8300 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge908 (v : Vars) : (S v 0 4 5 < S v 2 3 4) ↔ sem2161 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge909 (v : Vars) : (S v 0 3 6 = S v 0 4 5) ↔ sem8340 v := by
  change ((v 3 + v 6 + v 21) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 3 - v 4 - v 5 + v 6 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge910 (v : Vars) : (S v 1 3 6 < S v 1 4 5) ↔ sem3467 v := by
  change ((v 9 + v 12 + v 21) < (v 10 + v 11 + v 23)) ↔ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge911 (v : Vars) : (S v 2 3 6 < S v 2 4 5) ↔ sem3469 v := by
  change ((v 14 + v 17 + v 21) < (v 15 + v 16 + v 23)) ↔ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge912 (v : Vars) : (S v 3 3 6 < S v 3 4 5) ↔ sem3471 v := by
  change ((v 18 + v 21 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 18 - v 19 - v 20 + 2 * v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge913 (v : Vars) : (S v 3 4 6 < S v 4 4 5) ↔ sem3473 v := by
  change ((v 19 + v 21 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 19 + v 21 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge914 (v : Vars) : (S v 3 5 6 < S v 4 5 5) ↔ sem3475 v := by
  change ((v 20 + v 21 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 20 + v 21 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge915 (v : Vars) : (S v 3 6 6 < S v 4 5 6) ↔ sem3477 v := by
  change ((v 21 + v 21 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 21 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge916 (v : Vars) : ((L v 3 + L v 6) < (L v 4 + L v 5)) ↔ sem3479 v := by
  change ((v 31 + v 34) < (v 32 + v 33)) ↔ ((v 31 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge917 (v : Vars) : (S v 0 3 6 = S v 3 4 5) ↔ sem8342 v := by
  change ((v 3 + v 6 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge918 (v : Vars) : (S v 0 4 5 < S v 0 0 6) ↔ sem3100 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 4 - v 5 + 2 * v 6 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge919 (v : Vars) : (S v 1 4 5 < S v 0 1 6) ↔ sem3098 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge920 (v : Vars) : (S v 2 4 5 < S v 0 2 6) ↔ sem3102 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge921 (v : Vars) : (S v 0 4 6 < S v 4 4 5) ↔ sem3105 v := by
  change ((v 4 + v 6 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 4 + v 6 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge922 (v : Vars) : (S v 0 5 6 < S v 4 5 5) ↔ sem3107 v := by
  change ((v 5 + v 6 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 5 + v 6 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge923 (v : Vars) : (S v 0 6 6 < S v 4 5 6) ↔ sem3109 v := by
  change ((v 6 + v 6 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 6 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge924 (v : Vars) : ((L v 0 + L v 6) < (L v 4 + L v 5)) ↔ sem3111 v := by
  change ((v 28 + v 34) < (v 32 + v 33)) ↔ ((v 28 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge925 (v : Vars) : (S v 0 4 6 = S v 3 4 5) ↔ sem8344 v := by
  change ((v 4 + v 6 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 4 + v 6 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge926 (v : Vars) : (S v 2 3 5 < S v 0 2 6) ↔ sem3006 v := by
  change ((v 14 + v 16 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge927 (v : Vars) : (S v 0 5 6 = S v 3 4 5) ↔ sem8346 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge928 (v : Vars) : (S v 0 5 6 = S v 3 4 6) ↔ sem8348 v := by
  change ((v 5 + v 6 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge929 (v : Vars) : (S v 1 3 6 = S v 1 4 5) ↔ sem8495 v := by
  change ((v 9 + v 12 + v 21) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge930 (v : Vars) : (S v 0 4 5 < S v 0 3 6) ↔ sem3466 v := by
  change ((v 4 + v 5 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge931 (v : Vars) : (S v 1 3 6 = S v 3 4 5) ↔ sem8497 v := by
  change ((v 9 + v 12 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge932 (v : Vars) : (S v 0 4 5 < S v 0 1 6) ↔ sem3050 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge933 (v : Vars) : (S v 1 4 5 < S v 1 1 6) ↔ sem3052 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 10 - v 11 + 2 * v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge934 (v : Vars) : (S v 2 4 5 < S v 1 2 6) ↔ sem3054 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge935 (v : Vars) : (S v 1 4 6 < S v 4 4 5) ↔ sem3057 v := by
  change ((v 10 + v 12 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 10 + v 12 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge936 (v : Vars) : (S v 1 5 6 < S v 4 5 5) ↔ sem3059 v := by
  change ((v 11 + v 12 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 11 + v 12 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge937 (v : Vars) : (S v 1 6 6 < S v 4 5 6) ↔ sem3061 v := by
  change ((v 12 + v 12 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 12 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge938 (v : Vars) : ((L v 1 + L v 6) < (L v 4 + L v 5)) ↔ sem3063 v := by
  change ((v 29 + v 34) < (v 32 + v 33)) ↔ ((v 29 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge939 (v : Vars) : (S v 1 4 6 = S v 3 4 5) ↔ sem8499 v := by
  change ((v 10 + v 12 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 10 + v 12 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge940 (v : Vars) : (S v 0 3 5 < S v 0 1 6) ↔ sem2954 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 5 + v 6 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge941 (v : Vars) : (S v 1 3 5 < S v 1 1 6) ↔ sem2956 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 11 + 2 * v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge942 (v : Vars) : (S v 2 3 5 < S v 1 2 6) ↔ sem2958 v := by
  change ((v 14 + v 16 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 16 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge943 (v : Vars) : (S v 3 3 5 < S v 1 3 6) ↔ sem2960 v := by
  change ((v 18 + v 20 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge944 (v : Vars) : (S v 1 5 6 < S v 3 5 5) ↔ sem2963 v := by
  change ((v 11 + v 12 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 11 + v 12 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge945 (v : Vars) : (S v 1 6 6 < S v 3 5 6) ↔ sem2965 v := by
  change ((v 12 + v 12 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 12 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge946 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 5)) ↔ sem2967 v := by
  change ((v 29 + v 34) < (v 31 + v 33)) ↔ ((v 29 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge947 (v : Vars) : (S v 1 5 6 = S v 3 4 5) ↔ sem8501 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge948 (v : Vars) : (S v 0 3 4 < S v 0 1 6) ↔ sem2794 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge949 (v : Vars) : (S v 1 5 6 = S v 3 4 6) ↔ sem8503 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge950 (v : Vars) : (S v 0 3 4 < S v 0 1 5) ↔ sem2602 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge951 (v : Vars) : (S v 2 3 6 = S v 2 4 5) ↔ sem8506 v := by
  change ((v 14 + v 17 + v 21) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 - v 15 - v 16 + v 17 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge952 (v : Vars) : (S v 1 4 5 < S v 1 3 6) ↔ sem3468 v := by
  change ((v 10 + v 11 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge953 (v : Vars) : (S v 2 3 6 = S v 3 4 5) ↔ sem8508 v := by
  change ((v 14 + v 17 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge954 (v : Vars) : (S v 0 4 5 < S v 0 2 6) ↔ sem3450 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge955 (v : Vars) : (S v 1 4 5 < S v 1 2 6) ↔ sem3452 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge956 (v : Vars) : (S v 2 4 5 < S v 2 2 6) ↔ sem3454 v := by
  change ((v 15 + v 16 + v 23) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 15 - v 16 + 2 * v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge957 (v : Vars) : (S v 2 4 6 < S v 4 4 5) ↔ sem3457 v := by
  change ((v 15 + v 17 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 15 + v 17 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge958 (v : Vars) : (S v 2 5 6 < S v 4 5 5) ↔ sem3459 v := by
  change ((v 16 + v 17 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 16 + v 17 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge959 (v : Vars) : (S v 2 6 6 < S v 4 5 6) ↔ sem3461 v := by
  change ((v 17 + v 17 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 17 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
