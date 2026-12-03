module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge960 (v : Vars) : (S v 3 4 5 < S v 0 2 5) ↔ sem3226 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge961 (v : Vars) : (S v 0 3 6 = S v 2 4 6) ↔ sem8262 v := by
  change ((v 3 + v 6 + v 21) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 15 - v 17 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge962 (v : Vars) : (S v 2 4 5 < S v 0 3 5) ↔ sem3242 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge963 (v : Vars) : (S v 0 4 6 = S v 2 3 6) ↔ sem8264 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge964 (v : Vars) : (S v 0 4 5 < S v 2 3 5) ↔ sem2083 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 16 + v 20)) ↔ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge965 (v : Vars) : (S v 0 2 3 = S v 0 5 6) ↔ sem8268 v := by
  change ((v 2 + v 3 + v 14) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 2 + v 3 - v 5 - v 6 + v 14 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 5 - v 6 + v 14 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge966 (v : Vars) : (S v 1 2 3 < S v 1 5 6) ↔ sem3371 v := by
  change ((v 8 + v 9 + v 14) < (v 11 + v 12 + v 26)) ↔ ((v 8 + v 9 - v 11 - v 12 + v 14 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge967 (v : Vars) : (S v 2 2 3 < S v 2 5 6) ↔ sem3373 v := by
  change ((v 13 + v 14 + v 14) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 14 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge968 (v : Vars) : (S v 2 3 3 < S v 3 5 6) ↔ sem3375 v := by
  change ((v 14 + v 14 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 14 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge969 (v : Vars) : (S v 2 3 4 < S v 4 5 6) ↔ sem3377 v := by
  change ((v 14 + v 15 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge970 (v : Vars) : (S v 2 3 5 < S v 5 5 6) ↔ sem3379 v := by
  change ((v 14 + v 16 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge971 (v : Vars) : (S v 2 3 6 < S v 5 6 6) ↔ sem3381 v := by
  change ((v 14 + v 17 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge972 (v : Vars) : ((L v 2 + L v 3) < (L v 5 + L v 6)) ↔ sem3383 v := by
  change ((v 30 + v 31) < (v 33 + v 34)) ↔ ((v 30 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge973 (v : Vars) : (S v 0 2 5 = S v 0 3 6) ↔ sem8270 v := by
  change ((v 2 + v 5 + v 16) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 5 - v 6 + v 16 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 5 - v 6 + v 16 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge974 (v : Vars) : (S v 1 2 5 < S v 1 3 6) ↔ sem3387 v := by
  change ((v 8 + v 11 + v 16) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 11 - v 12 + v 16 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge975 (v : Vars) : (S v 2 2 5 < S v 2 3 6) ↔ sem3389 v := by
  change ((v 13 + v 16 + v 16) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 16 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge976 (v : Vars) : (S v 2 3 5 < S v 3 3 6) ↔ sem3391 v := by
  change ((v 14 + v 16 + v 20) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 16 - v 18 + v 20 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge977 (v : Vars) : (S v 2 4 5 < S v 3 4 6) ↔ sem3393 v := by
  change ((v 15 + v 16 + v 23) < (v 19 + v 21 + v 24)) ↔ ((v 15 + v 16 - v 19 - v 21 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge978 (v : Vars) : (S v 2 5 5 < S v 3 5 6) ↔ sem3395 v := by
  change ((v 16 + v 16 + v 25) < (v 20 + v 21 + v 26)) ↔ ((2 * v 16 - v 20 - v 21 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge979 (v : Vars) : (S v 2 5 6 < S v 3 6 6) ↔ sem3397 v := by
  change ((v 16 + v 17 + v 26) < (v 21 + v 21 + v 27)) ↔ ((v 16 + v 17 - 2 * v 21 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge980 (v : Vars) : ((L v 2 + L v 5) < (L v 3 + L v 6)) ↔ sem3399 v := by
  change ((v 30 + v 33) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge981 (v : Vars) : (S v 0 2 6 = S v 0 3 5) ↔ sem8272 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge982 (v : Vars) : (S v 1 2 6 < S v 1 3 5) ↔ sem3403 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 11 + v 20)) ↔ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge983 (v : Vars) : (S v 2 2 6 < S v 2 3 5) ↔ sem3405 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 16 + v 20)) ↔ ((v 13 - v 14 - v 16 + 2 * v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge984 (v : Vars) : (S v 2 3 6 < S v 3 3 5) ↔ sem3407 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 20 + v 20)) ↔ ((v 14 + v 17 - v 18 - 2 * v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge985 (v : Vars) : (S v 2 4 6 < S v 3 4 5) ↔ sem3409 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 20 + v 23)) ↔ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge986 (v : Vars) : (S v 2 5 6 < S v 3 5 5) ↔ sem3411 v := by
  change ((v 16 + v 17 + v 26) < (v 20 + v 20 + v 25)) ↔ ((v 16 + v 17 - 2 * v 20 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge987 (v : Vars) : (S v 2 6 6 < S v 3 5 6) ↔ sem3413 v := by
  change ((v 17 + v 17 + v 27) < (v 20 + v 21 + v 26)) ↔ ((2 * v 17 - v 20 - v 21 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge988 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 5)) ↔ sem3415 v := by
  change ((v 30 + v 34) < (v 31 + v 33)) ↔ ((v 30 - v 31 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge989 (v : Vars) : (S v 1 3 5 < S v 1 2 6) ↔ sem3404 v := by
  change ((v 9 + v 11 + v 20) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge990 (v : Vars) : (S v 2 3 5 < S v 2 2 6) ↔ sem3406 v := by
  change ((v 14 + v 16 + v 20) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 16 + 2 * v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge991 (v : Vars) : (S v 3 3 5 < S v 2 3 6) ↔ sem3408 v := by
  change ((v 18 + v 20 + v 20) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge992 (v : Vars) : (S v 3 4 5 < S v 2 4 6) ↔ sem3410 v := by
  change ((v 19 + v 20 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge993 (v : Vars) : (S v 3 5 5 < S v 2 5 6) ↔ sem3412 v := by
  change ((v 20 + v 20 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 20 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge994 (v : Vars) : (S v 3 5 6 < S v 2 6 6) ↔ sem3414 v := by
  change ((v 20 + v 21 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 20 - v 21 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge995 (v : Vars) : ((L v 3 + L v 5) < (L v 2 + L v 6)) ↔ sem3416 v := by
  change ((v 31 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge996 (v : Vars) : (S v 0 2 3 = S v 2 5 6) ↔ sem8275 v := by
  change ((v 2 + v 3 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge997 (v : Vars) : (S v 1 5 6 < S v 0 1 3) ↔ sem2970 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge998 (v : Vars) : (S v 0 2 5 = S v 2 3 6) ↔ sem8277 v := by
  change ((v 2 + v 5 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 5 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge999 (v : Vars) : (S v 1 3 6 < S v 0 1 5) ↔ sem2986 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 9 + v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1000 (v : Vars) : (S v 0 2 6 = S v 2 3 5) ↔ sem8279 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 2 + v 6 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1001 (v : Vars) : (S v 1 3 5 < S v 0 1 6) ↔ sem3002 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 11 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1002 (v : Vars) : (S v 0 1 6 < S v 1 3 5) ↔ sem3001 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 11 + v 20)) ↔ ((v 1 + v 6 - v 9 - v 11 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1003 (v : Vars) : (S v 0 2 3 = S v 3 5 6) ↔ sem8282 v := by
  change ((v 2 + v 3 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1004 (v : Vars) : (S v 0 5 6 < S v 0 0 2) ↔ sem2412 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1005 (v : Vars) : (S v 1 5 6 < S v 0 1 2) ↔ sem2410 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1006 (v : Vars) : (S v 2 5 6 < S v 0 2 2) ↔ sem2414 v := by
  change ((v 16 + v 17 + v 26) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1007 (v : Vars) : (S v 0 2 4 < S v 4 5 6) ↔ sem2417 v := by
  change ((v 2 + v 4 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1008 (v : Vars) : (S v 0 2 5 < S v 5 5 6) ↔ sem2419 v := by
  change ((v 2 + v 5 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1009 (v : Vars) : (S v 0 2 6 < S v 5 6 6) ↔ sem2421 v := by
  change ((v 2 + v 6 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1010 (v : Vars) : ((L v 0 + L v 2) < (L v 5 + L v 6)) ↔ sem2423 v := by
  change ((v 28 + v 30) < (v 33 + v 34)) ↔ ((v 28 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1011 (v : Vars) : (S v 0 3 5 = S v 2 3 6) ↔ sem8284 v := by
  change ((v 3 + v 5 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1012 (v : Vars) : (S v 0 2 6 < S v 0 0 5) ↔ sem2428 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 + 2 * v 5 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1013 (v : Vars) : (S v 1 2 6 < S v 0 1 5) ↔ sem2426 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1014 (v : Vars) : (S v 2 2 6 < S v 0 2 5) ↔ sem2430 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1015 (v : Vars) : (S v 0 4 5 < S v 2 4 6) ↔ sem2433 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 4 + v 5 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1016 (v : Vars) : (S v 0 5 5 < S v 2 5 6) ↔ sem2435 v := by
  change ((v 5 + v 5 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 5 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1017 (v : Vars) : (S v 0 5 6 < S v 2 6 6) ↔ sem2437 v := by
  change ((v 5 + v 6 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 5 + v 6 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1018 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 6)) ↔ sem2439 v := by
  change ((v 28 + v 33) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1019 (v : Vars) : (S v 0 3 6 = S v 2 3 5) ↔ sem8286 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1020 (v : Vars) : (S v 0 2 5 < S v 0 0 6) ↔ sem2444 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 5 + 2 * v 6 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1021 (v : Vars) : (S v 1 2 5 < S v 0 1 6) ↔ sem2442 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1022 (v : Vars) : (S v 2 2 5 < S v 0 2 6) ↔ sem2446 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1023 (v : Vars) : (S v 0 4 6 < S v 2 4 5) ↔ sem2449 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1024 (v : Vars) : (S v 0 5 6 < S v 2 5 5) ↔ sem2451 v := by
  change ((v 5 + v 6 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 5 + v 6 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1025 (v : Vars) : (S v 0 6 6 < S v 2 5 6) ↔ sem2453 v := by
  change ((v 6 + v 6 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 6 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1026 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 5)) ↔ sem2455 v := by
  change ((v 28 + v 34) < (v 30 + v 33)) ↔ ((v 28 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1027 (v : Vars) : (S v 0 0 6 < S v 0 2 5) ↔ sem2443 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 5 + v 16)) ↔ ((v 0 - v 2 - v 5 + 2 * v 6 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1028 (v : Vars) : (S v 0 1 6 < S v 1 2 5) ↔ sem2441 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1029 (v : Vars) : (S v 0 2 6 < S v 2 2 5) ↔ sem2445 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 2 + v 6 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1030 (v : Vars) : (S v 2 4 5 < S v 0 4 6) ↔ sem2450 v := by
  change ((v 15 + v 16 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1031 (v : Vars) : (S v 2 5 5 < S v 0 5 6) ↔ sem2452 v := by
  change ((v 16 + v 16 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1032 (v : Vars) : (S v 2 5 6 < S v 0 6 6) ↔ sem2454 v := by
  change ((v 16 + v 17 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1033 (v : Vars) : ((L v 2 + L v 5) < (L v 0 + L v 6)) ↔ sem2456 v := by
  change ((v 30 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1034 (v : Vars) : (S v 0 2 5 = S v 3 5 6) ↔ sem8289 v := by
  change ((v 2 + v 5 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1035 (v : Vars) : (S v 3 4 6 < S v 0 2 4) ↔ sem3338 v := by
  change ((v 19 + v 21 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1036 (v : Vars) : (S v 0 3 5 = S v 2 5 6) ↔ sem8291 v := by
  change ((v 3 + v 5 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1037 (v : Vars) : (S v 2 4 6 < S v 0 3 4) ↔ sem3354 v := by
  change ((v 15 + v 17 + v 24) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1038 (v : Vars) : (S v 0 5 6 = S v 2 3 5) ↔ sem8293 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1039 (v : Vars) : (S v 0 4 6 < S v 2 3 4) ↔ sem2225 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1040 (v : Vars) : (S v 0 2 6 = S v 3 5 6) ↔ sem8296 v := by
  change ((v 2 + v 6 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 2 + v 6 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1041 (v : Vars) : (S v 3 4 5 < S v 0 2 4) ↔ sem3194 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1042 (v : Vars) : (S v 3 5 5 < S v 0 2 5) ↔ sem3204 v := by
  change ((v 20 + v 20 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1043 (v : Vars) : (S v 0 3 6 = S v 2 5 6) ↔ sem8298 v := by
  change ((v 3 + v 6 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 3 + v 6 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1044 (v : Vars) : (S v 2 4 5 < S v 0 3 4) ↔ sem3210 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1045 (v : Vars) : (S v 2 5 5 < S v 0 3 5) ↔ sem3220 v := by
  change ((v 16 + v 16 + v 25) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1046 (v : Vars) : (S v 0 5 6 = S v 2 3 6) ↔ sem8300 v := by
  change ((v 5 + v 6 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1047 (v : Vars) : (S v 0 4 5 < S v 2 3 4) ↔ sem2161 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1048 (v : Vars) : (S v 0 2 4 = S v 0 5 6) ↔ sem8304 v := by
  change ((v 2 + v 4 + v 15) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 2 + v 4 - v 5 - v 6 + v 15 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 5 - v 6 + v 15 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1049 (v : Vars) : (S v 1 2 4 < S v 1 5 6) ↔ sem3419 v := by
  change ((v 8 + v 10 + v 15) < (v 11 + v 12 + v 26)) ↔ ((v 8 + v 10 - v 11 - v 12 + v 15 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1050 (v : Vars) : (S v 2 2 4 < S v 2 5 6) ↔ sem3421 v := by
  change ((v 13 + v 15 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1051 (v : Vars) : (S v 2 3 4 < S v 3 5 6) ↔ sem3423 v := by
  change ((v 14 + v 15 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1052 (v : Vars) : (S v 2 4 4 < S v 4 5 6) ↔ sem3425 v := by
  change ((v 15 + v 15 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 15 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1053 (v : Vars) : (S v 2 4 5 < S v 5 5 6) ↔ sem3427 v := by
  change ((v 15 + v 16 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 15 + v 16 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1054 (v : Vars) : (S v 2 4 6 < S v 5 6 6) ↔ sem3429 v := by
  change ((v 15 + v 17 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 15 + v 17 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1055 (v : Vars) : ((L v 2 + L v 4) < (L v 5 + L v 6)) ↔ sem3431 v := by
  change ((v 30 + v 32) < (v 33 + v 34)) ↔ ((v 30 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1056 (v : Vars) : (S v 0 2 5 = S v 0 4 6) ↔ sem8306 v := by
  change ((v 2 + v 5 + v 16) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 2 - v 4 + v 5 - v 6 + v 16 - v 24) < 0) ∧ ¬ (0 < (v 2 - v 4 + v 5 - v 6 + v 16 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1057 (v : Vars) : (S v 1 2 5 < S v 1 4 6) ↔ sem3435 v := by
  change ((v 8 + v 11 + v 16) < (v 10 + v 12 + v 24)) ↔ ((v 8 - v 10 + v 11 - v 12 + v 16 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1058 (v : Vars) : (S v 2 2 5 < S v 2 4 6) ↔ sem3437 v := by
  change ((v 13 + v 16 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 13 - v 15 + 2 * v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1059 (v : Vars) : (S v 2 3 5 < S v 3 4 6) ↔ sem3439 v := by
  change ((v 14 + v 16 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 14 + v 16 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1060 (v : Vars) : (S v 2 4 5 < S v 4 4 6) ↔ sem3441 v := by
  change ((v 15 + v 16 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 15 + v 16 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1061 (v : Vars) : (S v 2 5 5 < S v 4 5 6) ↔ sem3443 v := by
  change ((v 16 + v 16 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 16 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1062 (v : Vars) : (S v 2 5 6 < S v 4 6 6) ↔ sem3445 v := by
  change ((v 16 + v 17 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 16 + v 17 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1063 (v : Vars) : ((L v 2 + L v 5) < (L v 4 + L v 6)) ↔ sem3447 v := by
  change ((v 30 + v 33) < (v 32 + v 34)) ↔ ((v 30 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1064 (v : Vars) : (S v 0 2 6 = S v 0 4 5) ↔ sem8308 v := by
  change ((v 2 + v 6 + v 17) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1065 (v : Vars) : (S v 1 2 6 < S v 1 4 5) ↔ sem3451 v := by
  change ((v 8 + v 12 + v 17) < (v 10 + v 11 + v 23)) ↔ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1066 (v : Vars) : (S v 2 2 6 < S v 2 4 5) ↔ sem3453 v := by
  change ((v 13 + v 17 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 13 - v 15 - v 16 + 2 * v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1067 (v : Vars) : (S v 2 3 6 < S v 3 4 5) ↔ sem3455 v := by
  change ((v 14 + v 17 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1068 (v : Vars) : (S v 2 4 6 < S v 4 4 5) ↔ sem3457 v := by
  change ((v 15 + v 17 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 15 + v 17 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1069 (v : Vars) : (S v 2 5 6 < S v 4 5 5) ↔ sem3459 v := by
  change ((v 16 + v 17 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 16 + v 17 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1070 (v : Vars) : (S v 2 6 6 < S v 4 5 6) ↔ sem3461 v := by
  change ((v 17 + v 17 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 17 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1071 (v : Vars) : ((L v 2 + L v 6) < (L v 4 + L v 5)) ↔ sem3463 v := by
  change ((v 30 + v 34) < (v 32 + v 33)) ↔ ((v 30 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1072 (v : Vars) : (S v 1 4 5 < S v 1 2 6) ↔ sem3452 v := by
  change ((v 10 + v 11 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1073 (v : Vars) : (S v 2 4 5 < S v 2 2 6) ↔ sem3454 v := by
  change ((v 15 + v 16 + v 23) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 15 - v 16 + 2 * v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1074 (v : Vars) : (S v 3 4 5 < S v 2 3 6) ↔ sem3456 v := by
  change ((v 19 + v 20 + v 23) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1075 (v : Vars) : (S v 4 4 5 < S v 2 4 6) ↔ sem3458 v := by
  change ((v 22 + v 23 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1076 (v : Vars) : (S v 4 5 5 < S v 2 5 6) ↔ sem3460 v := by
  change ((v 23 + v 23 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1077 (v : Vars) : (S v 4 5 6 < S v 2 6 6) ↔ sem3462 v := by
  change ((v 23 + v 24 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1078 (v : Vars) : ((L v 4 + L v 5) < (L v 2 + L v 6)) ↔ sem3464 v := by
  change ((v 32 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1079 (v : Vars) : (S v 0 2 4 = S v 2 5 6) ↔ sem8311 v := by
  change ((v 2 + v 4 + v 15) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34327199744
