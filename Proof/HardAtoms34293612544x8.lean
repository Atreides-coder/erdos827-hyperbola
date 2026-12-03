module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge960 (v : Vars) : (S v 0 4 5 < S v 0 2 3) ↔ sem2986 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 4 - v 5 + v 14 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge961 (v : Vars) : (S v 1 2 4 = S v 1 3 5) ↔ sem8264 v := by
  change ((v 8 + v 10 + v 15) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 8 - v 9 + v 10 - v 11 + v 15 - v 20) < 0) ∧ ¬ (0 < (v 8 - v 9 + v 10 - v 11 + v 15 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge962 (v : Vars) : (S v 0 3 5 < S v 0 2 4) ↔ sem3002 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 - v 3 + v 4 - v 5 + v 15 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge963 (v : Vars) : (S v 1 2 5 = S v 1 3 4) ↔ sem8266 v := by
  change ((v 8 + v 11 + v 16) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 8 - v 9 - v 10 + v 11 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 8 - v 9 - v 10 + v 11 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge964 (v : Vars) : (S v 0 3 4 < S v 0 2 5) ↔ sem3018 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge965 (v : Vars) : (S v 0 2 5 < S v 0 3 4) ↔ sem3017 v := by
  change ((v 2 + v 5 + v 16) < (v 3 + v 4 + v 19)) ↔ ((v 2 - v 3 - v 4 + v 5 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge966 (v : Vars) : (S v 1 2 3 = S v 2 4 5) ↔ sem8269 v := by
  change ((v 8 + v 9 + v 14) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 8 + v 9 + v 14 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge967 (v : Vars) : (S v 0 4 5 < S v 0 1 3) ↔ sem2410 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 4 - v 5 + v 9 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge968 (v : Vars) : (S v 1 4 5 < S v 1 1 3) ↔ sem2412 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 + 2 * v 9 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge969 (v : Vars) : (S v 1 2 4 = S v 2 3 5) ↔ sem8271 v := by
  change ((v 8 + v 10 + v 15) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 8 + v 10 - v 14 + v 15 - v 16 - v 20) < 0) ∧ ¬ (0 < (v 8 + v 10 - v 14 + v 15 - v 16 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge970 (v : Vars) : (S v 0 3 5 < S v 0 1 4) ↔ sem2426 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 3 + v 4 - v 5 + v 10 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge971 (v : Vars) : (S v 1 3 5 < S v 1 1 4) ↔ sem2428 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 9 + 2 * v 10 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge972 (v : Vars) : (S v 1 2 5 = S v 2 3 4) ↔ sem8273 v := by
  change ((v 8 + v 11 + v 16) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 8 + v 11 - v 14 - v 15 + v 16 - v 19) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 14 - v 15 + v 16 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge973 (v : Vars) : (S v 0 3 4 < S v 0 1 5) ↔ sem2442 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge974 (v : Vars) : (S v 0 1 5 < S v 0 3 4) ↔ sem2441 v := by
  change ((v 1 + v 5 + v 11) < (v 3 + v 4 + v 19)) ↔ ((v 1 - v 3 - v 4 + v 5 + v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge975 (v : Vars) : (S v 1 2 3 = S v 3 4 5) ↔ sem8276 v := by
  change ((v 8 + v 9 + v 14) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 8 + v 9 + v 14 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge976 (v : Vars) : (S v 0 4 5 < S v 0 1 2) ↔ sem3388 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 4 - v 5 + v 8 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge977 (v : Vars) : (S v 1 4 5 < S v 1 1 2) ↔ sem3390 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge978 (v : Vars) : (S v 2 4 5 < S v 1 2 2) ↔ sem3392 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge979 (v : Vars) : (S v 1 2 4 < S v 4 4 5) ↔ sem3393 v := by
  change ((v 8 + v 10 + v 15) < (v 22 + v 23 + v 23)) ↔ ((v 8 + v 10 + v 15 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge980 (v : Vars) : (S v 1 2 5 < S v 4 5 5) ↔ sem3395 v := by
  change ((v 8 + v 11 + v 16) < (v 23 + v 23 + v 25)) ↔ ((v 8 + v 11 + v 16 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge981 (v : Vars) : (S v 1 2 6 < S v 4 5 6) ↔ sem3397 v := by
  change ((v 8 + v 12 + v 17) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 12 + v 17 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge982 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 5)) ↔ sem3399 v := by
  change ((v 29 + v 30) < (v 32 + v 33)) ↔ ((v 29 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge983 (v : Vars) : (S v 1 3 4 = S v 2 3 5) ↔ sem8278 v := by
  change ((v 9 + v 10 + v 19) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 9 + v 10 - v 14 - v 16 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 9 + v 10 - v 14 - v 16 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge984 (v : Vars) : (S v 0 2 5 < S v 0 1 4) ↔ sem3404 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 + v 4 - v 5 + v 10 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge985 (v : Vars) : (S v 1 2 5 < S v 1 1 4) ↔ sem3406 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 + 2 * v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge986 (v : Vars) : (S v 2 2 5 < S v 1 2 4) ↔ sem3408 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge987 (v : Vars) : (S v 1 4 4 < S v 2 4 5) ↔ sem3409 v := by
  change ((v 10 + v 10 + v 22) < (v 15 + v 16 + v 23)) ↔ ((2 * v 10 - v 15 - v 16 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge988 (v : Vars) : (S v 1 4 5 < S v 2 5 5) ↔ sem3411 v := by
  change ((v 10 + v 11 + v 23) < (v 16 + v 16 + v 25)) ↔ ((v 10 + v 11 - 2 * v 16 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge989 (v : Vars) : (S v 1 4 6 < S v 2 5 6) ↔ sem3413 v := by
  change ((v 10 + v 12 + v 24) < (v 16 + v 17 + v 26)) ↔ ((v 10 + v 12 - v 16 - v 17 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge990 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 5)) ↔ sem3415 v := by
  change ((v 29 + v 32) < (v 30 + v 33)) ↔ ((v 29 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge991 (v : Vars) : (S v 1 3 5 = S v 2 3 4) ↔ sem8280 v := by
  change ((v 9 + v 11 + v 20) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 9 + v 11 - v 14 - v 15 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 14 - v 15 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge992 (v : Vars) : (S v 0 2 4 < S v 0 1 5) ↔ sem2266 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge993 (v : Vars) : (S v 1 4 5 < S v 2 4 4) ↔ sem2273 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 11 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge994 (v : Vars) : (S v 1 5 5 < S v 2 4 5) ↔ sem2275 v := by
  change ((v 11 + v 11 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 11 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge995 (v : Vars) : (S v 1 5 6 < S v 2 4 6) ↔ sem2277 v := by
  change ((v 11 + v 12 + v 26) < (v 15 + v 17 + v 24)) ↔ ((v 11 + v 12 - v 15 - v 17 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge996 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 4)) ↔ sem2279 v := by
  change ((v 29 + v 33) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge997 (v : Vars) : (S v 0 1 5 < S v 0 2 4) ↔ sem2265 v := by
  change ((v 1 + v 5 + v 11) < (v 2 + v 4 + v 15)) ↔ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge998 (v : Vars) : (S v 1 1 5 < S v 1 2 4) ↔ sem2267 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge999 (v : Vars) : (S v 1 2 5 < S v 2 2 4) ↔ sem2269 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 11 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1000 (v : Vars) : (S v 1 2 4 = S v 3 4 5) ↔ sem8283 v := by
  change ((v 8 + v 10 + v 15) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 8 + v 10 + v 15 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1001 (v : Vars) : (S v 0 3 5 < S v 0 1 2) ↔ sem3420 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 3 - v 5 + v 8 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1002 (v : Vars) : (S v 1 3 5 < S v 1 1 2) ↔ sem3422 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1003 (v : Vars) : (S v 2 3 5 < S v 1 2 2) ↔ sem3424 v := by
  change ((v 14 + v 16 + v 20) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1004 (v : Vars) : (S v 3 3 5 < S v 1 2 3) ↔ sem3426 v := by
  change ((v 18 + v 20 + v 20) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1005 (v : Vars) : (S v 1 2 5 < S v 3 5 5) ↔ sem3427 v := by
  change ((v 8 + v 11 + v 16) < (v 20 + v 20 + v 25)) ↔ ((v 8 + v 11 + v 16 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1006 (v : Vars) : (S v 1 2 6 < S v 3 5 6) ↔ sem3429 v := by
  change ((v 8 + v 12 + v 17) < (v 20 + v 21 + v 26)) ↔ ((v 8 + v 12 + v 17 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1007 (v : Vars) : ((L v 1 + L v 2) < (L v 3 + L v 5)) ↔ sem3431 v := by
  change ((v 29 + v 30) < (v 31 + v 33)) ↔ ((v 29 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1008 (v : Vars) : (S v 1 3 4 = S v 2 4 5) ↔ sem8285 v := by
  change ((v 9 + v 10 + v 19) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 9 + v 10 - v 15 - v 16 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 10 - v 15 - v 16 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1009 (v : Vars) : (S v 0 2 5 < S v 0 1 3) ↔ sem3436 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 - v 2 + v 3 - v 5 + v 9 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1010 (v : Vars) : (S v 1 2 5 < S v 1 1 3) ↔ sem3438 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 - v 8 + 2 * v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1011 (v : Vars) : (S v 2 2 5 < S v 1 2 3) ↔ sem3440 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1012 (v : Vars) : (S v 2 3 5 < S v 1 3 3) ↔ sem3442 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 9 + v 18)) ↔ (0 < (2 * v 9 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1013 (v : Vars) : (S v 1 3 5 < S v 2 5 5) ↔ sem3443 v := by
  change ((v 9 + v 11 + v 20) < (v 16 + v 16 + v 25)) ↔ ((v 9 + v 11 - 2 * v 16 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1014 (v : Vars) : (S v 1 3 6 < S v 2 5 6) ↔ sem3445 v := by
  change ((v 9 + v 12 + v 21) < (v 16 + v 17 + v 26)) ↔ ((v 9 + v 12 - v 16 - v 17 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1015 (v : Vars) : ((L v 1 + L v 3) < (L v 2 + L v 5)) ↔ sem3447 v := by
  change ((v 29 + v 31) < (v 30 + v 33)) ↔ ((v 29 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1016 (v : Vars) : (S v 1 4 5 = S v 2 3 4) ↔ sem8287 v := by
  change ((v 10 + v 11 + v 23) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 10 + v 11 - v 14 - v 15 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 14 - v 15 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1017 (v : Vars) : (S v 0 2 3 < S v 0 1 5) ↔ sem2138 v := by
  change ((v 2 + v 3 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 3 + v 5 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1018 (v : Vars) : (S v 1 2 3 < S v 1 1 5) ↔ sem2140 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1019 (v : Vars) : (S v 2 2 3 < S v 1 2 5) ↔ sem2142 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1020 (v : Vars) : (S v 2 3 3 < S v 1 3 5) ↔ sem2144 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - 2 * v 14 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1021 (v : Vars) : (S v 1 5 5 < S v 2 3 5) ↔ sem2147 v := by
  change ((v 11 + v 11 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 11 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1022 (v : Vars) : (S v 1 5 6 < S v 2 3 6) ↔ sem2149 v := by
  change ((v 11 + v 12 + v 26) < (v 14 + v 17 + v 21)) ↔ ((v 11 + v 12 - v 14 - v 17 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1023 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 3)) ↔ sem2151 v := by
  change ((v 29 + v 33) < (v 30 + v 31)) ↔ ((v 29 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1024 (v : Vars) : (S v 0 1 5 < S v 0 2 3) ↔ sem2137 v := by
  change ((v 1 + v 5 + v 11) < (v 2 + v 3 + v 14)) ↔ ((v 1 - v 2 - v 3 + v 5 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1025 (v : Vars) : (S v 1 1 5 < S v 1 2 3) ↔ sem2139 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 7 - v 8 - v 9 + 2 * v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1026 (v : Vars) : (S v 1 2 5 < S v 2 2 3) ↔ sem2141 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 8 + v 11 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1027 (v : Vars) : (S v 1 3 5 < S v 2 3 3) ↔ sem2143 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 9 + v 11 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1028 (v : Vars) : (S v 2 3 5 < S v 1 5 5) ↔ sem2148 v := by
  change ((v 14 + v 16 + v 20) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 14 - v 16 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1029 (v : Vars) : (S v 2 3 6 < S v 1 5 6) ↔ sem2150 v := by
  change ((v 14 + v 17 + v 21) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 14 - v 17 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1030 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 5)) ↔ sem2152 v := by
  change ((v 30 + v 31) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1031 (v : Vars) : (S v 1 2 5 = S v 3 4 5) ↔ sem8290 v := by
  change ((v 8 + v 11 + v 16) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 8 + v 11 + v 16 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1032 (v : Vars) : (S v 0 3 4 < S v 0 1 2) ↔ sem3452 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 3 - v 4 + v 8 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1033 (v : Vars) : (S v 1 3 4 < S v 1 1 2) ↔ sem3454 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1034 (v : Vars) : (S v 2 3 4 < S v 1 2 2) ↔ sem3456 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1035 (v : Vars) : (S v 3 3 4 < S v 1 2 3) ↔ sem3458 v := by
  change ((v 18 + v 19 + v 19) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1036 (v : Vars) : (S v 3 4 4 < S v 1 2 4) ↔ sem3460 v := by
  change ((v 19 + v 19 + v 22) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1037 (v : Vars) : (S v 1 2 6 < S v 3 4 6) ↔ sem3461 v := by
  change ((v 8 + v 12 + v 17) < (v 19 + v 21 + v 24)) ↔ ((v 8 + v 12 + v 17 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1038 (v : Vars) : ((L v 1 + L v 2) < (L v 3 + L v 4)) ↔ sem3463 v := by
  change ((v 29 + v 30) < (v 31 + v 32)) ↔ ((v 29 + v 30 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1039 (v : Vars) : (S v 1 3 5 = S v 2 4 5) ↔ sem8292 v := by
  change ((v 9 + v 11 + v 20) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 9 + v 11 - v 15 - v 16 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 15 - v 16 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1040 (v : Vars) : (S v 0 2 4 < S v 0 1 3) ↔ sem3468 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 - v 2 + v 3 - v 4 + v 9 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1041 (v : Vars) : (S v 1 2 4 < S v 1 1 3) ↔ sem3470 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 - v 8 + 2 * v 9 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1042 (v : Vars) : (S v 2 2 4 < S v 1 2 3) ↔ sem3472 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1043 (v : Vars) : (S v 2 3 4 < S v 1 3 3) ↔ sem3474 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 9 + v 18)) ↔ (0 < (2 * v 9 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1044 (v : Vars) : (S v 2 4 4 < S v 1 3 4) ↔ sem3476 v := by
  change ((v 15 + v 15 + v 22) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1045 (v : Vars) : (S v 1 3 6 < S v 2 4 6) ↔ sem3477 v := by
  change ((v 9 + v 12 + v 21) < (v 15 + v 17 + v 24)) ↔ ((v 9 + v 12 - v 15 - v 17 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1046 (v : Vars) : ((L v 1 + L v 3) < (L v 2 + L v 4)) ↔ sem3479 v := by
  change ((v 29 + v 31) < (v 30 + v 32)) ↔ ((v 29 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1047 (v : Vars) : (S v 1 4 5 = S v 2 3 5) ↔ sem8294 v := by
  change ((v 10 + v 11 + v 23) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 10 + v 11 - v 14 - v 16 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 14 - v 16 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1048 (v : Vars) : (S v 0 2 3 < S v 0 1 4) ↔ sem2058 v := by
  change ((v 2 + v 3 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 - v 3 + v 4 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1049 (v : Vars) : (S v 1 2 3 < S v 1 1 4) ↔ sem2060 v := by
  change ((v 8 + v 9 + v 14) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 - v 9 + 2 * v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1050 (v : Vars) : (S v 2 2 3 < S v 1 2 4) ↔ sem2062 v := by
  change ((v 13 + v 14 + v 14) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 - 2 * v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1051 (v : Vars) : (S v 2 3 3 < S v 1 3 4) ↔ sem2064 v := by
  change ((v 14 + v 14 + v 18) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 14 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1052 (v : Vars) : (S v 2 3 4 < S v 1 4 4) ↔ sem2066 v := by
  change ((v 14 + v 15 + v 19) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 14 - v 15 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1053 (v : Vars) : (S v 1 4 6 < S v 2 3 6) ↔ sem2069 v := by
  change ((v 10 + v 12 + v 24) < (v 14 + v 17 + v 21)) ↔ ((v 10 + v 12 - v 14 - v 17 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1054 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 3)) ↔ sem2071 v := by
  change ((v 29 + v 32) < (v 30 + v 31)) ↔ ((v 29 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1055 (v : Vars) : (S v 0 1 4 < S v 0 2 3) ↔ sem2057 v := by
  change ((v 1 + v 4 + v 10) < (v 2 + v 3 + v 14)) ↔ ((v 1 - v 2 - v 3 + v 4 + v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1056 (v : Vars) : (S v 1 1 4 < S v 1 2 3) ↔ sem2059 v := by
  change ((v 7 + v 10 + v 10) < (v 8 + v 9 + v 14)) ↔ ((v 7 - v 8 - v 9 + 2 * v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1057 (v : Vars) : (S v 1 2 4 < S v 2 2 3) ↔ sem2061 v := by
  change ((v 8 + v 10 + v 15) < (v 13 + v 14 + v 14)) ↔ ((v 8 + v 10 - v 13 - 2 * v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1058 (v : Vars) : (S v 1 3 4 < S v 2 3 3) ↔ sem2063 v := by
  change ((v 9 + v 10 + v 19) < (v 14 + v 14 + v 18)) ↔ ((v 9 + v 10 - 2 * v 14 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1059 (v : Vars) : (S v 1 4 4 < S v 2 3 4) ↔ sem2065 v := by
  change ((v 10 + v 10 + v 22) < (v 14 + v 15 + v 19)) ↔ ((2 * v 10 - v 14 - v 15 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1060 (v : Vars) : (S v 2 3 6 < S v 1 4 6) ↔ sem2070 v := by
  change ((v 14 + v 17 + v 21) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1061 (v : Vars) : ((L v 2 + L v 3) < (L v 1 + L v 4)) ↔ sem2072 v := by
  change ((v 30 + v 31) < (v 29 + v 32)) ↔ (0 < (v 29 - v 30 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1062 (v : Vars) : (S v 1 2 3 = S v 1 4 6) ↔ sem8298 v := by
  change ((v 8 + v 9 + v 14) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 8 + v 9 - v 10 - v 12 + v 14 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 9 - v 10 - v 12 + v 14 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1063 (v : Vars) : (S v 0 4 6 < S v 0 2 3) ↔ sem3130 v := by
  change ((v 4 + v 6 + v 24) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 4 - v 6 + v 14 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1064 (v : Vars) : (S v 1 2 4 = S v 1 3 6) ↔ sem8300 v := by
  change ((v 8 + v 10 + v 15) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 8 - v 9 + v 10 - v 12 + v 15 - v 21) < 0) ∧ ¬ (0 < (v 8 - v 9 + v 10 - v 12 + v 15 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1065 (v : Vars) : (S v 0 3 6 < S v 0 2 4) ↔ sem3146 v := by
  change ((v 3 + v 6 + v 21) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 - v 3 + v 4 - v 6 + v 15 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1066 (v : Vars) : (S v 1 2 6 = S v 1 3 4) ↔ sem8302 v := by
  change ((v 8 + v 12 + v 17) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 8 - v 9 - v 10 + v 12 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 8 - v 9 - v 10 + v 12 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1067 (v : Vars) : (S v 0 3 4 < S v 0 2 6) ↔ sem3162 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1068 (v : Vars) : (S v 0 2 6 < S v 0 3 4) ↔ sem3161 v := by
  change ((v 2 + v 6 + v 17) < (v 3 + v 4 + v 19)) ↔ ((v 2 - v 3 - v 4 + v 6 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1069 (v : Vars) : (S v 1 2 3 = S v 2 4 6) ↔ sem8305 v := by
  change ((v 8 + v 9 + v 14) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 8 + v 9 + v 14 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1070 (v : Vars) : (S v 0 4 6 < S v 0 1 3) ↔ sem2602 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 4 - v 6 + v 9 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1071 (v : Vars) : (S v 1 4 6 < S v 1 1 3) ↔ sem2604 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 + 2 * v 9 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1072 (v : Vars) : (S v 1 2 4 = S v 2 3 6) ↔ sem8307 v := by
  change ((v 8 + v 10 + v 15) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 8 + v 10 - v 14 + v 15 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 8 + v 10 - v 14 + v 15 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1073 (v : Vars) : (S v 0 3 6 < S v 0 1 4) ↔ sem2618 v := by
  change ((v 3 + v 6 + v 21) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 3 + v 4 - v 6 + v 10 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1074 (v : Vars) : (S v 1 3 6 < S v 1 1 4) ↔ sem2620 v := by
  change ((v 9 + v 12 + v 21) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 9 + 2 * v 10 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1075 (v : Vars) : (S v 1 2 6 = S v 2 3 4) ↔ sem8309 v := by
  change ((v 8 + v 12 + v 17) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 8 + v 12 - v 14 - v 15 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 14 - v 15 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1076 (v : Vars) : (S v 0 3 4 < S v 0 1 6) ↔ sem2634 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1077 (v : Vars) : (S v 0 1 6 < S v 0 3 4) ↔ sem2633 v := by
  change ((v 1 + v 6 + v 12) < (v 3 + v 4 + v 19)) ↔ ((v 1 - v 3 - v 4 + v 6 + v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1078 (v : Vars) : (S v 1 2 3 = S v 3 4 6) ↔ sem8312 v := by
  change ((v 8 + v 9 + v 14) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 8 + v 9 + v 14 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1079 (v : Vars) : (S v 0 4 6 < S v 0 1 2) ↔ sem3484 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 4 - v 6 + v 8 - v 24))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
