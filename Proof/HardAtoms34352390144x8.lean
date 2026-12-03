module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge960 (v : Vars) : (S v 0 4 5 = S v 2 3 4) ↔ sem8271 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 5 - v 14 - v 15 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 15 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge961 (v : Vars) : (S v 0 2 3 < S v 0 0 5) ↔ sem2156 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 5 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge962 (v : Vars) : (S v 1 2 3 < S v 0 1 5) ↔ sem2154 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 8 - v 9 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge963 (v : Vars) : (S v 0 5 5 < S v 2 3 5) ↔ sem2163 v := by
  change ((v 5 + v 5 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 5 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge964 (v : Vars) : (S v 0 5 6 < S v 2 3 6) ↔ sem2165 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 17 + v 21)) ↔ ((v 5 + v 6 - v 14 - v 17 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge965 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 3)) ↔ sem2167 v := by
  change ((v 28 + v 33) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge966 (v : Vars) : (S v 0 1 5 < S v 1 2 3) ↔ sem2153 v := by
  change ((v 1 + v 5 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 5 - v 8 - v 9 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge967 (v : Vars) : (S v 0 2 5 < S v 2 2 3) ↔ sem2157 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 5 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge968 (v : Vars) : (S v 0 3 5 < S v 2 3 3) ↔ sem2159 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 5 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge969 (v : Vars) : (S v 0 2 5 = S v 3 4 5) ↔ sem8274 v := by
  change ((v 2 + v 5 + v 16) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 2 + v 5 + v 16 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge970 (v : Vars) : (S v 0 3 4 < S v 0 0 2) ↔ sem3356 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge971 (v : Vars) : (S v 1 3 4 < S v 0 1 2) ↔ sem3358 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge972 (v : Vars) : (S v 2 3 4 < S v 0 2 2) ↔ sem3360 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge973 (v : Vars) : (S v 3 3 4 < S v 0 2 3) ↔ sem3362 v := by
  change ((v 18 + v 19 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge974 (v : Vars) : (S v 3 4 4 < S v 0 2 4) ↔ sem3364 v := by
  change ((v 19 + v 19 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 + v 15 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge975 (v : Vars) : (S v 0 2 6 < S v 3 4 6) ↔ sem3365 v := by
  change ((v 2 + v 6 + v 17) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge976 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 4)) ↔ sem3367 v := by
  change ((v 28 + v 30) < (v 31 + v 32)) ↔ ((v 28 + v 30 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge977 (v : Vars) : (S v 0 3 5 = S v 2 4 5) ↔ sem8276 v := by
  change ((v 3 + v 5 + v 20) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 3 + v 5 - v 15 - v 16 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge978 (v : Vars) : (S v 0 2 4 < S v 0 0 3) ↔ sem3372 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge979 (v : Vars) : (S v 1 2 4 < S v 0 1 3) ↔ sem3374 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge980 (v : Vars) : (S v 2 2 4 < S v 0 2 3) ↔ sem3376 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge981 (v : Vars) : (S v 2 3 4 < S v 0 3 3) ↔ sem3378 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge982 (v : Vars) : (S v 2 4 4 < S v 0 3 4) ↔ sem3380 v := by
  change ((v 15 + v 15 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge983 (v : Vars) : (S v 0 3 6 < S v 2 4 6) ↔ sem3381 v := by
  change ((v 3 + v 6 + v 21) < (v 15 + v 17 + v 24)) ↔ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge984 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 4)) ↔ sem3383 v := by
  change ((v 28 + v 31) < (v 30 + v 32)) ↔ ((v 28 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge985 (v : Vars) : (S v 0 4 5 = S v 2 3 5) ↔ sem8278 v := by
  change ((v 4 + v 5 + v 23) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 14 - v 16 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge986 (v : Vars) : (S v 0 2 3 < S v 0 0 4) ↔ sem2076 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 4 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge987 (v : Vars) : (S v 1 2 3 < S v 0 1 4) ↔ sem2074 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 - v 9 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge988 (v : Vars) : (S v 0 4 6 < S v 2 3 6) ↔ sem2085 v := by
  change ((v 4 + v 6 + v 24) < (v 14 + v 17 + v 21)) ↔ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge989 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 3)) ↔ sem2087 v := by
  change ((v 28 + v 32) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge990 (v : Vars) : (S v 0 1 4 < S v 1 2 3) ↔ sem2073 v := by
  change ((v 1 + v 4 + v 10) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 4 - v 8 - v 9 + v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge991 (v : Vars) : (S v 0 2 4 < S v 2 2 3) ↔ sem2077 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 4 - v 13 - 2 * v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge992 (v : Vars) : (S v 0 3 4 < S v 2 3 3) ↔ sem2079 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 4 - 2 * v 14 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge993 (v : Vars) : (S v 0 4 4 < S v 2 3 4) ↔ sem2081 v := by
  change ((v 4 + v 4 + v 22) < (v 14 + v 15 + v 19)) ↔ ((2 * v 4 - v 14 - v 15 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge994 (v : Vars) : (S v 0 2 3 = S v 0 4 6) ↔ sem8282 v := by
  change ((v 2 + v 3 + v 14) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 2 + v 3 - v 4 - v 6 + v 14 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 4 - v 6 + v 14 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge995 (v : Vars) : (S v 1 2 3 < S v 1 4 6) ↔ sem3387 v := by
  change ((v 8 + v 9 + v 14) < (v 10 + v 12 + v 24)) ↔ ((v 8 + v 9 - v 10 - v 12 + v 14 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge996 (v : Vars) : (S v 2 2 3 < S v 2 4 6) ↔ sem3389 v := by
  change ((v 13 + v 14 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 13 + 2 * v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge997 (v : Vars) : (S v 2 3 3 < S v 3 4 6) ↔ sem3391 v := by
  change ((v 14 + v 14 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 14 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge998 (v : Vars) : (S v 2 3 4 < S v 4 4 6) ↔ sem3393 v := by
  change ((v 14 + v 15 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 14 + v 15 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge999 (v : Vars) : (S v 2 3 5 < S v 4 5 6) ↔ sem3395 v := by
  change ((v 14 + v 16 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1000 (v : Vars) : (S v 2 3 6 < S v 4 6 6) ↔ sem3397 v := by
  change ((v 14 + v 17 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1001 (v : Vars) : ((L v 2 + L v 3) < (L v 4 + L v 6)) ↔ sem3399 v := by
  change ((v 30 + v 31) < (v 32 + v 34)) ↔ ((v 30 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1002 (v : Vars) : (S v 0 2 4 = S v 0 3 6) ↔ sem8284 v := by
  change ((v 2 + v 4 + v 15) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 2 - v 3 + v 4 - v 6 + v 15 - v 21) < 0) ∧ ¬ (0 < (v 2 - v 3 + v 4 - v 6 + v 15 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1003 (v : Vars) : (S v 1 2 4 < S v 1 3 6) ↔ sem3403 v := by
  change ((v 8 + v 10 + v 15) < (v 9 + v 12 + v 21)) ↔ ((v 8 - v 9 + v 10 - v 12 + v 15 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1004 (v : Vars) : (S v 2 2 4 < S v 2 3 6) ↔ sem3405 v := by
  change ((v 13 + v 15 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 13 - v 14 + 2 * v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1005 (v : Vars) : (S v 2 3 4 < S v 3 3 6) ↔ sem3407 v := by
  change ((v 14 + v 15 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 14 + v 15 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1006 (v : Vars) : (S v 2 4 4 < S v 3 4 6) ↔ sem3409 v := by
  change ((v 15 + v 15 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 15 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1007 (v : Vars) : (S v 2 4 5 < S v 3 5 6) ↔ sem3411 v := by
  change ((v 15 + v 16 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 15 + v 16 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1008 (v : Vars) : (S v 2 4 6 < S v 3 6 6) ↔ sem3413 v := by
  change ((v 15 + v 17 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 15 + v 17 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1009 (v : Vars) : ((L v 2 + L v 4) < (L v 3 + L v 6)) ↔ sem3415 v := by
  change ((v 30 + v 32) < (v 31 + v 34)) ↔ ((v 30 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1010 (v : Vars) : (S v 0 2 6 = S v 0 3 4) ↔ sem8286 v := by
  change ((v 2 + v 6 + v 17) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 2 - v 3 - v 4 + v 6 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 - v 3 - v 4 + v 6 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1011 (v : Vars) : (S v 1 2 6 < S v 1 3 4) ↔ sem3419 v := by
  change ((v 8 + v 12 + v 17) < (v 9 + v 10 + v 19)) ↔ ((v 8 - v 9 - v 10 + v 12 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1012 (v : Vars) : (S v 2 2 6 < S v 2 3 4) ↔ sem3421 v := by
  change ((v 13 + v 17 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 13 - v 14 - v 15 + 2 * v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1013 (v : Vars) : (S v 2 3 6 < S v 3 3 4) ↔ sem3423 v := by
  change ((v 14 + v 17 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 14 + v 17 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1014 (v : Vars) : (S v 2 4 6 < S v 3 4 4) ↔ sem3425 v := by
  change ((v 15 + v 17 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 15 + v 17 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1015 (v : Vars) : (S v 2 5 6 < S v 3 4 5) ↔ sem3427 v := by
  change ((v 16 + v 17 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1016 (v : Vars) : (S v 2 6 6 < S v 3 4 6) ↔ sem3429 v := by
  change ((v 17 + v 17 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 17 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1017 (v : Vars) : ((L v 2 + L v 6) < (L v 3 + L v 4)) ↔ sem3431 v := by
  change ((v 30 + v 34) < (v 31 + v 32)) ↔ ((v 30 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1018 (v : Vars) : (S v 1 3 4 < S v 1 2 6) ↔ sem3420 v := by
  change ((v 9 + v 10 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 - v 9 - v 10 + v 12 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1019 (v : Vars) : (S v 2 3 4 < S v 2 2 6) ↔ sem3422 v := by
  change ((v 14 + v 15 + v 19) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 14 - v 15 + 2 * v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1020 (v : Vars) : (S v 3 3 4 < S v 2 3 6) ↔ sem3424 v := by
  change ((v 18 + v 19 + v 19) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1021 (v : Vars) : (S v 3 4 4 < S v 2 4 6) ↔ sem3426 v := by
  change ((v 19 + v 19 + v 22) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1022 (v : Vars) : (S v 3 4 5 < S v 2 5 6) ↔ sem3428 v := by
  change ((v 19 + v 20 + v 23) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1023 (v : Vars) : (S v 3 4 6 < S v 2 6 6) ↔ sem3430 v := by
  change ((v 19 + v 21 + v 24) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1024 (v : Vars) : ((L v 3 + L v 4) < (L v 2 + L v 6)) ↔ sem3432 v := by
  change ((v 31 + v 32) < (v 30 + v 34)) ↔ (0 < (v 30 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1025 (v : Vars) : (S v 0 2 3 = S v 2 4 6) ↔ sem8289 v := by
  change ((v 2 + v 3 + v 14) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1026 (v : Vars) : (S v 1 4 6 < S v 0 1 3) ↔ sem3002 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1027 (v : Vars) : (S v 0 2 4 = S v 2 3 6) ↔ sem8291 v := by
  change ((v 2 + v 4 + v 15) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 14 + v 15 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1028 (v : Vars) : (S v 1 3 6 < S v 0 1 4) ↔ sem3018 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1029 (v : Vars) : (S v 0 2 6 = S v 2 3 4) ↔ sem8293 v := by
  change ((v 2 + v 6 + v 17) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1030 (v : Vars) : (S v 1 3 4 < S v 0 1 6) ↔ sem3034 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1031 (v : Vars) : (S v 0 1 6 < S v 1 3 4) ↔ sem3033 v := by
  change ((v 1 + v 6 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1032 (v : Vars) : (S v 0 2 3 = S v 3 4 6) ↔ sem8296 v := by
  change ((v 2 + v 3 + v 14) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 3 + v 14 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 3 + v 14 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1033 (v : Vars) : (S v 1 4 6 < S v 0 1 2) ↔ sem2522 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1034 (v : Vars) : (S v 2 4 6 < S v 0 2 2) ↔ sem2526 v := by
  change ((v 15 + v 17 + v 24) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1035 (v : Vars) : (S v 0 3 4 = S v 2 3 6) ↔ sem8298 v := by
  change ((v 3 + v 4 + v 19) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 3 + v 4 - v 14 - v 17 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 14 - v 17 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1036 (v : Vars) : (S v 1 2 6 < S v 0 1 4) ↔ sem2538 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 8 + v 10 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1037 (v : Vars) : (S v 2 2 6 < S v 0 2 4) ↔ sem2542 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 13 + v 15 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1038 (v : Vars) : (S v 0 3 6 = S v 2 3 4) ↔ sem8300 v := by
  change ((v 3 + v 6 + v 21) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1039 (v : Vars) : (S v 1 2 4 < S v 0 1 6) ↔ sem2554 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1040 (v : Vars) : (S v 0 1 6 < S v 1 2 4) ↔ sem2553 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1041 (v : Vars) : (S v 0 2 4 = S v 3 4 6) ↔ sem8303 v := by
  change ((v 2 + v 4 + v 15) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 4 + v 15 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 4 + v 15 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1042 (v : Vars) : (S v 0 3 6 < S v 0 0 2) ↔ sem3436 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1043 (v : Vars) : (S v 1 3 6 < S v 0 1 2) ↔ sem3438 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1044 (v : Vars) : (S v 2 3 6 < S v 0 2 2) ↔ sem3440 v := by
  change ((v 14 + v 17 + v 21) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 + v 13 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1045 (v : Vars) : (S v 3 3 6 < S v 0 2 3) ↔ sem3442 v := by
  change ((v 18 + v 21 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 + v 14 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1046 (v : Vars) : (S v 0 2 5 < S v 3 5 6) ↔ sem3443 v := by
  change ((v 2 + v 5 + v 16) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1047 (v : Vars) : (S v 0 2 6 < S v 3 6 6) ↔ sem3445 v := by
  change ((v 2 + v 6 + v 17) < (v 21 + v 21 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1048 (v : Vars) : ((L v 0 + L v 2) < (L v 3 + L v 6)) ↔ sem3447 v := by
  change ((v 28 + v 30) < (v 31 + v 34)) ↔ ((v 28 + v 30 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1049 (v : Vars) : (S v 0 3 4 = S v 2 4 6) ↔ sem8305 v := by
  change ((v 3 + v 4 + v 19) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 4 - v 15 - v 17 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 15 - v 17 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1050 (v : Vars) : (S v 0 2 6 < S v 0 0 3) ↔ sem3452 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 2 + 2 * v 3 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1051 (v : Vars) : (S v 1 2 6 < S v 0 1 3) ↔ sem3454 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 8 + v 9 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1052 (v : Vars) : (S v 2 2 6 < S v 0 2 3) ↔ sem3456 v := by
  change ((v 13 + v 17 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 13 + v 14 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1053 (v : Vars) : (S v 2 3 6 < S v 0 3 3) ↔ sem3458 v := by
  change ((v 14 + v 17 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 14 - v 17 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1054 (v : Vars) : (S v 0 3 5 < S v 2 5 6) ↔ sem3459 v := by
  change ((v 3 + v 5 + v 20) < (v 16 + v 17 + v 26)) ↔ ((v 3 + v 5 - v 16 - v 17 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1055 (v : Vars) : (S v 0 3 6 < S v 2 6 6) ↔ sem3461 v := by
  change ((v 3 + v 6 + v 21) < (v 17 + v 17 + v 27)) ↔ ((v 3 + v 6 - 2 * v 17 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1056 (v : Vars) : ((L v 0 + L v 3) < (L v 2 + L v 6)) ↔ sem3463 v := by
  change ((v 28 + v 31) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1057 (v : Vars) : (S v 0 4 6 = S v 2 3 4) ↔ sem8307 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 15 + v 19)) ↔ ¬ ((v 4 + v 6 - v 14 - v 15 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 15 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1058 (v : Vars) : (S v 0 2 3 < S v 0 0 6) ↔ sem2220 v := by
  change ((v 2 + v 3 + v 14) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 3 + 2 * v 6 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1059 (v : Vars) : (S v 1 2 3 < S v 0 1 6) ↔ sem2218 v := by
  change ((v 8 + v 9 + v 14) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 8 - v 9 + v 12 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1060 (v : Vars) : (S v 0 5 6 < S v 2 3 5) ↔ sem2227 v := by
  change ((v 5 + v 6 + v 26) < (v 14 + v 16 + v 20)) ↔ ((v 5 + v 6 - v 14 - v 16 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1061 (v : Vars) : (S v 0 6 6 < S v 2 3 6) ↔ sem2229 v := by
  change ((v 6 + v 6 + v 27) < (v 14 + v 17 + v 21)) ↔ ((2 * v 6 - v 14 - v 17 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1062 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 3)) ↔ sem2231 v := by
  change ((v 28 + v 34) < (v 30 + v 31)) ↔ ((v 28 - v 30 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1063 (v : Vars) : (S v 0 1 6 < S v 1 2 3) ↔ sem2217 v := by
  change ((v 1 + v 6 + v 12) < (v 8 + v 9 + v 14)) ↔ ((v 1 + v 6 - v 8 - v 9 + v 12 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1064 (v : Vars) : (S v 0 2 6 < S v 2 2 3) ↔ sem2221 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 14 + v 14)) ↔ ((v 2 + v 6 - v 13 - 2 * v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1065 (v : Vars) : (S v 0 3 6 < S v 2 3 3) ↔ sem2223 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 14 + v 18)) ↔ ((v 3 + v 6 - 2 * v 14 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1066 (v : Vars) : (S v 0 2 6 = S v 3 4 6) ↔ sem8310 v := by
  change ((v 2 + v 6 + v 17) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 2 + v 6 + v 17 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 6 + v 17 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1067 (v : Vars) : (S v 3 4 5 < S v 0 2 5) ↔ sem3354 v := by
  change ((v 19 + v 20 + v 23) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 + v 16 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1068 (v : Vars) : (S v 0 3 6 = S v 2 4 6) ↔ sem8312 v := by
  change ((v 3 + v 6 + v 21) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 3 + v 6 - v 15 - v 17 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 15 - v 17 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1069 (v : Vars) : (S v 2 4 5 < S v 0 3 5) ↔ sem3370 v := by
  change ((v 15 + v 16 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 15 - v 16 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1070 (v : Vars) : (S v 0 4 6 = S v 2 3 6) ↔ sem8314 v := by
  change ((v 4 + v 6 + v 24) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 4 + v 6 - v 14 - v 17 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 14 - v 17 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1071 (v : Vars) : (S v 0 4 5 < S v 2 3 5) ↔ sem2083 v := by
  change ((v 4 + v 5 + v 23) < (v 14 + v 16 + v 20)) ↔ ((v 4 + v 5 - v 14 - v 16 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1072 (v : Vars) : (S v 0 2 3 = S v 0 5 6) ↔ sem8318 v := by
  change ((v 2 + v 3 + v 14) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 2 + v 3 - v 5 - v 6 + v 14 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 3 - v 5 - v 6 + v 14 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1073 (v : Vars) : (S v 1 2 3 < S v 1 5 6) ↔ sem3467 v := by
  change ((v 8 + v 9 + v 14) < (v 11 + v 12 + v 26)) ↔ ((v 8 + v 9 - v 11 - v 12 + v 14 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1074 (v : Vars) : (S v 2 2 3 < S v 2 5 6) ↔ sem3469 v := by
  change ((v 13 + v 14 + v 14) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 14 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1075 (v : Vars) : (S v 2 3 3 < S v 3 5 6) ↔ sem3471 v := by
  change ((v 14 + v 14 + v 18) < (v 20 + v 21 + v 26)) ↔ ((2 * v 14 + v 18 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1076 (v : Vars) : (S v 2 3 4 < S v 4 5 6) ↔ sem3473 v := by
  change ((v 14 + v 15 + v 19) < (v 23 + v 24 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1077 (v : Vars) : (S v 2 3 5 < S v 5 5 6) ↔ sem3475 v := by
  change ((v 14 + v 16 + v 20) < (v 25 + v 26 + v 26)) ↔ ((v 14 + v 16 + v 20 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1078 (v : Vars) : (S v 2 3 6 < S v 5 6 6) ↔ sem3477 v := by
  change ((v 14 + v 17 + v 21) < (v 26 + v 26 + v 27)) ↔ ((v 14 + v 17 + v 21 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1079 (v : Vars) : ((L v 2 + L v 3) < (L v 5 + L v 6)) ↔ sem3479 v := by
  change ((v 30 + v 31) < (v 33 + v 34)) ↔ ((v 30 + v 31 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
