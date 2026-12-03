module

public import Proof.HardSem34343976960
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34343976960
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge360 (v : Vars) : (S v 0 1 4 < S v 0 0 5) ↔ sem2300 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 5 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge361 (v : Vars) : (S v 1 1 4 < S v 0 1 5) ↔ sem2302 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge362 (v : Vars) : (S v 1 2 4 < S v 0 2 5) ↔ sem2298 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge363 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 4)) ↔ sem2311 v := by
  change ((v 28 + v 33) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge364 (v : Vars) : (S v 0 2 5 < S v 1 2 4) ↔ sem2297 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge365 (v : Vars) : (S v 0 3 5 < S v 1 3 4) ↔ sem2303 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge366 (v : Vars) : (S v 0 4 5 < S v 1 4 4) ↔ sem2305 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 5 - 2 * v 10 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge367 (v : Vars) : (S v 0 5 5 < S v 1 4 5) ↔ sem2307 v := by
  change ((v 5 + v 5 + v 25) < (v 10 + v 11 + v 23)) ↔ ((2 * v 5 - v 10 - v 11 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge368 (v : Vars) : (S v 1 2 4 = S v 1 5 6) ↔ sem8516 v := by
  change ((v 8 + v 10 + v 15) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 8 + v 10 - v 11 - v 12 + v 15 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 - v 11 - v 12 + v 15 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge369 (v : Vars) : (S v 0 5 6 < S v 0 2 4) ↔ sem3482 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 5 - v 6 + v 15 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge370 (v : Vars) : (S v 2 2 4 < S v 2 5 6) ↔ sem3485 v := by
  change ((v 13 + v 15 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 13 + 2 * v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge371 (v : Vars) : (S v 2 3 4 < S v 3 5 6) ↔ sem3487 v := by
  change ((v 14 + v 15 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 14 + v 15 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge372 (v : Vars) : (S v 2 4 4 < S v 4 5 6) ↔ sem3489 v := by
  change ((v 15 + v 15 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 15 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge373 (v : Vars) : (S v 2 4 5 < S v 5 5 6) ↔ sem3491 v := by
  change ((v 15 + v 16 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 15 + v 16 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge374 (v : Vars) : (S v 2 4 6 < S v 5 6 6) ↔ sem3493 v := by
  change ((v 15 + v 17 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 15 + v 17 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge375 (v : Vars) : ((L v 2 + L v 4) < (L v 5 + L v 6)) ↔ sem3495 v := by
  change ((v 30 + v 32) < (v 33 + v 34)) ↔ ((v 30 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge376 (v : Vars) : (S v 1 2 5 = S v 1 4 6) ↔ sem8518 v := by
  change ((v 8 + v 11 + v 16) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 8 - v 10 + v 11 - v 12 + v 16 - v 24) < 0) ∧ ¬ (0 < (v 8 - v 10 + v 11 - v 12 + v 16 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge377 (v : Vars) : (S v 0 4 6 < S v 0 2 5) ↔ sem3498 v := by
  change ((v 4 + v 6 + v 24) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 4 + v 5 - v 6 + v 16 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge378 (v : Vars) : (S v 2 2 5 < S v 2 4 6) ↔ sem3501 v := by
  change ((v 13 + v 16 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 13 - v 15 + 2 * v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge379 (v : Vars) : (S v 2 3 5 < S v 3 4 6) ↔ sem3503 v := by
  change ((v 14 + v 16 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 14 + v 16 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge380 (v : Vars) : (S v 2 4 5 < S v 4 4 6) ↔ sem3505 v := by
  change ((v 15 + v 16 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 15 + v 16 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge381 (v : Vars) : (S v 2 5 5 < S v 4 5 6) ↔ sem3507 v := by
  change ((v 16 + v 16 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 16 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge382 (v : Vars) : (S v 2 5 6 < S v 4 6 6) ↔ sem3509 v := by
  change ((v 16 + v 17 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 16 + v 17 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge383 (v : Vars) : ((L v 2 + L v 5) < (L v 4 + L v 6)) ↔ sem3511 v := by
  change ((v 30 + v 33) < (v 32 + v 34)) ↔ ((v 30 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge384 (v : Vars) : (S v 1 2 6 = S v 1 4 5) ↔ sem8520 v := by
  change ((v 8 + v 12 + v 17) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge385 (v : Vars) : (S v 0 4 5 < S v 0 2 6) ↔ sem3514 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge386 (v : Vars) : (S v 2 2 6 < S v 2 4 5) ↔ sem3517 v := by
  change ((v 13 + v 17 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 13 - v 15 - v 16 + 2 * v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge387 (v : Vars) : (S v 2 3 6 < S v 3 4 5) ↔ sem3519 v := by
  change ((v 14 + v 17 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge388 (v : Vars) : (S v 2 4 6 < S v 4 4 5) ↔ sem3521 v := by
  change ((v 15 + v 17 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 15 + v 17 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge389 (v : Vars) : (S v 2 5 6 < S v 4 5 5) ↔ sem3523 v := by
  change ((v 16 + v 17 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 16 + v 17 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge390 (v : Vars) : (S v 2 6 6 < S v 4 5 6) ↔ sem3525 v := by
  change ((v 17 + v 17 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 17 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge391 (v : Vars) : ((L v 2 + L v 6) < (L v 4 + L v 5)) ↔ sem3527 v := by
  change ((v 30 + v 34) < (v 32 + v 33)) ↔ ((v 30 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge392 (v : Vars) : (S v 0 2 6 < S v 0 4 5) ↔ sem3513 v := by
  change ((v 2 + v 6 + v 17) < (v 4 + v 5 + v 23)) ↔ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge393 (v : Vars) : (S v 2 4 5 < S v 2 2 6) ↔ sem3518 v := by
  change ((v 15 + v 16 + v 23) < (v 13 + v 17 + v 17)) ↔ (0 < (v 13 - v 15 - v 16 + 2 * v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge394 (v : Vars) : (S v 3 4 5 < S v 2 3 6) ↔ sem3520 v := by
  change ((v 19 + v 20 + v 23) < (v 14 + v 17 + v 21)) ↔ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge395 (v : Vars) : (S v 4 4 5 < S v 2 4 6) ↔ sem3522 v := by
  change ((v 22 + v 23 + v 23) < (v 15 + v 17 + v 24)) ↔ (0 < (v 15 + v 17 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge396 (v : Vars) : (S v 4 5 5 < S v 2 5 6) ↔ sem3524 v := by
  change ((v 23 + v 23 + v 25) < (v 16 + v 17 + v 26)) ↔ (0 < (v 16 + v 17 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge397 (v : Vars) : (S v 4 5 6 < S v 2 6 6) ↔ sem3526 v := by
  change ((v 23 + v 24 + v 26) < (v 17 + v 17 + v 27)) ↔ (0 < (2 * v 17 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge398 (v : Vars) : ((L v 4 + L v 5) < (L v 2 + L v 6)) ↔ sem3528 v := by
  change ((v 32 + v 33) < (v 30 + v 34)) ↔ (0 < (v 30 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge399 (v : Vars) : (S v 1 2 4 = S v 2 5 6) ↔ sem8523 v := by
  change ((v 8 + v 10 + v 15) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge400 (v : Vars) : (S v 0 5 6 < S v 0 1 4) ↔ sem3114 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge401 (v : Vars) : (S v 1 5 6 < S v 1 1 4) ↔ sem3116 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 + 2 * v 10 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge402 (v : Vars) : (S v 1 2 5 = S v 2 4 6) ↔ sem8525 v := by
  change ((v 8 + v 11 + v 16) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 15 + v 16 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge403 (v : Vars) : (S v 0 4 6 < S v 0 1 5) ↔ sem3130 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge404 (v : Vars) : (S v 1 4 6 < S v 1 1 5) ↔ sem3132 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 10 + 2 * v 11 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge405 (v : Vars) : (S v 1 2 6 = S v 2 4 5) ↔ sem8527 v := by
  change ((v 8 + v 12 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge406 (v : Vars) : (S v 0 4 5 < S v 0 1 6) ↔ sem3146 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge407 (v : Vars) : (S v 0 1 6 < S v 0 4 5) ↔ sem3145 v := by
  change ((v 1 + v 6 + v 12) < (v 4 + v 5 + v 23)) ↔ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge408 (v : Vars) : (S v 1 2 4 = S v 4 5 6) ↔ sem8530 v := by
  change ((v 8 + v 10 + v 15) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge409 (v : Vars) : (S v 0 5 6 < S v 0 1 2) ↔ sem2522 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 5 - v 6 + v 8 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge410 (v : Vars) : (S v 1 5 6 < S v 1 1 2) ↔ sem2524 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge411 (v : Vars) : (S v 2 5 6 < S v 1 2 2) ↔ sem2526 v := by
  change ((v 16 + v 17 + v 26) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge412 (v : Vars) : (S v 3 5 6 < S v 1 2 3) ↔ sem2528 v := by
  change ((v 20 + v 21 + v 26) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge413 (v : Vars) : (S v 1 2 5 < S v 5 5 6) ↔ sem2531 v := by
  change ((v 8 + v 11 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge414 (v : Vars) : (S v 1 2 6 < S v 5 6 6) ↔ sem2533 v := by
  change ((v 8 + v 12 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge415 (v : Vars) : ((L v 1 + L v 2) < (L v 5 + L v 6)) ↔ sem2535 v := by
  change ((v 29 + v 30) < (v 33 + v 34)) ↔ ((v 29 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge416 (v : Vars) : (S v 1 4 5 = S v 2 4 6) ↔ sem8532 v := by
  change ((v 10 + v 11 + v 23) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 15 - v 17 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge417 (v : Vars) : (S v 0 2 6 < S v 0 1 5) ↔ sem2538 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 + v 5 - v 6 + v 11 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge418 (v : Vars) : (S v 1 2 6 < S v 1 1 5) ↔ sem2540 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 + 2 * v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge419 (v : Vars) : (S v 2 2 6 < S v 1 2 5) ↔ sem2542 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge420 (v : Vars) : (S v 2 3 6 < S v 1 3 5) ↔ sem2544 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 17 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge421 (v : Vars) : (S v 1 5 5 < S v 2 5 6) ↔ sem2547 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 11 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge422 (v : Vars) : (S v 1 5 6 < S v 2 6 6) ↔ sem2549 v := by
  change ((v 11 + v 12 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 11 + v 12 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge423 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 6)) ↔ sem2551 v := by
  change ((v 29 + v 33) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge424 (v : Vars) : (S v 1 4 6 = S v 2 4 5) ↔ sem8534 v := by
  change ((v 10 + v 12 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge425 (v : Vars) : (S v 0 2 5 < S v 0 1 6) ↔ sem2554 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge426 (v : Vars) : (S v 1 2 5 < S v 1 1 6) ↔ sem2556 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 11 + 2 * v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge427 (v : Vars) : (S v 2 2 5 < S v 1 2 6) ↔ sem2558 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge428 (v : Vars) : (S v 2 3 5 < S v 1 3 6) ↔ sem2560 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge429 (v : Vars) : (S v 1 5 6 < S v 2 5 5) ↔ sem2563 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 11 + v 12 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge430 (v : Vars) : (S v 1 6 6 < S v 2 5 6) ↔ sem2565 v := by
  change ((v 12 + v 12 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 12 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge431 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 5)) ↔ sem2567 v := by
  change ((v 29 + v 34) < (v 30 + v 33)) ↔ ((v 29 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge432 (v : Vars) : (S v 0 1 6 < S v 0 2 5) ↔ sem2553 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 5 + v 16)) ↔ ((v 1 - v 2 - v 5 + v 6 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge433 (v : Vars) : (S v 1 1 6 < S v 1 2 5) ↔ sem2555 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 7 - v 8 - v 11 + 2 * v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge434 (v : Vars) : (S v 1 2 6 < S v 2 2 5) ↔ sem2557 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 8 + v 12 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge435 (v : Vars) : (S v 1 3 6 < S v 2 3 5) ↔ sem2559 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge436 (v : Vars) : (S v 2 5 5 < S v 1 5 6) ↔ sem2564 v := by
  change ((v 16 + v 16 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge437 (v : Vars) : (S v 2 5 6 < S v 1 6 6) ↔ sem2566 v := by
  change ((v 16 + v 17 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge438 (v : Vars) : ((L v 2 + L v 5) < (L v 1 + L v 6)) ↔ sem2568 v := by
  change ((v 30 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge439 (v : Vars) : (S v 1 2 5 = S v 4 5 6) ↔ sem8537 v := by
  change ((v 8 + v 11 + v 16) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge440 (v : Vars) : (S v 0 4 6 < S v 0 1 2) ↔ sem2314 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 4 - v 6 + v 8 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge441 (v : Vars) : (S v 1 4 6 < S v 1 1 2) ↔ sem2316 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge442 (v : Vars) : (S v 2 4 6 < S v 1 2 2) ↔ sem2318 v := by
  change ((v 15 + v 17 + v 24) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge443 (v : Vars) : (S v 3 4 6 < S v 1 2 3) ↔ sem2320 v := by
  change ((v 19 + v 21 + v 24) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge444 (v : Vars) : (S v 4 4 6 < S v 1 2 4) ↔ sem2322 v := by
  change ((v 22 + v 24 + v 24) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge445 (v : Vars) : (S v 1 4 5 = S v 2 5 6) ↔ sem8539 v := by
  change ((v 10 + v 11 + v 23) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 16 - v 17 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge446 (v : Vars) : (S v 0 2 6 < S v 0 1 4) ↔ sem2330 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 + v 4 - v 6 + v 10 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge447 (v : Vars) : (S v 1 2 6 < S v 1 1 4) ↔ sem2332 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 + 2 * v 10 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge448 (v : Vars) : (S v 2 2 6 < S v 1 2 4) ↔ sem2334 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 + v 15 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge449 (v : Vars) : (S v 2 3 6 < S v 1 3 4) ↔ sem2336 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 17 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge450 (v : Vars) : (S v 2 4 6 < S v 1 4 4) ↔ sem2338 v := by
  change ((v 15 + v 17 + v 24) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 17 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge451 (v : Vars) : (S v 1 5 6 = S v 2 4 5) ↔ sem8541 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge452 (v : Vars) : (S v 0 2 4 < S v 0 1 6) ↔ sem2346 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge453 (v : Vars) : (S v 0 1 6 < S v 0 2 4) ↔ sem2345 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 4 + v 15)) ↔ ((v 1 - v 2 - v 4 + v 6 + v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge454 (v : Vars) : (S v 1 2 6 = S v 4 5 6) ↔ sem8544 v := by
  change ((v 8 + v 12 + v 17) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 12 + v 17 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge455 (v : Vars) : (S v 0 4 5 < S v 0 1 2) ↔ sem3548 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 4 - v 5 + v 8 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge456 (v : Vars) : (S v 1 4 5 < S v 1 1 2) ↔ sem3550 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge457 (v : Vars) : (S v 2 4 5 < S v 1 2 2) ↔ sem3552 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge458 (v : Vars) : (S v 3 4 5 < S v 1 2 3) ↔ sem3546 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge459 (v : Vars) : (S v 4 4 5 < S v 1 2 4) ↔ sem3554 v := by
  change ((v 22 + v 23 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge460 (v : Vars) : (S v 4 5 5 < S v 1 2 5) ↔ sem3556 v := by
  change ((v 23 + v 23 + v 25) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge461 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 5)) ↔ sem3559 v := by
  change ((v 29 + v 30) < (v 32 + v 33)) ↔ ((v 29 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge462 (v : Vars) : (S v 1 4 6 = S v 2 5 6) ↔ sem8546 v := by
  change ((v 10 + v 12 + v 24) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 12 - v 16 - v 17 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 16 - v 17 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge463 (v : Vars) : (S v 0 2 5 < S v 0 1 4) ↔ sem3564 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 + v 4 - v 5 + v 10 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge464 (v : Vars) : (S v 1 2 5 < S v 1 1 4) ↔ sem3566 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 + 2 * v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge465 (v : Vars) : (S v 2 2 5 < S v 1 2 4) ↔ sem3568 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge466 (v : Vars) : (S v 2 3 5 < S v 1 3 4) ↔ sem3562 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 16 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge467 (v : Vars) : (S v 2 4 5 < S v 1 4 4) ↔ sem3570 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 16 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge468 (v : Vars) : (S v 2 5 5 < S v 1 4 5) ↔ sem3572 v := by
  change ((v 16 + v 16 + v 25) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 16 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge469 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 5)) ↔ sem3575 v := by
  change ((v 29 + v 32) < (v 30 + v 33)) ↔ ((v 29 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge470 (v : Vars) : (S v 1 5 6 = S v 2 4 6) ↔ sem8548 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 11 + v 12 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge471 (v : Vars) : (S v 0 2 4 < S v 0 1 5) ↔ sem2266 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge472 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 4)) ↔ sem2279 v := by
  change ((v 29 + v 33) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge473 (v : Vars) : (S v 0 1 5 < S v 0 2 4) ↔ sem2265 v := by
  change ((v 1 + v 5 + v 11) < (v 2 + v 4 + v 15)) ↔ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge474 (v : Vars) : (S v 1 1 5 < S v 1 2 4) ↔ sem2267 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge475 (v : Vars) : (S v 1 2 5 < S v 2 2 4) ↔ sem2269 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 11 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge476 (v : Vars) : (S v 1 3 5 < S v 2 3 4) ↔ sem2271 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 11 - v 14 - v 15 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge477 (v : Vars) : (S v 1 4 5 < S v 2 4 4) ↔ sem2273 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 11 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge478 (v : Vars) : (S v 1 5 5 < S v 2 4 5) ↔ sem2275 v := by
  change ((v 11 + v 11 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 11 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34343976960
