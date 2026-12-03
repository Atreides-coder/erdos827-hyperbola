module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge360 (v : Vars) : (S v 0 1 2 = S v 0 4 6) ↔ sem8030 v := by
  change ((v 1 + v 2 + v 8) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 + v 2 - v 4 - v 6 + v 8 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 - v 4 - v 6 + v 8 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge361 (v : Vars) : (S v 1 1 2 < S v 1 4 6) ↔ sem2475 v := by
  change ((v 7 + v 8 + v 8) < (v 10 + v 12 + v 24)) ↔ ((v 7 + 2 * v 8 - v 10 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge362 (v : Vars) : (S v 1 2 2 < S v 2 4 6) ↔ sem2477 v := by
  change ((v 8 + v 8 + v 13) < (v 15 + v 17 + v 24)) ↔ ((2 * v 8 + v 13 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge363 (v : Vars) : (S v 1 2 3 < S v 3 4 6) ↔ sem2479 v := by
  change ((v 8 + v 9 + v 14) < (v 19 + v 21 + v 24)) ↔ ((v 8 + v 9 + v 14 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge364 (v : Vars) : (S v 1 2 4 < S v 4 4 6) ↔ sem2481 v := by
  change ((v 8 + v 10 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 8 + v 10 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge365 (v : Vars) : (S v 1 2 5 < S v 4 5 6) ↔ sem2483 v := by
  change ((v 8 + v 11 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge366 (v : Vars) : (S v 1 2 6 < S v 4 6 6) ↔ sem2485 v := by
  change ((v 8 + v 12 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge367 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 6)) ↔ sem2487 v := by
  change ((v 29 + v 30) < (v 32 + v 34)) ↔ ((v 29 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge368 (v : Vars) : (S v 0 1 4 = S v 0 2 6) ↔ sem8032 v := by
  change ((v 1 + v 4 + v 10) = (v 2 + v 6 + v 17)) ↔ ¬ ((v 1 - v 2 + v 4 - v 6 + v 10 - v 17) < 0) ∧ ¬ (0 < (v 1 - v 2 + v 4 - v 6 + v 10 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge369 (v : Vars) : (S v 1 1 4 < S v 1 2 6) ↔ sem2491 v := by
  change ((v 7 + v 10 + v 10) < (v 8 + v 12 + v 17)) ↔ ((v 7 - v 8 + 2 * v 10 - v 12 - v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge370 (v : Vars) : (S v 1 2 4 < S v 2 2 6) ↔ sem2493 v := by
  change ((v 8 + v 10 + v 15) < (v 13 + v 17 + v 17)) ↔ ((v 8 + v 10 - v 13 + v 15 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge371 (v : Vars) : (S v 1 3 4 < S v 2 3 6) ↔ sem2495 v := by
  change ((v 9 + v 10 + v 19) < (v 14 + v 17 + v 21)) ↔ ((v 9 + v 10 - v 14 - v 17 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge372 (v : Vars) : (S v 1 4 4 < S v 2 4 6) ↔ sem2497 v := by
  change ((v 10 + v 10 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 10 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge373 (v : Vars) : (S v 1 4 5 < S v 2 5 6) ↔ sem2499 v := by
  change ((v 10 + v 11 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge374 (v : Vars) : (S v 1 4 6 < S v 2 6 6) ↔ sem2501 v := by
  change ((v 10 + v 12 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 10 + v 12 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge375 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 6)) ↔ sem2503 v := by
  change ((v 29 + v 32) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge376 (v : Vars) : (S v 0 1 6 = S v 0 2 4) ↔ sem8034 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 6 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge377 (v : Vars) : (S v 1 1 6 < S v 1 2 4) ↔ sem2507 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 12 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge378 (v : Vars) : (S v 1 2 6 < S v 2 2 4) ↔ sem2509 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 12 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge379 (v : Vars) : (S v 1 3 6 < S v 2 3 4) ↔ sem2511 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 12 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge380 (v : Vars) : (S v 1 4 6 < S v 2 4 4) ↔ sem2513 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 12 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge381 (v : Vars) : (S v 1 5 6 < S v 2 4 5) ↔ sem2515 v := by
  change ((v 11 + v 12 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge382 (v : Vars) : (S v 1 6 6 < S v 2 4 6) ↔ sem2517 v := by
  change ((v 12 + v 12 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 12 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge383 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 4)) ↔ sem2519 v := by
  change ((v 29 + v 34) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge384 (v : Vars) : (S v 1 2 4 < S v 1 1 6) ↔ sem2508 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge385 (v : Vars) : (S v 2 2 4 < S v 1 2 6) ↔ sem2510 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge386 (v : Vars) : (S v 2 3 4 < S v 1 3 6) ↔ sem2512 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge387 (v : Vars) : (S v 2 4 4 < S v 1 4 6) ↔ sem2514 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge388 (v : Vars) : (S v 2 4 5 < S v 1 5 6) ↔ sem2516 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge389 (v : Vars) : (S v 2 4 6 < S v 1 6 6) ↔ sem2518 v := by
  change ((v 15 + v 17 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge390 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 6)) ↔ sem2520 v := by
  change ((v 30 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge391 (v : Vars) : (S v 0 1 2 = S v 1 4 6) ↔ sem8037 v := by
  change ((v 1 + v 2 + v 8) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 2 + v 8 - v 10 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 10 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge392 (v : Vars) : (S v 0 4 6 < S v 0 0 2) ↔ sem2524 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge393 (v : Vars) : (S v 0 2 2 < S v 2 4 6) ↔ sem2525 v := by
  change ((v 2 + v 2 + v 13) < (v 15 + v 17 + v 24)) ↔ ((2 * v 2 + v 13 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge394 (v : Vars) : (S v 0 2 3 < S v 3 4 6) ↔ sem2527 v := by
  change ((v 2 + v 3 + v 14) < (v 19 + v 21 + v 24)) ↔ ((v 2 + v 3 + v 14 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge395 (v : Vars) : (S v 0 2 4 < S v 4 4 6) ↔ sem2529 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 24 + v 24)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge396 (v : Vars) : (S v 0 2 5 < S v 4 5 6) ↔ sem2531 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge397 (v : Vars) : (S v 0 2 6 < S v 4 6 6) ↔ sem2533 v := by
  change ((v 2 + v 6 + v 17) < (v 24 + v 24 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge398 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 6)) ↔ sem2535 v := by
  change ((v 28 + v 30) < (v 32 + v 34)) ↔ ((v 28 + v 30 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge399 (v : Vars) : (S v 0 1 4 = S v 1 2 6) ↔ sem8039 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 1 + v 4 - v 8 + v 10 - v 12 - v 17) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 + v 10 - v 12 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge400 (v : Vars) : (S v 0 2 6 < S v 0 0 4) ↔ sem2540 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge401 (v : Vars) : (S v 0 2 4 < S v 2 2 6) ↔ sem2541 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 17 + v 17)) ↔ ((v 2 + v 4 - v 13 + v 15 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge402 (v : Vars) : (S v 0 3 4 < S v 2 3 6) ↔ sem2543 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 17 + v 21)) ↔ ((v 3 + v 4 - v 14 - v 17 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge403 (v : Vars) : (S v 0 4 4 < S v 2 4 6) ↔ sem2545 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 17 + v 24)) ↔ ((2 * v 4 - v 15 - v 17 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge404 (v : Vars) : (S v 0 4 5 < S v 2 5 6) ↔ sem2547 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 5 - v 16 - v 17 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge405 (v : Vars) : (S v 0 4 6 < S v 2 6 6) ↔ sem2549 v := by
  change ((v 4 + v 6 + v 24) < (v 17 + v 17 + v 27)) ↔ ((v 4 + v 6 - 2 * v 17 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge406 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 6)) ↔ sem2551 v := by
  change ((v 28 + v 32) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge407 (v : Vars) : (S v 0 1 6 = S v 1 2 4) ↔ sem8041 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge408 (v : Vars) : (S v 0 2 4 < S v 0 0 6) ↔ sem2556 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 6 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge409 (v : Vars) : (S v 0 2 6 < S v 2 2 4) ↔ sem2557 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 6 - v 13 - 2 * v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge410 (v : Vars) : (S v 0 3 6 < S v 2 3 4) ↔ sem2559 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 3 + v 6 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge411 (v : Vars) : (S v 0 4 6 < S v 2 4 4) ↔ sem2561 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 6 - 2 * v 15 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge412 (v : Vars) : (S v 0 5 6 < S v 2 4 5) ↔ sem2563 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 16 + v 23)) ↔ ((v 5 + v 6 - v 15 - v 16 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge413 (v : Vars) : (S v 0 6 6 < S v 2 4 6) ↔ sem2565 v := by
  change ((v 6 + v 6 + v 27) < (v 15 + v 17 + v 24)) ↔ ((2 * v 6 - v 15 - v 17 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge414 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 4)) ↔ sem2567 v := by
  change ((v 28 + v 34) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge415 (v : Vars) : (S v 0 0 6 < S v 0 2 4) ↔ sem2555 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 6 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge416 (v : Vars) : (S v 2 2 4 < S v 0 2 6) ↔ sem2558 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge417 (v : Vars) : (S v 2 3 4 < S v 0 3 6) ↔ sem2560 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge418 (v : Vars) : (S v 2 4 4 < S v 0 4 6) ↔ sem2562 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge419 (v : Vars) : (S v 2 4 5 < S v 0 5 6) ↔ sem2564 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge420 (v : Vars) : (S v 2 4 6 < S v 0 6 6) ↔ sem2566 v := by
  change ((v 15 + v 17 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge421 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 6)) ↔ sem2568 v := by
  change ((v 30 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge422 (v : Vars) : (S v 0 1 2 = S v 2 4 6) ↔ sem8044 v := by
  change ((v 1 + v 2 + v 8) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 2 + v 8 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge423 (v : Vars) : (S v 0 4 6 < S v 0 0 1) ↔ sem2572 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge424 (v : Vars) : (S v 1 4 6 < S v 0 1 1) ↔ sem2574 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge425 (v : Vars) : (S v 0 1 3 < S v 3 4 6) ↔ sem2575 v := by
  change ((v 1 + v 3 + v 9) < (v 19 + v 21 + v 24)) ↔ ((v 1 + v 3 + v 9 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge426 (v : Vars) : (S v 0 1 4 < S v 4 4 6) ↔ sem2577 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 24 + v 24)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge427 (v : Vars) : (S v 0 1 5 < S v 4 5 6) ↔ sem2579 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge428 (v : Vars) : (S v 0 1 6 < S v 4 6 6) ↔ sem2581 v := by
  change ((v 1 + v 6 + v 12) < (v 24 + v 24 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge429 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 6)) ↔ sem2583 v := by
  change ((v 28 + v 29) < (v 32 + v 34)) ↔ ((v 28 + v 29 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge430 (v : Vars) : (S v 0 2 4 = S v 1 2 6) ↔ sem8046 v := by
  change ((v 2 + v 4 + v 15) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 2 + v 4 - v 8 - v 12 + v 15 - v 17) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge431 (v : Vars) : (S v 0 1 6 < S v 0 0 4) ↔ sem2588 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge432 (v : Vars) : (S v 1 1 6 < S v 0 1 4) ↔ sem2590 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge433 (v : Vars) : (S v 0 3 4 < S v 1 3 6) ↔ sem2591 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 12 + v 21)) ↔ ((v 3 + v 4 - v 9 - v 12 + v 19 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge434 (v : Vars) : (S v 0 4 4 < S v 1 4 6) ↔ sem2593 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 12 + v 24)) ↔ ((2 * v 4 - v 10 - v 12 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge435 (v : Vars) : (S v 0 4 5 < S v 1 5 6) ↔ sem2595 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge436 (v : Vars) : (S v 0 4 6 < S v 1 6 6) ↔ sem2597 v := by
  change ((v 4 + v 6 + v 24) < (v 12 + v 12 + v 27)) ↔ ((v 4 + v 6 - 2 * v 12 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge437 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 6)) ↔ sem2599 v := by
  change ((v 28 + v 32) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge438 (v : Vars) : (S v 0 2 6 = S v 1 2 4) ↔ sem8048 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge439 (v : Vars) : (S v 0 1 4 < S v 0 0 6) ↔ sem2604 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 6 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge440 (v : Vars) : (S v 1 1 4 < S v 0 1 6) ↔ sem2606 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 10 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge441 (v : Vars) : (S v 0 3 6 < S v 1 3 4) ↔ sem2607 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge442 (v : Vars) : (S v 0 4 6 < S v 1 4 4) ↔ sem2609 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 6 - 2 * v 10 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge443 (v : Vars) : (S v 0 5 6 < S v 1 4 5) ↔ sem2611 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 11 + v 23)) ↔ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge444 (v : Vars) : (S v 0 6 6 < S v 1 4 6) ↔ sem2613 v := by
  change ((v 6 + v 6 + v 27) < (v 10 + v 12 + v 24)) ↔ ((2 * v 6 - v 10 - v 12 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge445 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 4)) ↔ sem2615 v := by
  change ((v 28 + v 34) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge446 (v : Vars) : (S v 0 0 6 < S v 0 1 4) ↔ sem2603 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 6 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge447 (v : Vars) : (S v 0 1 6 < S v 1 1 4) ↔ sem2605 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 6 - v 7 - 2 * v 10 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge448 (v : Vars) : (S v 1 3 4 < S v 0 3 6) ↔ sem2608 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge449 (v : Vars) : (S v 1 4 4 < S v 0 4 6) ↔ sem2610 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 10 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge450 (v : Vars) : (S v 1 4 5 < S v 0 5 6) ↔ sem2612 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge451 (v : Vars) : (S v 1 4 6 < S v 0 6 6) ↔ sem2614 v := by
  change ((v 10 + v 12 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 10 - v 12 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge452 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 6)) ↔ sem2616 v := by
  change ((v 29 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge453 (v : Vars) : (S v 0 1 4 = S v 2 4 6) ↔ sem8051 v := by
  change ((v 1 + v 4 + v 10) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 4 + v 10 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge454 (v : Vars) : (S v 0 2 6 < S v 0 0 1) ↔ sem2620 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge455 (v : Vars) : (S v 1 2 6 < S v 0 1 1) ↔ sem2622 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge456 (v : Vars) : (S v 2 2 6 < S v 0 1 2) ↔ sem2624 v := by
  change ((v 13 + v 17 + v 17) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge457 (v : Vars) : (S v 2 3 6 < S v 0 1 3) ↔ sem2626 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge458 (v : Vars) : (S v 0 1 5 < S v 2 5 6) ↔ sem2627 v := by
  change ((v 1 + v 5 + v 11) < (v 16 + v 17 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge459 (v : Vars) : (S v 0 1 6 < S v 2 6 6) ↔ sem2629 v := by
  change ((v 1 + v 6 + v 12) < (v 17 + v 17 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge460 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 6)) ↔ sem2631 v := by
  change ((v 28 + v 29) < (v 30 + v 34)) ↔ ((v 28 + v 29 - v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge461 (v : Vars) : (S v 0 2 4 = S v 1 4 6) ↔ sem8053 v := by
  change ((v 2 + v 4 + v 15) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 2 + v 4 - v 10 - v 12 + v 15 - v 24) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 10 - v 12 + v 15 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge462 (v : Vars) : (S v 0 1 6 < S v 0 0 2) ↔ sem2636 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge463 (v : Vars) : (S v 1 1 6 < S v 0 1 2) ↔ sem2638 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge464 (v : Vars) : (S v 1 2 6 < S v 0 2 2) ↔ sem2640 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 12 + v 13 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge465 (v : Vars) : (S v 1 3 6 < S v 0 2 3) ↔ sem2642 v := by
  change ((v 9 + v 12 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 12 + v 14 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge466 (v : Vars) : (S v 0 2 5 < S v 1 5 6) ↔ sem2643 v := by
  change ((v 2 + v 5 + v 16) < (v 11 + v 12 + v 26)) ↔ ((v 2 + v 5 - v 11 - v 12 + v 16 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge467 (v : Vars) : (S v 0 2 6 < S v 1 6 6) ↔ sem2645 v := by
  change ((v 2 + v 6 + v 17) < (v 12 + v 12 + v 27)) ↔ ((v 2 + v 6 - 2 * v 12 + v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge468 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 6)) ↔ sem2647 v := by
  change ((v 28 + v 30) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge469 (v : Vars) : (S v 0 4 6 = S v 1 2 4) ↔ sem8055 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 6 - v 8 - v 10 - v 15 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 10 - v 15 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge470 (v : Vars) : (S v 0 1 2 < S v 0 0 6) ↔ sem2252 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 6 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge471 (v : Vars) : (S v 1 1 2 < S v 0 1 6) ↔ sem2254 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 8 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge472 (v : Vars) : (S v 1 2 2 < S v 0 2 6) ↔ sem2256 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - 2 * v 8 - v 13 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge473 (v : Vars) : (S v 1 2 3 < S v 0 3 6) ↔ sem2250 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 8 - v 9 - v 14 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge474 (v : Vars) : (S v 0 5 6 < S v 1 2 5) ↔ sem2259 v := by
  change ((v 5 + v 6 + v 26) < (v 8 + v 11 + v 16)) ↔ ((v 5 + v 6 - v 8 - v 11 - v 16 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge475 (v : Vars) : (S v 0 6 6 < S v 1 2 6) ↔ sem2261 v := by
  change ((v 6 + v 6 + v 27) < (v 8 + v 12 + v 17)) ↔ ((2 * v 6 - v 8 - v 12 - v 17 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge476 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 2)) ↔ sem2263 v := by
  change ((v 28 + v 34) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge477 (v : Vars) : (S v 0 3 6 < S v 1 2 3) ↔ sem2249 v := by
  change ((v 3 + v 6 + v 21) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge478 (v : Vars) : (S v 0 1 6 = S v 2 4 6) ↔ sem8058 v := by
  change ((v 1 + v 6 + v 12) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 1 + v 6 + v 12 - v 15 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 15 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge479 (v : Vars) : (S v 2 4 5 < S v 0 1 5) ↔ sem2442 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
